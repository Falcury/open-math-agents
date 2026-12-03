// Verify the rough multiples-of-five step of OEIS A056921 by an accumulating remainder tree.
// Build with c++ -O3 -std=c++17 alternating_factorial_search.cpp -lgmpxx -lgmp -o search.
// Usage: search <inclusive upper bound for n> [--direct].
// --direct independently checks every selected n by the original recurrence; use a small bound.
// --audit checks a deterministic sample against the original recurrence across the range.
// --companion takes an inclusive PRIME bound and tests p | a(3p-1) for p = 3 mod 4.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = mpz_class;
using Index = unsigned long;
constexpr Index block_size = 65536;
constexpr Index leaf_size = 96;

struct Matrix {
    Integer a{1}, b{0}, c{0}, d{1};
    void advance(Index k) {
        mpz_addmul_ui(a.get_mpz_t(), c.get_mpz_t(), k);
        mpz_addmul_ui(b.get_mpz_t(), d.get_mpz_t(), k);
        c += a;
        d += b;
    }
};
Matrix compose(const Matrix& right, const Matrix& left) {
    return {right.a*left.a+right.b*left.c, right.a*left.b+right.b*left.d,
            right.c*left.a+right.d*left.c, right.c*left.b+right.d*left.d};
}
struct State {
    Integer even{0}, odd{1};
    State reduced(const Integer& m) const { return {even%m, odd%m}; }
    State after(const Matrix& t, const Integer& m) const {
        return {(t.a*even+t.b*odd)%m, (t.c*even+t.d*odd)%m};
    }
    void advance(Index k) {
        mpz_addmul_ui(even.get_mpz_t(), odd.get_mpz_t(), k);
        odd += even;
    }
};

struct Targets {
    std::vector<bool> selected;
    bool companion;
    Index modulus(Index k) const { return (2*k+1)/(companion ? 3 : 1); }
};

struct Node {
    Index lo, hi;
    Matrix transfer;
    Integer modulus{1};
    std::unique_ptr<Node> left, right;
    Node(Index first, Index last, const Targets& targets) : lo(first), hi(last) {
        if (hi-lo < leaf_size) {
            for (Index k=lo; k<=hi; ++k) {
                transfer.advance(k);
                if (targets.selected[k]) modulus *= targets.modulus(k);
            }
        } else {
            const Index mid = lo+(hi-lo)/2;
            left = std::make_unique<Node>(lo, mid, targets);
            right = std::make_unique<Node>(mid+1, hi, targets);
            transfer = compose(right->transfer,left->transfer);
            modulus = left->modulus*right->modulus;
        }
    }
};

Index original_residue(Index n) {
    Index prev=0, curr=1;
    for (Index i=2; i<n; ++i) {
        const Index factor = i%2 ? 1 : i/2;
        const Index next = (static_cast<__uint128_t>(factor)*curr+prev)%n;
        prev=curr;
        curr=next;
    }
    return curr;
}
struct Report {
    Index tested{0}, failures{0}, audits{0};
    std::uint64_t checksum{14695981039346656037ULL};
    bool direct{false}, companion{false}, audit{false};
    void record(Index m, Index residue) {
        ++tested;
        checksum=(checksum^m)*1099511628211ULL;
        checksum=(checksum^residue)*1099511628211ULL;
        const bool verify = direct || (audit && m%65537==17);
        if (verify) ++audits;
        if (verify && companion && original_residue(3*m)%m!=residue)
            throw std::logic_error("independent companion recurrence disagrees");
        if (verify && !companion) {
            const Index at_m = original_residue(m);
            const Index at_n = original_residue(5*m);
            if (at_m!=residue || (at_n+residue)%m!=0 || at_n%5!=0)
                throw std::logic_error("independent direct recurrence disagrees");
        }
        if (residue==0) {
            ++failures;
            if (companion) std::cout << "companion zero p=" << m << std::endl;
            else std::cout << "exception n=" << 5*m << " cofactor=" << m << std::endl;
        }
    }
};
void scan(const Node& node, State state, const Targets& targets, Report& result) {
    if (node.modulus==1) return;
    if (node.left) {
        scan(*node.left,state.reduced(node.left->modulus),targets,result);
        if (node.right->modulus!=1)
            scan(*node.right,state.after(node.left->transfer,node.right->modulus),targets,result);
        return;
    }
    for (Index k=node.lo; k<=node.hi; ++k) {
        state.advance(k);
        if (targets.selected[k]) {
            const Index m=targets.modulus(k);
            result.record(m,mpz_fdiv_ui(state.even.get_mpz_t(),m));
        }
        if ((k-node.lo)%8==7) state=state.reduced(node.modulus);
    }
}
Integer balanced_product(const std::vector<Integer>& v,size_t lo,size_t hi) {
    if (lo==hi) return 1;
    if (hi-lo==1) return v[lo];
    const size_t mid=lo+(hi-lo)/2;
    return balanced_product(v,lo,mid)*balanced_product(v,mid,hi);
}

int main(int argc,char** argv) {
    if (argc<2 || argc>5) return 2;
    bool companion=false, direct=false, audit=false;
    for (int i=2;i<argc;++i) {
        const std::string flag(argv[i]);
        if (flag=="--companion") companion=true;
        else if (flag=="--direct") direct=true;
        else if (flag=="--audit") audit=true;
        else return 2;
    }
    const Index bound=std::stoul(argv[1]);
    if (bound<5 || bound>(companion ? 200000000UL : 5000000000UL)) return 2;
    const Index last=companion ? (3*bound-1)/2 : (bound/5-1)/2;
    Targets targets{std::vector<bool>(last+1,false),companion};
    if (companion) {
        std::vector<bool> prime(bound+1,true);
        for (Index p=2;p<=bound/p;++p)
            if (prime[p])
                for (Index v=p*p;v<=bound;v+=p) prime[v]=false;
        for (Index p=1003;p<=bound;p+=4)
            if (prime[p]) targets.selected[(3*p-1)/2]=true;
    } else {
        for (Index k=2; k<=last; k+=2) targets.selected[k]=true;
        // A divisor other than five of 5m in [3,999] excludes this index.
        // In particular 5 | m excludes n by the divisor 25.
        for (Index p=3; p<=999; p+=2)
            for (Index k=(p-1)/2; k<=last; k+=p) targets.selected[k]=false;
    }
    std::vector<Integer> moduli;
    for (Index lo=1; lo<=last; lo+=block_size) {
        const Index hi=std::min(last,lo+block_size-1);
        std::vector<Integer> pieces;
        Integer piece=1;
        for (Index k=lo; k<=hi; ++k) {
            if (targets.selected[k]) piece*=targets.modulus(k);
            if ((k-lo)%128==127) { pieces.push_back(piece); piece=1; }
        }
        pieces.push_back(piece);
        moduli.push_back(balanced_product(pieces,0,pieces.size()));
    }
    Integer remaining=balanced_product(moduli,0,moduli.size());
    State prefix;
    Report result;
    result.direct=direct;
    result.companion=companion;
    result.audit=audit;
    size_t i=0;
    for (Index lo=1; lo<=last; lo+=block_size,++i) {
        const Index hi=std::min(last,lo+block_size-1);
        const Node block(lo,hi,targets);
        if (block.modulus!=moduli[i]) throw std::logic_error("block modulus mismatch");
        scan(block,prefix.reduced(block.modulus),targets,result);
        mpz_divexact(remaining.get_mpz_t(),remaining.get_mpz_t(),block.modulus.get_mpz_t());
        if (remaining!=1) prefix=prefix.after(block.transfer,remaining);
        if ((i+1)%16==0) std::cerr << "covered recurrence index=" << 2*hi << std::endl;
    }
    std::cout << "inclusive bound=" << bound << (companion ? " tested companion primes=" : " tested cofactors=") << result.tested
              << (companion ? " companion zeros=" : " exceptions=") << result.failures << " directly checked=" << result.audits << " checksum=" << result.checksum << std::endl;
}
