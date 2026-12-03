// Check the exceptional OEIS A339268 input q=67289, with candidate N=2^k-134579.
// Each row gives a proper divisor, a base-2 Fermat compositeness witness,
// or a base-2 pass requiring a separate primality proof. The final field for
// Fermat rows is the residue modulo 1000000007, for reproducibility.
// Build: c++ -O3 -std=c++17 bit_inverse_search.cpp -lgmpxx -lgmp -o bit-search
// Example: ./bit-search 62519 100000 3000000 results.tsv 32
// The last argument requests an independent mpz_powm check every 32 survivors.
#include <gmpxx.h>
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
constexpr unsigned offset = 134579;
unsigned number(std::string_view s) {
    unsigned n = 0;
    auto [end, err] = std::from_chars(s.begin(), s.end(), n);
    if (err != std::errc{} || end != s.end()) throw std::invalid_argument("expected an unsigned integer");
    return n;
}
unsigned pow2_mod(unsigned k, unsigned p) {
    std::uint64_t r=1, b=2;
    while (k) {
        if (k&1) r=r*b%p;
        b=b*b%p;
        k>>=1;
    }
    return static_cast<unsigned>(r);
}
std::vector<unsigned> divisors(unsigned first, unsigned last, unsigned bound) {
    std::vector<bool> composite(bound+1);
    std::vector<unsigned> factors(last-first+1);
    for (unsigned p=3; p<=bound; p+=2) {
        if (composite[p]) continue;
        if (p<=bound/p)
            for (unsigned i=p*p; i<=bound; i+=2*p) composite[i]=true;
        const unsigned target=offset%p;
        if (target==0) continue;
        unsigned z=pow2_mod(first,p);
        for (auto &factor: factors) {
            if (z==target && factor==0) factor=p;
            z*=2;
            if (z>=p) z-=p;
        }
    }
    return factors;
}
// Left-to-right binary powering, reducing by 2^k = offset (mod N).
// Since r<N and k>=40, after two folds the result is below 2*N.
mpz_class fermat(unsigned k, const mpz_class &n) {
    mpz_class exponent=n-1, r=1, square, high, low;
    for (unsigned j=k;j-->0;) {
        mpz_mul(square.get_mpz_t(),r.get_mpz_t(),r.get_mpz_t());
        if (mpz_tstbit(exponent.get_mpz_t(),j)) mpz_mul_2exp(square.get_mpz_t(),square.get_mpz_t(),1);
        mpz_fdiv_q_2exp(high.get_mpz_t(),square.get_mpz_t(),k);
        mpz_fdiv_r_2exp(low.get_mpz_t(),square.get_mpz_t(),k);
        mpz_addmul_ui(low.get_mpz_t(),high.get_mpz_t(),offset);
        mpz_fdiv_q_2exp(high.get_mpz_t(),low.get_mpz_t(),k);
        mpz_fdiv_r_2exp(r.get_mpz_t(),low.get_mpz_t(),k);
        mpz_addmul_ui(r.get_mpz_t(),high.get_mpz_t(),offset);
        if (r>=n) r-=n;
    }
    return r;
}
}
int main(int argc, char **argv) {
    try {
        if (argc!=6) throw std::invalid_argument("usage: bit_inverse_search first last sieve_bound output.tsv audit_stride");
        unsigned first=number(argv[1]),last=number(argv[2]),bound=number(argv[3]),stride=number(argv[5]);
        if (first<40 || first>last || last>2000000 || bound<3 || bound>100000000)
            throw std::invalid_argument("invalid exponent interval or sieve bound");
        auto marks=divisors(first,last,bound);
        std::ofstream out(argv[4]);
        if (!out) throw std::runtime_error("could not open output");
        const auto survivors=std::count(marks.begin(),marks.end(),0u);
        std::cerr<<"interval "<<first<<".."<<last<<", divisors "<<marks.size()-survivors
                 <<", remaining "<<survivors<<'\n';
        unsigned tested=0,passed=0,audits=0;
        for (unsigned k=first;k<=last;++k) {
            if (auto p=marks[k-first]) {
                if (pow2_mod(k,p)!=offset%p) throw std::runtime_error("invalid divisor");
                out<<k<<"\tdivisor\t"<<p<<'\n';
                continue;
            }
            mpz_class n=(mpz_class(1)<<k)-offset;
            auto r=fermat(k,n);
            ++tested;
            if (stride && (tested-1)%stride==0) {
                mpz_class expected,exponent=n-1;
                mpz_powm(expected.get_mpz_t(),mpz_class(2).get_mpz_t(),exponent.get_mpz_t(),n.get_mpz_t());
                if (r!=expected) throw std::runtime_error("GMP powering mismatch");
                ++audits;
            }
            if (r==1) {
                ++passed;
                std::cerr<<"base-2 pass at exponent "<<k<<", needs primality testing\n";
            }
            out<<k<<(r==1?"\tbase2-pass\t":"\tfermat-composite\t")<<mpz_fdiv_ui(r.get_mpz_t(),1000000007)<<'\n';
            out.flush();
            std::cerr<<"tested "<<tested<<'/'<<survivors<<" at "<<k<<'\n';
        }
        out.close();
        if (!out) throw std::runtime_error("could not finish output");
        std::cerr<<"done: "<<tested<<" Fermat tests, "<<passed<<" passes, "<<audits<<" independent GMP checks\n";
    } catch (const std::exception &e) { std::cerr<<e.what()<<'\n'; return 1; }
}
