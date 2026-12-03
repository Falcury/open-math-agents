// Exhaustively check 1 <= n <= 10^12 for a 19-prime initial run in OEIS A354499.
// Compile with c++ -O3 -std=c++17. All final primality tests use trial division.
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>

using Integer = std::uint64_t;
constexpr Integer limit = 1000000000000ULL;
constexpr unsigned run_length = 19;
using Offsets = std::array<unsigned, run_length>;

struct Wheel {
    unsigned modulus = 1;
    std::vector<bool> pass;

    Wheel(std::initializer_list<unsigned> primes, const Offsets& offsets) {
        for (auto p : primes) modulus *= p;
        pass.assign(modulus, true);
        for (auto p : primes) {
            for (auto h : offsets) {
                unsigned residue = ((p - h % p) % p) * ((p + 1) / 2) % p;
                for (unsigned r = residue; r < modulus; r += p) pass[r] = false;
            }
        }
    }

    bool accepts(unsigned base_residue, unsigned r) const {
        return pass[(base_residue + r) % modulus];
    }
};

std::vector<unsigned> small_primes(Integer largest) {
    unsigned bound = static_cast<unsigned>(std::sqrt(largest)) + 2;
    std::vector<bool> sieve(bound + 1, true);
    std::vector<unsigned> primes;
    for (unsigned i = 2; i <= bound; ++i) {
        if (!sieve[i]) continue;
        primes.push_back(i);
        for (Integer j = Integer(i) * i; j <= bound; j += i) sieve[j] = false;
    }
    return primes;
}

bool prime(Integer x, const std::vector<unsigned>& primes) {
    if (x < 2) return false;
    for (Integer p : primes) {
        if (p * p > x) break;
        if (x % p == 0) return false;
    }
    return true;
}

int main() {
    Offsets offsets{};
    for (unsigned i = 0; i < run_length; ++i) offsets[i] = (2 * i + 1) * (2 * i + 1);
    auto primes = small_primes(2 * limit + offsets.back());
    Wheel first({3,5,7,11,13,17,19}, offsets), second({23,29,31,37}, offsets);
    Wheel third({41,43,47}, offsets), fourth({53,59,61}, offsets), fifth({67,71,73}, offsets);
    std::vector<unsigned> residues;
    for (unsigned r = 0; r < first.modulus; ++r) {
        if (first.pass[r]) residues.push_back(r);
    }
    Integer witnesses = 0, passed_second = 0, passed_last = 0;
    auto check = [&](Integer n) {
        for (auto h : offsets) {
            if (!prime(2 * n + h, primes)) return;
        }
        ++witnesses;
        std::cout << "Witness " << n << '\n';
    };
    // Small values can equal a wheel prime, so test them before using divisibility.
    for (Integer n = 1; n < 100 && n <= limit; ++n) check(n);
    for (Integer base = 0; base <= limit; base += first.modulus) {
        unsigned b2 = base % second.modulus, b3 = base % third.modulus;
        unsigned b4 = base % fourth.modulus, b5 = base % fifth.modulus;
        for (auto r : residues) {
            Integer n = base + r;
            if (n < 100 || n > limit || !second.accepts(b2, r)) continue;
            ++passed_second;
            if (!third.accepts(b3, r) || !fourth.accepts(b4, r) || !fifth.accepts(b5, r)) continue;
            ++passed_last;
            check(n);
        }
    }
    std::cout << "Upper bound " << limit << ", passed through 37: " << passed_second
              << ", passed through 73: " << passed_last << ", witnesses: " << witnesses << '\n';
}
