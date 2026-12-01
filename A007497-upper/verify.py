"""Verify the finite certificates in the A007497 proof using Python integers only.

All logarithm intervals are outward-rounded integer multiples of 2^-48.
Run with ordinary (non-optimized) Python 3.8 or newer.
"""
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import json

if not __debug__:
    raise SystemExit('Run without -O so that certificate checks are enabled.')

ROOT = Path(__file__).resolve().parent
SCALE = 1 << 48
TERMS = 16


def ceil_div(a, b):
    return -(-a // b)


def log_mantissa(num, den):
    """Enclose log(num/den) with 1 <= num/den <= 2 using 2*atanh(t)."""
    assert 0 < den <= num <= 2 * den
    # t=(num-den)/(num+den) belongs to [0,1/3].
    low = (num-den)*SCALE // (num+den)
    high = ceil_div((num-den)*SCALE, num+den)
    low_sq = low*low // SCALE
    high_sq = ceil_div(high*high, SCALE)
    sum_low = sum_high = 0
    for j in range(TERMS):
        sum_low += low // (2*j+1)
        sum_high += ceil_div(high, 2*j+1)
        low = low*low_sq // SCALE
        high = ceil_div(high*high_sq, SCALE)
    # The geometric bound on the omitted tail is
    # 2*(1/3)^(2*TERMS+1)/((2*TERMS+1)*(1-1/9)) < 1/SCALE.
    assert 9*SCALE < 4*(2*TERMS+1)*3**(2*TERMS+1)
    return 2*sum_low, 2*sum_high+1


LOG_TWO = log_mantissa(2, 1)


@lru_cache(maxsize=8192)
def log_interval(num, den=1):
    assert num >= den > 0
    k = num.bit_length() - den.bit_length()
    if den << k > num:
        k -= 1
    assert k >= 0
    low, high = log_mantissa(num, den << k)
    return low+k*LOG_TWO[0], high+k*LOG_TWO[1]


def verify_prime_basis():
    basis = json.loads((ROOT/'iterate-primes.json').read_text())
    assert basis == sorted(set(basis))
    proved = set()

    @lru_cache(maxsize=None)
    def prime(p):
        if p < 10000:
            return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))
        return p in proved

    for line in (ROOT/'primality.jsonl').read_text().splitlines():
        p, a, factors = json.loads(line)
        assert p >= 10000 and p not in proved and 1 < a < p
        assert all(2 <= q < p and e >= 1 and prime(q) for q, e in factors)
        assert prod(q**e for q, e in factors) == p-1
        assert pow(a,p-1,p) == 1
        assert all(gcd(pow(a,(p-1)//q,p)-1,p) == 1 for q, _ in factors)
        proved.add(p)
    assert all(prime(p) for p in basis)
    return basis


def verify_orbit(basis):
    value = 2
    for n in range(1, 1000):
        rest = value
        sigma = 1
        for p in basis:
            if rest == 1:
                break
            if rest % p:
                continue
            p_power = 1
            while rest % p == 0:
                rest //= p
                p_power *= p
            sigma *= (p*p_power-1)//(p-1)
        assert rest == 1, (n, rest)
        if n >= 2:
            assert sigma*SCALE < 2*log_interval(n)[0]*value, n
        value = sigma
    assert log_interval(value)[1] < 2058*SCALE
    print('Exact divisor sums and upper inequalities through n=999 verified.')
    print('The resulting a(1000) has',len(str(value)),'digits and log(a(1000)) < 2058.')


def verify_bridge():
    # gamma <= H_m - log m. This proves exp(gamma) < 891/500.
    m = 10000
    gamma_high = sum(ceil_div(SCALE, j) for j in range(1,m+1)) - log_interval(m)[0]
    assert gamma_high < log_interval(891,500)[0]
    assert log_interval(32768)[0] >= 10*SCALE
    assert log_interval(20)[1] < 3*SCALE
    assert 10*log_interval(3)[1] < 11*SCALE
    assert log_interval(1000)[0] > 3*SCALE  # hence log(log(a(n)))>1 for n>=1000, as log 3 > 1
    assert log_interval(3)[0] > SCALE
    min_margin = None
    for n in range(1000,32768):
        s_low,s_high = log_interval(n)
        ll_high = log_interval(2*s_high,SCALE)[1]  # log(2 log n)
        U_high = 2058*SCALE+(n-1000)*ll_high
        assert U_high >= n*SCALE
        v_high = log_interval(U_high,SCALE)[1]    # upper bound on log(U_high/SCALE)
        # f(v)=1.782*v+0.649/v increases for v>=1. At v=log(U_high/SCALE)
        # the second summand is at most 0.649/log(n).
        ratio_high = ceil_div(891*v_high,500)+ceil_div(649*SCALE*SCALE,1000*s_low)
        margin = 2*s_low-ratio_high
        assert margin > 0, n
        if min_margin is None or margin < min_margin[0]:
            min_margin = (margin,n)
    assert 1000*min_margin[0] > 6*SCALE
    print('Finite analytic bridge 1000..32767 verified; margin > 0.006 at every index.')
    print('Smallest certified margin occurs at n =',min_margin[1])


if __name__ == '__main__':
    verify_orbit(verify_prime_basis())
    verify_bridge()
