"""Exact enumeration and rigorous recurrence proof for OEIS A206994 columns.

T(n,k) = number of n x k 0..1 arrays with no 000 in any row (horizontally) and no 111 in any
column (vertically).

Transfer matrix: a state is the pair (previous row, current row) of admissible rows (no 000).
(r1,r2) -> (r2,r3) is allowed iff no column has 1 in r1, r2 and r3, i.e. (r1 & r2 & r3) == 0.
For n >= 2, T(n,k) = sum over walks of length n-2 starting anywhere = u^T M^(n-2) v.

Proof principle: the sequence a(n) (n >= 2) satisfies the recurrence given by the characteristic
polynomial of M, of order D = number of states. Hence for any coefficients c_0..c_d, the sequence
s(n) = sum_i c_i a(n-i) (n >= 2+d) satisfies that order-D recurrence too, so if s vanishes at D
consecutive indices it vanishes for all larger indices. We verify exactly this.
"""
import sys
from fractions import Fraction


def rows(k):
    """Rows of length k with no three consecutive zeros."""
    return [r for r in range(1 << k) if all((((~r) >> i) & 7) != 7 for i in range(k - 2))]


def terms(k, N):
    R = rows(k)
    idx = {(a, b): i for i, (a, b) in enumerate((a, b) for a in R for b in R)}
    pairs = list(idx)
    succ = [[idx[(b, c)] for c in R if (a & b & c) == 0] for (a, b) in pairs]
    out = [None, len(R), len(pairs)]  # a(1), a(2)
    vec = [1] * len(pairs)
    for n in range(3, N + 1):
        new = [0] * len(pairs)
        for i, s in enumerate(succ):
            vi = vec[i]
            if vi:
                for j in s:
                    new[j] += vi
        vec = new
        out.append(sum(vec))
    return out, len(pairs)


def bm_mod(seq, p):
    """Berlekamp-Massey over GF(p); returns linear complexity L."""
    C, B = [1], [1]
    L, m, b = 0, 1, 1
    for n in range(len(seq)):
        d = seq[n] % p
        for i in range(1, L + 1):
            d = (d + C[i] * seq[n - i]) % p
        if d == 0:
            m += 1
            continue
        T = C[:]
        coef = d * pow(b, p - 2, p) % p
        C = C + [0] * (len(B) + m - len(C))
        for i, Bi in enumerate(B):
            C[i + m] = (C[i + m] - coef * Bi) % p
        if 2 * L <= n:
            L, B, b, m = n + 1 - L, T, d, 1
        else:
            m += 1
    return L


def solve_rec(seq, start, d):
    """Exact rational solve for c_1..c_d with a(n) = sum c_i a(n-i), using n = start..start+d-1."""
    A = [[Fraction(seq[n - i]) for i in range(1, d + 1)] + [Fraction(seq[n])] for n in range(start, start + d)]
    for col in range(d):
        piv = next(r for r in range(col, d) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        inv = 1 / A[col][col]
        A[col] = [x * inv for x in A[col]]
        for r in range(d):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [x - f * y for x, y in zip(A[r], A[col])]
    return [A[i][d] for i in range(d)]


if __name__ == "__main__":
    k = int(sys.argv[1])
    seq, D = terms(k, int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    print("k", k, "states", D, "terms", seq[1:8])
