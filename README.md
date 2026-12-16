# Proofs of the column recurrences of OEIS A206994

OEIS [A206994](https://oeis.org/A206994) (R. H. Hardin, 14 Feb 2012): T(n,k) is the number of n×k 0..1
arrays with no `0 0 0` in any row (horizontally) and no `1 1 1` in any column (vertically).

This repository proves a linear recurrence, with its exact range of validity, for each of the columns
k = 3, 4, 5, 6, 7:

| Column | OEIS | Status on OEIS (checked 17 Dec 2026) | Result here |
|---|---|---|---|
| k = 3 | [A206989](https://oeis.org/A206989) | Empirical recurrence of order 7, "for n>9" | **Proved**, for n ≥ 10, and it fails at n = 9 |
| k = 4 | [A206990](https://oeis.org/A206990) | Empirical recurrence of order 21, "for n>23" | **Proved**, for n ≥ 24, and it fails at n = 23 |
| k = 5 | [A206991](https://oeis.org/A206991) | Empirical recurrence of order 69, "for n>71" | **Proved**, for n ≥ 72, and it fails at n = 71 |
| k = 6 | [A206992](https://oeis.org/A206992) | No formula | **New:** a recurrence of order 192, valid for n ≥ 195 |
| k = 7 | [A206993](https://oeis.org/A206993) | No formula | **New:** a recurrence of order 585, valid for n ≥ 588 |

Columns 1 and 2 are the tribonacci numbers and their squares (A000073, A085697), and the table is
symmetric (transpose and complement), so the rows are covered too.

The full integer coefficients are in [`certificates/`](certificates). For k = 3 and k = 4:

```
k=3:  a(n) = 3*a(n-1) + 5*a(n-2) + 11*a(n-3) - 5*a(n-4) + a(n-5) - 3*a(n-6) + a(n-7)            (n >= 10)
k=4:  a(n) = 2*a(n-1) + 17*a(n-2) + 135*a(n-3) + 74*a(n-4) - 7*a(n-5) - 1496*a(n-6) + 492*a(n-7)
           - 890*a(n-8) + 4192*a(n-9) - 1374*a(n-10) + 1082*a(n-11) - 3316*a(n-12) + 622*a(n-13)
           + 112*a(n-14) + 684*a(n-15) - 125*a(n-16) - 42*a(n-17) - 43*a(n-18) + 7*a(n-19)
           + 2*a(n-20) + a(n-21)                                                                (n >= 24)
```

## Proof

Fix k. A row is admissible if it has no three consecutive zeros. Build an array row by row and record
the state (r, s): r is the current row, and s ⊆ r is the set of columns that hold a 1 in both the
previous and the current row. A next row r′ is allowed if and only if s ∩ r′ = ∅, and the new state is
(r′, r ∩ r′). Rows start in state (r, ∅). This is an exact count, so T(n,k) = 1ᵀ Mⁿ⁻¹ s₀ for an integer
D×D matrix M, where D is the number of reachable states (26, 74, 209, 587 and 1650 for k = 3 to 7).

For a candidate recurrence a(n) = Σᵢ₌₁ᵈ cᵢ a(n−i), the residual r(n) = a(n) − Σ cᵢ a(n−i) has the form
xᵀMⁿy for n > d. By Cayley–Hamilton it satisfies the monic recurrence of order D given by the
characteristic polynomial of M. So if r vanishes at D consecutive indices n₀, …, n₀+D−1, it vanishes for
every n ≥ n₀. `verify.py` computes T(n,k) exactly and checks this for each column. It also checks that
r(n₀−1) ≠ 0, so the stated starting point is sharp, and it checks the first terms against the OEIS
data. How the coefficients were found does not matter for the proof. They came from Berlekamp–Massey
and a modular solve followed by Chinese remaindering (`derivation/`).

```sh
python3 verify.py        # Python 3 standard library only, about 10 seconds
```

Output:

```
A206989 (k=3): order 7, valid for n >= 10 (fails at n = 9: True), 26 transfer states, checked n = 10..35: True, OEIS data match: True -> PROVED
A206990 (k=4): order 21, valid for n >= 24 (fails at n = 23: True), 74 transfer states, checked n = 24..97: True, OEIS data match: True -> PROVED
A206991 (k=5): order 69, valid for n >= 72 (fails at n = 71: True), 209 transfer states, checked n = 72..280: True, OEIS data match: True -> PROVED
A206992 (k=6): order 192, valid for n >= 195 (fails at n = 194: True), 587 transfer states, checked n = 195..781: True, OEIS data match: True -> PROVED
A206993 (k=7): order 585, valid for n >= 588 (fails at n = 587: True), 1650 transfer states, checked n = 588..2237: True, OEIS data match: True -> PROVED
```

## Lean 4 proof for A206989

[`lean/A206989.lean`](lean/A206989.lean) proves Hardin's formula for A206989 in Lean 4 with Mathlib.
It contains no `sorry`. The statement is about the OEIS definition itself: the number of good
`Fin n → Fin 3 → Bool` arrays.

- `a206989_recurrence`: for every n ≥ 10, a(n) = 3a(n−1) + 5a(n−2) + 11a(n−3) − 5a(n−4) + a(n−5) − 3a(n−6) + a(n−7).
- `a206989_fails_at_9`: the recurrence fails at n = 9.
- `a_two`, `a_three`, `a_four`: a(2) = 49, a(3) = 174, a(4) = 840, as in the OEIS data.

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. The proof works in three
steps. First, it proves the transfer recursion on the first two rows (`G_succ`). Second, it checks one
fixed vector identity, Q(M)·M·v₀ = 0, in the kernel (`E_zero`). Third, linearity carries that identity
to every n (`E_eq_zero`).

```sh
cd lean && lake exe cache get && lake env lean A206989.lean   # Lean v4.34.1, Mathlib d13f23b
```

The wider columns k = 4 to 7 are proved by `verify.py`, but they are not formalized in Lean.

## Matching Hardin's formulas

- **k = 3:** the recurrence and the range n > 9 agree with the full text of Hardin's formula in A206989.
- **k = 4 and k = 5:** we could read only the opening of Hardin's long formulas through the fetch tool.
  The first eight coefficients agree (k = 4: 2, 17, 135, 74, −7, −1496, 492, −890; k = 5: 1, 28, 875,
  802, 2824, −131139, 34873, −770465). So do the order (21 and 69), the missing a(n−67) term for k = 5,
  and the stated ranges (n > 23, n > 71). Berlekamp–Massey gives these orders as the linear complexity of
  the sequence tails. So a correct recurrence of that order from that point on is unique, and it is the
  one proved here. A character-by-character comparison against the OEIS text is still to be done before
  any submission.

## Scope and prior work

This is a **routine transfer-matrix result**, not new mathematics in method. Rational generating
functions are guaranteed for such counts in general, for example by Theorem 2 of Ekhad, Zeilberger et
al., *The (Symbolic and Numeric) Computational Challenges of Counting 0-1 Balanced Matrices*,
arXiv:2410.07435. That paper does not compute the 000/111 case.

Searches on 17 Dec 2026 found no proof of these recurrences and no formula for k = 6 or 7: the OEIS
entries, GitHub and the web, and the arXiv paper above. The OEIS revision histories could not be read
with the tools used (robots.txt). The only other citation of A206994 found is the reference in Kaji,
Derouet-Jourdan and Ochiai, *Dappled tiling*, arXiv:1607.06138.

Proofs of Hardin's empirical recurrences for other OEIS families are being posted by many people in late
2026 (for example the-omega-institute/trureturing, het4rk, shep-analytics, mathesis-papers). This
repository claims nothing beyond the five columns above.

Produced with AI assistance (Claude, Anthropic).
