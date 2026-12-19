# Draft OEIS edits

Note (19 Dec 2026): Quantavane (Arhan Canli) proved the formulas of A206989–A206991 in Lean before this work. Any comment on those three entries must credit https://github.com/arhancanli/quantavane-lean-records and https://github.com/arhancanli/quantavane-oeis-lean. The new formulas are those for A206992 and A206993.

These edits are for a registered OEIS account holder to submit. Each one adds a short proof note in the
OEIS style, as a comment, or as a formula for an entry that has none.

## A206989, A206990, A206991

Change "Empirical: " to nothing in the FORMULA line, and add this COMMENT (adjust the A-number and n):

> The recurrence in the formula section holds for n > 9 [A206990: n > 23; A206991: n > 71] and fails at
> n = 9 [23; 71]. Proof: a transfer matrix on pairs (current row, columns with 1 in the last two rows)
> gives a(n) = u^T M^(n-1) v with M of order 26 [74; 209]. The residual of the recurrence therefore
> satisfies the recurrence given by the characteristic polynomial of M, and it vanishes on 26 [74; 209]
> consecutive values. See the link. For A206989 the proof is also machine-checked in Lean 4.

LINK: `Armağan Aydoğan (with AI assistance: Claude, Anthropic), <a href="https://github.com/Armitorenk/a206994-proofs">Proofs of the column recurrences of A206994</a>, 2026.`

(The author line says that the work was done with AI assistance.)

## A206992 and A206993

Add a FORMULA (the coefficients are in certificates/rec_k6.json and rec_k7.json):

> a(n) = Sum_{i=1..192} c_i*a(n-i) for n >= 195, with the c_i given in the link (order 192). [A206993:
> order 585, n >= 588.]

The same proof comment and the same link apply.
