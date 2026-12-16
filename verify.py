"""Independent checker for the A206994 column recurrences (Python standard library only).

For each width k it
  1. recomputes T(n,k) exactly with a lumped transfer matrix (state = current row r and the set s of
     columns holding 1 in both the previous and the current row);
  2. checks the first terms against the OEIS data;
  3. checks that the stated recurrence fails at n = valid_from - 1 and holds for every n from
     valid_from up to valid_from + D - 1, where D is the number of transfer states.

Why step 3 is a proof: a(n) = 1^T M^(n-1) s0 with M a D x D matrix, so for n > d the residual
r(n) = a(n) - sum_i c_i a(n-i) is of the form x^T M^n y and satisfies the monic order-D recurrence
given by the characteristic polynomial of M (Cayley-Hamilton). D consecutive zeros force r(n) = 0 for
all later n.
"""
import json, sys

OEIS_DATA = {3: [7, 49, 174, 840, 3858, 17460], 4: [13, 169, 840, 6510, 46878, 329952],
             5: [24, 576, 3858, 46878, 516724, 5517786], 6: [44, 1936, 17460, 329952, 5517786, 88819714],
             7: [81, 6561, 80070, 2371090, 60684900, 1482397764]}
A_NUMBER = {3: "A206989", 4: "A206990", 5: "A206991", 6: "A206992", 7: "A206993"}


def admissible_rows(k):
    # no three horizontally consecutive zeros
    return [r for r in range(1 << k) if all(((~r >> i) & 7) != 7 for i in range(k - 2))]


def count(k, N):
    R = admissible_rows(k)
    index, order, succ = {}, [], []

    def sid(st):
        if st not in index:
            index[st] = len(order)
            order.append(st)
        return index[st]

    vec0 = [sid((r, 0)) for r in R]
    i = 0
    while i < len(order):
        r, s = order[i]
        # the new row may not put a 1 in a column already holding two vertical 1s
        succ.append([sid((r2, r & r2)) for r2 in R if s & r2 == 0])
        i += 1
    D = len(order)
    vec = [0] * D
    for j in vec0:
        vec[j] += 1
    a = [None, sum(vec)]
    for _ in range(2, N + 1):
        new = [0] * D
        for i, lst in enumerate(succ):
            if vec[i]:
                for j in lst:
                    new[j] += vec[i]
        vec = new
        a.append(sum(vec))
    return a, D


def main(widths):
    ok_all = True
    for k in widths:
        cert = json.load(open(f"certificates/rec_k{k}.json"))
        c, lo = cert["coefficients"], cert["valid_from"]
        d = len(c)
        # D from a cheap first pass, then enough terms for the consecutive check
        _, D = count(k, 2)
        N = lo + D + 5
        a, D2 = count(k, N)
        assert D == D2
        data_ok = a[1:7] == OEIS_DATA[k]
        res = lambda n: a[n] - sum(c[i - 1] * a[n - i] for i in range(1, d + 1))
        fails_before = res(lo - 1) != 0
        holds = all(res(n) == 0 for n in range(lo, lo + D))
        ok = data_ok and fails_before and holds
        ok_all &= ok
        print(f"{A_NUMBER[k]} (k={k}): order {d}, valid for n >= {lo} (fails at n = {lo - 1}: {fails_before}), "
              f"{D} transfer states, checked n = {lo}..{lo + D - 1}: {holds}, OEIS data match: {data_ok} -> "
              f"{'PROVED' if ok else 'FAILED'}", flush=True)
    return ok_all


if __name__ == "__main__":
    widths = [int(x) for x in sys.argv[1:]] or [3, 4, 5, 6, 7]
    sys.exit(0 if main(widths) else 1)
