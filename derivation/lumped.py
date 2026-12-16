"""Lumped transfer: state = (current row r, s = columns with 1 in both previous and current row)."""
from a206994 import rows
def terms_lumped(k, N):
    R = rows(k)
    states = {}
    order = []
    def sid(st):
        if st not in states:
            states[st] = len(order); order.append(st)
        return states[st]
    start = [sid((r, 0)) for r in R]
    # build reachable transition lists
    succ = []
    i = 0
    while i < len(order):
        r, s = order[i]
        succ.append([sid((r2, r & r2)) for r2 in R if (s & r2) == 0])
        i += 1
    D = len(order)
    vec = [0] * D
    for j in start: vec[j] += 1
    out = [None, sum(vec)]
    for n in range(2, N + 1):
        new = [0] * D
        for i, sl in enumerate(succ):
            vi = vec[i]
            if vi:
                for j in sl: new[j] += vi
        vec = new
        out.append(sum(vec))
    return out, D
