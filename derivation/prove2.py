import sys, json
from fractions import Fraction
from a206994 import terms, solve_rec
k=int(sys.argv[1]); N=int(sys.argv[2]); d=int(sys.argv[3])
seq,D=terms(k,N)
c=solve_rec(seq, 300, d)
assert all(x.denominator==1 for x in c), "non-integer coefficient"
c=[int(x) for x in c]
print("first coefficients:", c[:8]); print("zero coefficients at lags:", [i+1 for i,x in enumerate(c) if x==0])
def holds(n): return seq[n]==sum(c[i-1]*seq[n-i] for i in range(1,d+1))
ok=[n for n in range(2+d, N+1) if holds(n)]
first_fail=[n for n in range(2+d,N+1) if not holds(n)]
print("fails at n =", first_fail[-5:] if first_fail else None, "| holds for all n in [%d,%d]"%(max(first_fail)+1 if first_fail else 2+d, N))
lo=max(first_fail)+1 if first_fail else 2+d
print("consecutive verified:", N-lo+1, "needed (states):", D, "PROOF OK" if N-lo+1>=D else "NOT ENOUGH")
json.dump({"k":k,"order":d,"coefficients":c,"valid_from":lo,"verified_to":N,"states":D}, open(f"rec_k{k}.json","w"))
