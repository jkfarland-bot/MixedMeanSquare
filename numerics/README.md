# Numerical checks

`mm_check.py` (Python 3 with NumPy) computes the mixed mean square

```
M_k(p) = (2/(p-1)) ∑_{χ odd} |L(1, χ) L(1, χ̄^k χ₋₄)|²
```

at `p = 10007, 100003, 1000003, 4000037` and `k = 1, 2, 3, 4, 6`, using first Bernoulli numbers for odd characters and
`∑ ψ̄(n) log sin(πn/q)` for even ones, evaluated for all characters at once by an FFT over the index of a primitive root.
It compares `M_k(p)` with `C_k = (π⁴/48) L(k+1, χ₋₄)² / ((1 - 2^{-2k-2}) ζ(2k+2))`, checks `C_2 = 5π⁴/256`, and checks the
local factor identity against an average over 4096 points of the unit circle. Output: `mm_check_out.txt`.

These are floating-point checks at four primes. They are consistent with the theorem; they are not evidence for any
particular rate of convergence.

```
python3 mm_check.py > mm_check_out.txt
```
