"""Numerical checks for 'A mixed mean square of L(1, chi)'.

For a prime p and k >= 1, M_k(p) = (2/(p-1)) sum over the odd characters chi mod p of |L(1, chi) L(1, chibar^k chi_{-4})|^2,
computed exactly up to floating point from first Bernoulli numbers:
  |L(1, psi)| = pi |sum_{n < q} n psibar(n)| / q^{3/2} for psi odd primitive mod q,
with q = p for chi and q = 4p for chibar^k chi_{-4} (primitive when chi^k != 1; for k odd this character is even, and
|L(1, psi)| = |sum_{n < q} psibar(n) log sin(pi n/q)| / sqrt(q) is used instead); when chi^k = 1 the second factor is
L(1, chi_{-4}) (1 - chi_{-4}(p)/p) = (pi/4)(1 - chi_{-4}(p)/p). The sums over n are evaluated for all characters at once by
an FFT over the index of a primitive root. The limit is
  C_k = (pi^4/48) L(k+1, chi_{-4})^2 / ((1 - 2^{-2k-2}) zeta(2k+2)),
evaluated from the series (alternating series to 2*10^6 terms; zeta with an integral tail bound). Also checked: C_2 = 5 pi^4/256, and the local factor identity against a direct average over the circle.
"""
import numpy as np, sys

def prim_root(p):
    fs = []; m = p - 1; d = 2
    while d * d <= m:
        if m % d == 0:
            fs.append(d)
            while m % d == 0: m //= d
        d += 1
    if m > 1: fs.append(m)
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fs))

def chi4(n):
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)

def Mk(p, ks):
    g = prim_root(p); n1 = p - 1
    pw = np.empty(n1, dtype=np.int64); x = 1
    for j in range(n1):
        pw[j] = x; x = x * g % p
    # V[t] = sum_a a chi_t(a), chi_t(g^j) = e(j t / (p-1))
    V = np.fft.ifft(pw.astype(float)) * n1
    # S(r) = sum_{n = r mod p, n < 4p} n chi_{-4}(n)
    r = pw
    S = np.zeros(n1)
    for c in range(4):
        n = r + c * p
        w = np.where(n % 2 == 0, 0, np.where(n % 4 == 1, 1, -1))
        S += n * w
    U = np.fft.ifft(S) * n1
    # for even psi: |L(1, psi)| = |sum_{n < q} psibar(n) log sin(pi n/q)| / sqrt(q)
    Slog = np.zeros(n1)
    for c in range(4):
        n = r + c * p
        w = np.where(n % 2 == 0, 0, np.where(n % 4 == 1, 1, -1))
        Slog += w * np.log(np.sin(np.pi * n / (4 * p)))
    Ulog = np.fft.ifft(Slog) * n1
    t = np.arange(n1); odd = (t % 2 == 1)
    L1sq = (np.pi * np.abs(V) / p ** 1.5) ** 2
    out = {}
    for k in ks:
        idx = (k * t) % n1
        L2sq = np.where(idx % 2 == 0, (np.pi * np.abs(U[idx]) / (4 * p) ** 1.5) ** 2,
                        np.abs(Ulog[idx]) ** 2 / (4 * p))
        triv = idx == 0
        L2sq[triv] = (np.pi / 4 * (1 - chi4(p) / p)) ** 2
        out[k] = float(np.sum(L1sq[odd] * L2sq[odd]) / (n1 / 2))
    return out

def Ck(k):
    s = k + 1
    n = np.arange(0, 2_000_000, dtype=float)
    L = float(np.sum((-1.0) ** n / (2 * n + 1) ** s))          # error below the first omitted term
    m = np.arange(1, 100_000, dtype=float)
    Z = float(np.sum(m ** (-(2 * s)))) + 100_000.0 ** (1 - 2 * s) / (2 * s - 1)
    return np.pi ** 4 / 48 * L ** 2 / ((1 - 2.0 ** (-2 * s)) * Z)

def local_check():
    """localFactor(k, x, eps) against a direct average of |1-zx|^-2 |1-eps zbar^k x|^-2 over N points of the circle."""
    worst = 0.0
    for k in (1, 2, 3, 6):
        for x in (1 / 3, 1 / 5, 1 / 7, 0.5):
            for eps in (1, -1):
                N = 4096
                z = np.exp(2j * np.pi * np.arange(N) / N)
                avg = np.mean(1 / np.abs(1 - z * x) ** 2 / np.abs(1 - eps * np.conj(z) ** k * x) ** 2)
                cf = (1 - x * x) ** -2 * (1 + eps * x ** (k + 1)) / (1 - eps * x ** (k + 1))
                worst = max(worst, abs(avg - cf))
    return worst

if __name__ == "__main__":
    ks = (1, 2, 3, 4, 6)
    print("local factor vs circle average (4096 points), max abs difference: %.2e" % local_check())
    print("closed form: C_2 = %.12f, 5 pi^4/256 = %.12f" % (Ck(2), 5 * np.pi ** 4 / 256))
    print("C_k:", {k: round(Ck(k), 6) for k in ks}, " pi^4/48 =", round(np.pi ** 4 / 48, 6))
    for p in (10007, 100003, 1000003, 4000037):
        m = Mk(p, ks)
        print("p = %d: " % p + ", ".join("k=%d: M=%.6f (M-C=%+.2e)" % (k, m[k], m[k] - Ck(k)) for k in ks))
        sys.stdout.flush()
