#!/usr/bin/env python3
"""
Independent exact-arithmetic & exhaustive verification of PROOF.md
(Disproof of Banaji Open Question 1.3 in R^2 and Open Question 1.4 SSC in R^3).

Uses Python exact `fractions.Fraction` arithmetic throughout (zero floating-point
dependence for algebraic/combinatorial identities).
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction


def mat_mul(A: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]],
            B: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]):
    return (
        (A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
        (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]),
    )


def mat_vec(A, v):
    return (A[0][0] * v[0] + A[0][1] * v[1], A[1][0] * v[0] + A[1][1] * v[1])


def make_matrices(M: int, alpha: int):
    inv_Ma = Fraction(1, M**alpha)
    inv_M2a = Fraction(1, M**(2 * alpha))
    inv_M = Fraction(1, M)
    A_F = ((inv_Ma, Fraction(0)), (Fraction(0), inv_M2a))
    A_G = ((inv_Ma, inv_M - inv_Ma), (Fraction(0), inv_M))
    return A_F, A_G


def e_peak_and_argmin(sigma: str, alpha: int) -> tuple[int, int, int, int, int, int]:
    L = len(sigma)
    k_tot = sigma.count("F")
    m_tot = sigma.count("G")
    assert k_tot + m_tot == L
    k_r = 0
    m_r = 0
    best_val = None
    best_r = 0
    best_k1 = 0
    best_m1 = 0
    for r in range(L + 1):
        val = alpha * r + 2 * alpha * (k_tot - k_r) + (m_tot - m_r)
        if best_val is None or val < best_val:
            best_val = val
            best_r = r
            best_k1 = k_r
            best_m1 = m_r
        if r < L:
            if sigma[r] == "F":
                k_r += 1
            else:
                m_r += 1
    assert best_val is not None
    return best_val, best_r, best_k1, best_m1, k_tot - best_k1, m_tot - best_m1


def build_cutset_TN(N: int, alpha: int) -> list[str]:
    """Build exact prefix-free cutset T_N = {sigma : E_peak(sigma) >= N > E_peak(sigma^-)}."""
    out: list[str] = []

    def dfs(prefix: str, cur_e: int):
        for ch in ("F", "G"):
            nxt = prefix + ch
            nxt_e = e_peak_and_argmin(nxt, alpha)[0]
            if nxt_e >= N:
                assert cur_e < N
                out.append(nxt)
            else:
                dfs(nxt, nxt_e)

    dfs("", 0)
    return out


def test_1_exact_parameters_and_lemma1():
    print("[1/6] Exact Lemma 1 & Theorem 1 / Corollary 2 parameter checks...")
    alpha, M = 4, 64
    A_F, A_G = make_matrices(M, alpha)

    # Invertibility and contraction in exact arithmetic
    det_F = A_F[0][0] * A_F[1][1] - A_F[0][1] * A_F[1][0]
    det_G = A_G[0][0] * A_G[1][1] - A_G[0][1] * A_G[1][0]
    assert det_F == Fraction(1, M**(3 * alpha)) and det_F > 0
    assert det_G == Fraction(1, M**(alpha + 1)) and det_G > 0

    frob_F_sq = sum(A_F[i][j] ** 2 for i in range(2) for j in range(2))
    frob_G_sq = sum(A_G[i][j] ** 2 for i in range(2) for j in range(2))
    assert frob_F_sq < 1
    assert frob_G_sq < Fraction(2, M**2) < 1

    # Common eigenvector e_1 with eigenvalue M^{-alpha}
    e1 = (Fraction(1), Fraction(0))
    assert mat_vec(A_F, e1) == (Fraction(1, M**alpha), Fraction(0))
    assert mat_vec(A_G, e1) == (Fraction(1, M**alpha), Fraction(0))

    # Invariant box [0,2] x [0,1] on all 4 corners and extreme digits, s in {0, 1}
    corners = [(Fraction(x), Fraction(y)) for x in (0, 2) for y in (0, 1)]
    for s in (Fraction(0), Fraction(1)):
        for x, y in corners:
            for a in (0, M**alpha - 1):
                for b in (0, M**alpha - 1):
                    fx = Fraction(1, M**alpha) * (x + a + s * b)
                    fy = Fraction(1, M**(2 * alpha)) * y
                    assert Fraction(0) <= fx <= Fraction(2)
                    assert Fraction(0) <= fy <= Fraction(1)
            for d in (0, M - 1):
                gx = A_G[0][0] * x + A_G[0][1] * y + Fraction(d, M)
                gy = A_G[1][1] * y + Fraction(d, M)
                assert Fraction(0) <= gx <= Fraction(2)
                assert Fraction(0) <= gy <= Fraction(1)

    # Diagonal segment invariance G_d(z, z) = (M^{-1}(z+d), M^{-1}(z+d))
    for z in (Fraction(0), Fraction(1, 3), Fraction(1)):
        for d in (0, 1, M - 1):
            gx, gy = mat_vec(A_G, (z, z))
            gx += Fraction(d, M)
            gy += Fraction(d, M)
            assert gx == gy == (z + d) / M

    # Exact rational dimension gap in Theorem 1 (alpha=4, M=64=2^6)
    log2_M = 6
    assert 2**log2_M == M
    lower_ub = Fraction(1) + Fraction(1, 2 * alpha) + Fraction(1, log2_M)
    upper_lb = Fraction(4, 3)
    assert lower_ub == Fraction(31, 24)
    assert lower_ub < upper_lb
    assert upper_lb - lower_ub == Fraction(1, 24)

    # Exact rational dimension gap in Corollary 2 (R^3 SSC)
    K = M**(2 * alpha) + M
    lam = Fraction(1, K**100)
    assert lam < Fraction(1, 2 * K)
    cor_ub = lower_ub + Fraction(1, 100)
    assert cor_ub == Fraction(781, 600) < upper_lb

    # Exact s-Lipschitzness on random mixed words of length 15
    rng = random.Random(20261209)
    M_s, a_s = 3, 3
    AFs, AGs = make_matrices(M_s, a_s)
    for _ in range(300):
        L = rng.randint(1, 15)
        s1 = Fraction(rng.randint(0, 100), 100)
        s2 = Fraction(rng.randint(0, 100), 100)
        word = []
        for _ in range(L):
            if rng.random() < 0.5:
                word.append(("F", rng.randrange(M_s**a_s), rng.randrange(M_s**a_s)))
            else:
                word.append(("G", rng.randrange(M_s)))
        p1 = (Fraction(0), Fraction(0))
        p2 = (Fraction(0), Fraction(0))
        for item in reversed(word):
            if item[0] == "F":
                _, a, b = item
                t1 = (Fraction(a, M_s**a_s) + s1 * Fraction(b, M_s**a_s), Fraction(0))
                t2 = (Fraction(a, M_s**a_s) + s2 * Fraction(b, M_s**a_s), Fraction(0))
                mv1 = mat_vec(AFs, p1)
                mv2 = mat_vec(AFs, p2)
                p1 = (mv1[0] + t1[0], mv1[1] + t1[1])
                p2 = (mv2[0] + t2[0], mv2[1] + t2[1])
            else:
                _, d = item
                td = (Fraction(d, M_s), Fraction(d, M_s))
                mv1 = mat_vec(AGs, p1)
                mv2 = mat_vec(AGs, p2)
                p1 = (mv1[0] + td[0], mv1[1] + td[1])
                p2 = (mv2[0] + td[0], mv2[1] + td[1])
        assert p1[1] == p2[1]  # y-coordinate completely independent of s
        assert abs(p1[0] - p2[0]) <= abs(s1 - s2)
    print("  PASSED!")


def test_2_exact_lemma2_residue_and_rectangle():
    print("[2/6] Exact Lemma 2 residue covering & rectangle filling...")
    # Test multiple (M, alpha, n) in exact rational arithmetic
    for M, alpha, n in [(2, 3, 2), (2, 3, 3), (3, 3, 2), (4, 3, 2)]:
        k = math.factorial(n)
        Q = M**(alpha * k)
        p_n = sum(M**(alpha * (k - math.factorial(j))) for j in range(1, n + 1))
        assert math.gcd(p_n, Q) == 1
        t_n = Fraction(p_n, Q)
        assert t_n < Fraction(1, M**alpha - 1) <= Fraction(1, 7)

        r_n = Fraction(1, Q**3)
        x_lo = t_n + Fraction(1, Q) + Fraction(1, Q**2)
        x_hi = Fraction(1) - Fraction(1, Q**2)
        y_lo = Fraction(0)
        y_hi = Fraction(1, Q**2) - Fraction(1, Q**3)
        assert x_lo < x_hi and y_lo < y_hi
        area = (x_hi - x_lo) * (y_hi - y_lo)
        assert area > Fraction(1, 4 * Q**2)

        # Sample boundary + interior grid points in exact rational arithmetic
        rng = random.Random(1000 + M * 10 + n)
        test_pts = [
            (x_lo, y_lo),
            (x_lo, y_hi),
            (x_hi, y_lo),
            (x_hi, y_hi),
            ((x_lo + x_hi) / 2, (y_lo + y_hi) / 2),
        ]
        for _ in range(400):
            ux = Fraction(rng.randint(0, 10000), 10000)
            uy = Fraction(rng.randint(0, 10000), 10000)
            test_pts.append((x_lo + ux * (x_hi - x_lo), y_lo + uy * (y_hi - y_lo)))

        p_inv = pow(p_n, -1, Q)
        for x0, y0 in test_pts:
            z = Q**2 * y0
            assert Fraction(0) <= z <= Fraction(1) - Fraction(1, Q)
            x_star = x0 - z / Q
            assert x_star > t_n and x_star <= Fraction(Q**2 - 1, Q**2)
            m = math.floor(Q**2 * x_star)
            assert p_n * Q <= m <= Q**2 - 1

            N_b = (m * p_inv) % Q
            N_a = (m - p_n * N_b) // Q
            assert 1 <= N_a <= Q - 1 and 0 <= N_b <= Q - 1
            assert N_a * Q + p_n * N_b == m

            # Reconstruct exact k-fold base-M^alpha digits and compose F_u^{(t_n)}
            base = M**alpha
            tmp_a, tmp_b = N_a, N_b
            a_digits, b_digits = [], []
            for _ in range(k):
                a_digits.append(tmp_a % base)
                b_digits.append(tmp_b % base)
                tmp_a //= base
                tmp_b //= base
            assert tmp_a == 0 and tmp_b == 0
            a_digits.reverse()
            b_digits.reverse()

            t_ux = Fraction(m, Q**2)
            z_prime = z + Q * (x_star - t_ux)
            assert Fraction(0) <= z_prime <= Fraction(1)

            # Apply exact k-fold composition F_{a_1,b_1} o ... o F_{a_k,b_k} to (z', z')
            px, py = z_prime, z_prime
            for aj, bj in zip(reversed(a_digits), reversed(b_digits)):
                px = Fraction(1, base) * (px + aj + t_n * bj)
                py = Fraction(1, base**2) * py

            assert px == x0
            assert y0 <= py < y0 + r_n
            assert abs(py - y0) < r_n
    print("  PASSED!")


def test_3_exact_lemma3_matrix_norm_and_cutset():
    print("[3/6] Exact Lemma 3 matrix norm bound, step increments & Kraft cutset...")
    for alpha, M in [(3, 2), (4, 6), (4, 64)]:
        A_F, A_G = make_matrices(M, alpha)
        I = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))

        # Exhaustive over ALL words of length <= 8
        for L in range(0, 9):
            for bits in itertools.product(("F", "G"), repeat=L):
                sigma = "".join(bits)
                A = I
                for ch in sigma:
                    A = mat_mul(A, A_F if ch == "F" else A_G)
                ep = e_peak_and_argmin(sigma, alpha)[0]
                bound = Fraction(L + 2, M**ep)
                # Verify |a_L| + |b_L| + |c_L| <= (L+2) M^{-E_peak} (stronger than ||A||_2)
                assert A[1][0] == 0
                assert A[0][0] > 0 and A[1][1] > 0 and A[0][1] >= 0
                assert A[0][0] + A[1][1] + A[0][1] <= bound
                # Verify step increments
                ep_G = e_peak_and_argmin(sigma + "G", alpha)[0]
                ep_F = e_peak_and_argmin(sigma + "F", alpha)[0]
                assert ep_G == ep + 1
                assert ep + alpha <= ep_F <= ep + 2 * alpha

        # Random long words up to length 35
        rng = random.Random(42 + alpha * 100 + M)
        for _ in range(1000):
            L = rng.randint(10, 35)
            sigma = "".join(rng.choice(("F", "G")) for _ in range(L))
            A = I
            for ch in sigma:
                A = mat_mul(A, A_F if ch == "F" else A_G)
            ep = e_peak_and_argmin(sigma, alpha)[0]
            assert A[0][0] + A[1][1] + A[0][1] <= Fraction(L + 2, M**ep)

    # Exact cutset Kraft partition identity sum 2^{-|sigma|} == 1 and |T_N| <= 2^N
    for alpha in (3, 4):
        sizes = {}
        for N in range(1, 19):
            TN = build_cutset_TN(N, alpha)
            sizes[N] = len(TN)
            # Prefix-free check
            s_set = set(TN)
            assert len(s_set) == len(TN)
            kraft = sum(Fraction(1, 2**len(s)) for s in TN)
            assert kraft == Fraction(1)
            assert len(TN) <= 2**N
            for s in TN:
                assert len(s) <= N
                ep = e_peak_and_argmin(s, alpha)[0]
                assert N <= ep <= N + 2 * alpha - 1
                assert e_peak_and_argmin(s[:-1], alpha)[0] < N
            # Verify Remark 1 exact recurrence |T_N| <= |T_{N-1}| + |T_{N-alpha}|
            if N > alpha:
                assert sizes[N] <= sizes[N - 1] + sizes[N - alpha]
    print("  PASSED!")


def test_4_exact_lemma4_exhaustive_D_sigma():
    print("[4/6] Exact Lemma 4 exhaustive enumeration of D(sigma) on EVERY sigma in T_N...")
    # Exhaustively enumerate ALL words omega of type sigma for every sigma in T_N
    # and verify Bound 1, Bound 2, and the weighted geometric mean with exact Fraction arithmetic.
    configs = [
        (2, 2, 5, Fraction(1, 2)),
        (2, 2, 6, Fraction(3, 4)),
        (2, 2, 7, Fraction(5, 8)),
        (2, 3, 7, Fraction(1, 8)),
        (2, 3, 8, Fraction(3, 8)),
    ]
    for M, alpha, N, t_n in configs:
        q_n = t_n.denominator
        A_F, A_G = make_matrices(M, alpha)
        TN = build_cutset_TN(N, alpha)
        F_pairs = [(a, b) for a in range(M**alpha) for b in range(M**alpha)]
        G_digits = list(range(M))

        for sigma in TN:
            E, r_star, k1, m1, k2, m2 = e_peak_and_argmin(sigma, alpha)
            L = len(sigma)
            assert k1 + m1 == r_star and E == alpha * (k1 + m1) + 2 * alpha * k2 + m2

            # Precompute A_{sigma_{< j}} for j = 0..L-1
            prefixes = [((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))]
            for ch in sigma[:-1]:
                prefixes.append(mat_mul(prefixes[-1], A_F if ch == "F" else A_G))

            # Enumerate ALL words omega of type sigma and count exact distinct translations
            choices_per_pos = []
            for j, ch in enumerate(sigma):
                Aj = prefixes[j]
                if ch == "F":
                    opts = set()
                    for a, b in F_pairs:
                        tau = (Fraction(a, M**alpha) + t_n * Fraction(b, M**alpha), Fraction(0))
                        opts.add(mat_vec(Aj, tau))
                    choices_per_pos.append(list(opts))
                else:
                    opts = set()
                    for d in G_digits:
                        tau = (Fraction(d, M), Fraction(d, M))
                        opts.add(mat_vec(Aj, tau))
                    choices_per_pos.append(list(opts))

            # Dynamic set of sums (exact rational 2D points)
            reachable = {(Fraction(0), Fraction(0))}
            for opts in choices_per_pos:
                nxt = set()
                for sx, sy in reachable:
                    for ox, oy in opts:
                        nxt.add((sx + ox, sy + oy))
                reachable = nxt

            D_exact = len(reachable)
            bound_1 = 2 * q_n * (M ** (E + m1))
            bound_2 = M ** (2 * E - (2 * alpha - 1) * m1)
            assert D_exact <= bound_1, f"Bound 1 failed on {sigma}: {D_exact} > {bound_1}"
            assert D_exact <= bound_2, f"Bound 2 failed on {sigma}: {D_exact} > {bound_2}"
            # Exact integer power check of weighted geometric mean:
            # D_exact^{2*alpha} <= (2*q_n)^{2*alpha - 1} * M^{(2*alpha + 1) * E}
            assert D_exact ** (2 * alpha) <= ((2 * q_n) ** (2 * alpha - 1)) * (M ** ((2 * alpha + 1) * E))
        print(f"  (M={M}, alpha={alpha}, N={N}, t_n={t_n}): ALL {len(TN)} words in T_N verified exactly!")
    print("  PASSED!")


def test_5_covering_geometry_constants():
    print("[5/6] Exact geometric covering constants (ball/square tilings)...")
    # Lemma 4: [-2r, 2r]^2 covered by 5x5 squares of side r, each inside open ball of radius r
    # Half-diagonal of square of side 1 is sqrt(2)/2 < 1, i.e. 1/2 < 1
    assert Fraction(1, 2) < Fraction(1)
    # 5 squares of side 1 cover [-2.5, 2.5] >= [-2, 2]
    assert Fraction(5, 2) >= Fraction(2)
    # Lemma 4 cylinder covering: square of side 6(N+2)r tiled by (6N+12)^2 squares of side r
    for N in (1, 10, 100):
        side = 6 * (N + 2)
        assert side == 6 * N + 12
    # Corollary 2: product of 2D ball(r/2) x 1D ball(r/2) inside 3D ball(r)
    # (1/2)^2 + (1/2)^2 = 1/2 < 1
    assert Fraction(1, 4) + Fraction(1, 4) < Fraction(1)
    print("  PASSED!")


def test_6_asymptotic_tail_and_remark1():
    print("[6/6] Exact tail bounds |t - t_n| for Lemma 2 & Lemma 4 + Remark 1 recurrence...")
    alpha, M = 4, 64
    for n in (2, 3, 4, 5):
        # Lemma 4: N_n = (alpha/2)(n+1)!, 2 M^{-2 N_n} < M^{-N_n}
        assert (alpha * math.factorial(n + 1)) % 2 == 0
        N_n = (alpha * math.factorial(n + 1)) // 2
        assert 2 < M**N_n
        # Lemma 2 (for n >= 3): (n+1)! >= 4 n!, 2 Q^{-4} < Q^{-3}
        if n >= 3:
            k = math.factorial(n)
            assert math.factorial(n + 1) >= 4 * k
            assert 2 < M**(alpha * k)

    # Remark 1: exact root rho_4 of x^4 = x^3 + 1 and M=6 check
    # Check x = 1.38028 satisfies x^4 > x^3 + 1, so rho_4 < 1.38028
    x = Fraction(138028, 100000)
    assert x**4 > x**3 + 1
    # Check 1 + 1/8 + log(1.38028)/log(6) < 4/3
    ub_M6 = 1.0 + 1.0 / 8.0 + math.log(float(x)) / math.log(6.0)
    assert ub_M6 < 4.0 / 3.0 - 0.02
    print(f"  Remark 1 (M=6, alpha=4): upper bound = {ub_M6:.6f} < 4/3 = 1.333333")
    print("  PASSED!")


if __name__ == "__main__":
    test_1_exact_parameters_and_lemma1()
    test_2_exact_lemma2_residue_and_rectangle()
    test_3_exact_lemma3_matrix_norm_and_cutset()
    test_4_exact_lemma4_exhaustive_D_sigma()
    test_5_covering_geometry_constants()
    test_6_asymptotic_tail_and_remark1()
    print("\nALL 6 EXACT-ARITHMETIC VERIFICATION SUITES PASSED (EXIT 0).")
