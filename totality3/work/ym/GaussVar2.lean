/-
  ym/GaussVar2 — T45, G78m 6f-A′-1b: a lower bound for the slack in the discrete Gaussian variance bound.
    gs1        gs1 x n = Σ_{i<n} x^i
    gs1_mul    (1 − x) gs1 x n = 1 − x^n
    gs1_low    (2r+1) x^r ≤ gs1 x (2r+1)                       (AM–GM on x^i, x^{2r−i})
    one_sub    (2r+1)(1 − x) x^r ≤ 1 − x^{2r+1}
    oddSq M    = Σ_{i ≤ M} (2i+1)²
    resid      (1 − x)² x^{2M} oddSq M ≤ Σ_{i<2M+2} x^{2i} − (2M+2) x^{2M+1}      (Q_{m+1} = x² Q_m + (1 − x^{2m+1})²)
    slack_eq   (N+1)(x^{N²} − x^{(N+2)²}) = 2(N+1)²(1 − x²) x^{(N+1)²} + (N+1)(1 − x²) x^{N²} Q_{N+1}
    slack_low  wl x N + 2(N+1)²(1 − x²) x^{(N+1)²} ≤ (N+1)(x^{N²} − x^{(N+2)²}),
               wl x N = (N+1)(1 − x²)(1 − x)² x^{N² + 2N} oddSq N
    var_low    (1 − x²) V_N + (N+1) x^{N²} + N x^{(N+1)²} + Σ_{M<N} wl x M ≤ ϑ₃⁽ᴺ⁾(x)
  With oddSq N = (N+1)(2N+1)(2N+3)/3 the slack sum is ≈ √π·√s for x = e^{−s} → 1 (the true size of
  ϑ₃ − (1 − x²)Σ c² x^{c²}), which beats the ϑ₄ part of 6f-A′-1 (ThetaBound3) by a factor ≥ 3 for s ≤ 0.235.
  Lean 4 core only, no axioms.
-/
import ym.GaussVar
import ym.ThetaBound3

namespace GaussVar2

open YMChain LinkIntegral SU2Char GaussVar

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- gs1 x n = Σ_{i<n} x^i -/
def gs1 (x : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add K.one (K.mul x (gs1 x n))

/-- gs1 x (n+1) = gs1 x n + x^n -/
theorem gs1_top (x : R) : ∀ n, gs1 K x (n + 1) = K.add (gs1 K x n) (pwR K x n)
  | 0 => by
    show K.add K.one (K.mul x K.zero) = K.add K.zero K.one
    lib_ring
  | n + 1 => by
    show K.add K.one (K.mul x (gs1 K x (n + 1))) = K.add (K.add K.one (K.mul x (gs1 K x n))) (K.mul (pwR K x n) x)
    rw [gs1_top x n]
    generalize gs1 K x n = g
    generalize pwR K x n = p
    lib_ring

/-- (1 − x) gs1 x n = 1 − x^n -/
theorem gs1_mul (x : R) : ∀ n, K.mul (K.add K.one (K.neg x)) (gs1 K x n) = K.add K.one (K.neg (pwR K x n))
  | 0 => by
    show K.mul (K.add K.one (K.neg x)) K.zero = K.add K.one (K.neg K.one)
    lib_ring
  | n + 1 => by
    have ih := gs1_mul x n
    show K.mul (K.add K.one (K.neg x)) (K.add K.one (K.mul x (gs1 K x n))) = K.add K.one (K.neg (K.mul (pwR K x n) x))
    have e : K.mul (K.add K.one (K.neg x)) (K.add K.one (K.mul x (gs1 K x n)))
        = K.add (K.add K.one (K.neg x)) (K.mul x (K.mul (K.add K.one (K.neg x)) (gs1 K x n))) := by
      generalize gs1 K x n = g
      lib_ring
    rw [e, ih]
    generalize pwR K x n = p
    lib_ring

/-- **(2r+1) x^r ≤ Σ_{i ≤ 2r} x^i** for 0 ≤ x -/
theorem gs1_low (x : R) (hx : O.le K.zero x) : ∀ r, O.le (K.mul (cN K (2 * r + 1)) (pwR K x r)) (gs1 K x (2 * r + 1))
  | 0 => by
    have e : K.mul (cN K (2 * 0 + 1)) (pwR K x 0) = gs1 K x (2 * 0 + 1) := by
      show K.mul (K.add K.one K.zero) K.one = K.add K.one (K.mul x K.zero)
      lib_ring
    rw [e]; exact O.le_refl _
  | r + 1 => by
    have a := amgm1 K O x (r + 1)
    have b := O.mul_le_mul_right _ _ _ (gs1_low x hx r) hx
    have c := O.add_le_add _ _ _ _ a b
    have eL : K.add (K.mul (AltDiff.two K) (pwR K x (r + 1))) (K.mul (K.mul (cN K (2 * r + 1)) (pwR K x r)) x)
        = K.mul (cN K (2 * (r + 1) + 1)) (pwR K x (r + 1)) := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by lib_nat]
      show K.add (K.mul (K.add K.one K.one) (K.mul (pwR K x r) x)) (K.mul (K.mul (cN K (2 * r + 1)) (pwR K x r)) x)
        = K.mul (K.add K.one (K.add K.one (cN K (2 * r + 1)))) (K.mul (pwR K x r) x)
      generalize pwR K x r = p
      generalize cN K (2 * r + 1) = q
      lib_ring
    have eR : K.add (K.add K.one (pwR K x (2 * (r + 1)))) (K.mul (gs1 K x (2 * r + 1)) x)
        = gs1 K x (2 * (r + 1) + 1) := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by lib_nat, show 2 * (r + 1) = (2 * r + 1) + 1 by lib_nat]
      show _ = K.add K.one (K.mul x (gs1 K x (2 * r + 1 + 1)))
      rw [gs1_top K x (2 * r + 1)]
      show K.add (K.add K.one (K.mul (pwR K x (2 * r + 1)) x)) (K.mul (gs1 K x (2 * r + 1)) x)
        = K.add K.one (K.mul x (K.add (gs1 K x (2 * r + 1)) (pwR K x (2 * r + 1))))
      generalize gs1 K x (2 * r + 1) = g
      generalize pwR K x (2 * r + 1) = p
      lib_ring
    rw [eL, eR] at c
    exact c

/-- **(2r+1)(1 − x) x^r ≤ 1 − x^{2r+1}** for 0 ≤ x ≤ 1 -/
theorem one_sub (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (r : Nat) :
    O.le (K.mul (cN K (2 * r + 1)) (K.mul (K.add K.one (K.neg x)) (pwR K x r))) (K.add K.one (K.neg (pwR K x (2 * r + 1)))) := by
  have h1x : O.le K.zero (K.add K.one (K.neg x)) := AltSum.le_sub K O _ _ hx1
  have g := O.mul_le_mul_right _ _ _ (gs1_low K O x hx0 r) h1x
  have m := gs1_mul K x (2 * r + 1)
  rw [show K.mul (gs1 K x (2 * r + 1)) (K.add K.one (K.neg x)) = K.mul (K.add K.one (K.neg x)) (gs1 K x (2 * r + 1)) by
    generalize gs1 K x (2 * r + 1) = q; lib_ring, m] at g
  rw [show K.mul (cN K (2 * r + 1)) (K.mul (K.add K.one (K.neg x)) (pwR K x r))
      = K.mul (K.mul (cN K (2 * r + 1)) (pwR K x r)) (K.add K.one (K.neg x)) by
    generalize cN K (2 * r + 1) = c; generalize pwR K x r = p; lib_ring]
  exact g

/-- oddSq M = Σ_{i ≤ M} (2i+1)² -/
def oddSq : Nat → R
  | 0 => K.one
  | M + 1 => K.add (oddSq M) (K.mul (cN K (2 * M + 3)) (cN K (2 * M + 3)))

theorem oddSq_nn (h1 : O.le K.zero K.one) : ∀ M, O.le K.zero (oddSq K M)
  | 0 => h1
  | M + 1 => by
    have := O.add_le_add _ _ _ _ (oddSq_nn h1 M) (ThetaBound.sq_nn K O (cN K (2 * M + 3)))
    rw [K.zero_add] at this
    exact this

/-- **AM–GM residual**: (1 − x)² x^{2M} Σ_{i≤M}(2i+1)² ≤ Σ_{i<2M+2} x^{2i} − (2M+2) x^{2M+1} -/
theorem resid (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) : ∀ M,
    O.le (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (K.mul (pwR K x (2 * M)) (oddSq K M)))
      (K.add (gs K x (2 * M + 2)) (K.neg (K.mul (cN K (2 * M + 2)) (pwR K x (2 * M + 1)))))
  | 0 => by
    have e : K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (K.mul (pwR K x (2 * 0)) (oddSq K 0))
        = K.add (gs K x (2 * 0 + 2)) (K.neg (K.mul (cN K (2 * 0 + 2)) (pwR K x (2 * 0 + 1)))) := by
      show K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (K.mul K.one K.one)
        = K.add (K.add K.one (K.mul (K.mul x x) (K.add K.one (K.mul (K.mul x x) K.zero))))
          (K.neg (K.mul (K.add K.one (K.add K.one K.zero)) (K.mul K.one x)))
      lib_ring
    rw [e]; exact O.le_refl _
  | M + 1 => by
    have ih := resid h1 x hx0 hx1 M
    have hxx : O.le K.zero (K.mul x x) := O.mul_nonneg _ _ hx0 hx0
    have a := O.mul_le_mul_right _ _ _ ih hxx
    -- (2M+3)(1−x)x^{M+1} ≤ 1 − x^{2M+3}, squared
    have os := one_sub K O x hx0 hx1 (M + 1)
    have hnn : O.le K.zero (K.mul (cN K (2 * (M + 1) + 1)) (K.mul (K.add K.one (K.neg x)) (pwR K x (M + 1)))) :=
      O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (AltSum.le_sub K O _ _ hx1) (ThetaDup5.pw_nn K O x hx0 h1 _))
    have hc : O.le K.zero (K.add K.one (K.neg (pwR K x (2 * (M + 1) + 1)))) := O.le_trans _ _ _ hnn os
    have hnc : O.le (K.neg (K.add K.one (K.neg (pwR K x (2 * (M + 1) + 1))))) K.zero := by
      apply ThetaLow.le_of_sub K O
      rw [show K.add K.zero (K.neg (K.neg (K.add K.one (K.neg (pwR K x (2 * (M + 1) + 1))))))
        = K.add K.one (K.neg (pwR K x (2 * (M + 1) + 1))) by lib_ring]
      exact hc
    have sq := ThetaBound.sq_le K O _ _ ⟨O.le_trans _ _ _ hnc hnn, os⟩
    have c := O.add_le_add _ _ _ _ a sq
    have eL : K.add (K.mul (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (K.mul (pwR K x (2 * M)) (oddSq K M))) (K.mul x x))
          (K.mul (K.mul (cN K (2 * (M + 1) + 1)) (K.mul (K.add K.one (K.neg x)) (pwR K x (M + 1))))
            (K.mul (cN K (2 * (M + 1) + 1)) (K.mul (K.add K.one (K.neg x)) (pwR K x (M + 1)))))
        = K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (K.mul (pwR K x (2 * (M + 1))) (oddSq K (M + 1))) := by
      rw [show 2 * (M + 1) = (M + 1) + (M + 1) by lib_nat, GKS.pwR_add K x (M + 1) (M + 1),
        show (M + 1) + (M + 1) + 1 = 2 * M + 3 by lib_nat]
      show _ = K.mul _ (K.mul _ (K.add (oddSq K M) (K.mul (cN K (2 * M + 3)) (cN K (2 * M + 3)))))
      rw [show pwR K x (2 * M) = K.mul (pwR K x M) (pwR K x M) by
        rw [show 2 * M = M + M by lib_nat, GKS.pwR_add K x M M]]
      show K.add (K.mul (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (K.mul (K.mul (pwR K x M) (pwR K x M)) (oddSq K M))) (K.mul x x))
          (K.mul (K.mul (cN K (2 * M + 3)) (K.mul (K.add K.one (K.neg x)) (K.mul (pwR K x M) x)))
            (K.mul (cN K (2 * M + 3)) (K.mul (K.add K.one (K.neg x)) (K.mul (pwR K x M) x))))
        = K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x)))
          (K.mul (K.mul (K.mul (pwR K x M) x) (K.mul (pwR K x M) x)) (K.add (oddSq K M) (K.mul (cN K (2 * M + 3)) (cN K (2 * M + 3)))))
      generalize pwR K x M = p
      generalize oddSq K M = o
      generalize cN K (2 * M + 3) = c
      lib_ring
    have eR : K.add (K.mul (K.add (gs K x (2 * M + 2)) (K.neg (K.mul (cN K (2 * M + 2)) (pwR K x (2 * M + 1))))) (K.mul x x))
          (K.mul (K.add K.one (K.neg (pwR K x (2 * (M + 1) + 1)))) (K.add K.one (K.neg (pwR K x (2 * (M + 1) + 1)))))
        = K.add (gs K x (2 * (M + 1) + 2)) (K.neg (K.mul (cN K (2 * (M + 1) + 2)) (pwR K x (2 * (M + 1) + 1)))) := by
      rw [show 2 * (M + 1) + 2 = (2 * M + 2) + 1 + 1 by lib_nat, show 2 * (M + 1) + 1 = 2 * M + 3 by lib_nat]
      show _ = K.add (K.add K.one (K.mul (K.mul x x) (gs K x (2 * M + 2 + 1))))
        (K.neg (K.mul (K.add K.one (K.add K.one (cN K (2 * M + 2)))) (pwR K x (2 * M + 3))))
      rw [gs_top K x (2 * M + 2), show 2 * (2 * M + 2) = (2 * M + 1) + (2 * M + 3) by lib_nat,
        GKS.pwR_add K x (2 * M + 1) (2 * M + 3)]
      show K.add (K.mul (K.add (gs K x (2 * M + 2)) (K.neg (K.mul (cN K (2 * M + 2)) (pwR K x (2 * M + 1))))) (K.mul x x))
          (K.mul (K.add K.one (K.neg (K.mul (K.mul (pwR K x (2 * M + 1)) x) x))) (K.add K.one (K.neg (K.mul (K.mul (pwR K x (2 * M + 1)) x) x))))
        = K.add (K.add K.one (K.mul (K.mul x x) (K.add (gs K x (2 * M + 2))
            (K.mul (pwR K x (2 * M + 1)) (K.mul (K.mul (pwR K x (2 * M + 1)) x) x)))))
          (K.neg (K.mul (K.add K.one (K.add K.one (cN K (2 * M + 2)))) (K.mul (K.mul (pwR K x (2 * M + 1)) x) x)))
      generalize gs K x (2 * M + 2) = g
      generalize pwR K x (2 * M + 1) = p
      generalize cN K (2 * M + 2) = c
      lib_ring
    rw [eL, eR] at c
    exact c

/-- the slack lower-bound term wl x N = (N+1)(1 − x²)(1 − x)² x^{N²} x^{2N} oddSq N -/
def wl (x : R) (N : Nat) : R :=
  K.mul (cN K (N + 1)) (K.mul (K.add K.one (K.neg (K.mul x x)))
    (K.mul (pwR K x (N * N)) (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (K.mul (pwR K x (2 * N)) (oddSq K N)))))

/-- **slack lower bound** -/
theorem slack_low (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (N : Nat) :
    O.le (K.add (wl K x N) (K.mul (AltDiff.two K) (K.mul (K.mul (cN K (N + 1)) (cN K (N + 1)))
        (K.mul (K.add K.one (K.neg (K.mul x x))) (pwR K x ((N + 1) * (N + 1)))))))
      (K.mul (cN K (N + 1)) (K.add (pwR K x (N * N)) (K.neg (pwR K x ((N + 1 + 1) * (N + 1 + 1)))))) := by
  have q := ThetaBound3.sq_unit K O x hx0 hx1
  have h1x : O.le K.zero (K.add K.one (K.neg (K.mul x x))) := AltSum.le_sub K O _ _ q.2
  have r := resid K O h1 x hx0 hx1 N
  have r1 := O.mul_le_mul_right _ _ _ r (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (N + 1))
    (O.mul_nonneg _ _ h1x (ThetaDup5.pw_nn K O x hx0 h1 (N * N))))
  have r2 := O.add_le_add _ _ _ _ r1 (O.le_refl (K.mul (AltDiff.two K) (K.mul (K.mul (cN K (N + 1)) (cN K (N + 1)))
        (K.mul (K.add K.one (K.neg (K.mul x x))) (pwR K x ((N + 1) * (N + 1)))))))
  have eL : K.add (K.mul (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (K.mul (pwR K x (2 * N)) (oddSq K N)))
        (K.mul (cN K (N + 1)) (K.mul (K.add K.one (K.neg (K.mul x x))) (pwR K x (N * N)))))
        (K.mul (AltDiff.two K) (K.mul (K.mul (cN K (N + 1)) (cN K (N + 1)))
          (K.mul (K.add K.one (K.neg (K.mul x x))) (pwR K x ((N + 1) * (N + 1))))))
      = K.add (wl K x N) (K.mul (AltDiff.two K) (K.mul (K.mul (cN K (N + 1)) (cN K (N + 1)))
          (K.mul (K.add K.one (K.neg (K.mul x x))) (pwR K x ((N + 1) * (N + 1)))))) := by
    show _ = K.add (K.mul (cN K (N + 1)) (K.mul (K.add K.one (K.neg (K.mul x x)))
        (K.mul (pwR K x (N * N)) (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (K.mul (pwR K x (2 * N)) (oddSq K N)))))) _
    generalize K.mul (AltDiff.two K) (K.mul (K.mul (cN K (N + 1)) (cN K (N + 1)))
          (K.mul (K.add K.one (K.neg (K.mul x x))) (pwR K x ((N + 1) * (N + 1))))) = Z
    generalize cN K (N + 1) = c
    generalize pwR K x (N * N) = p
    generalize pwR K x (2 * N) = p2
    generalize oddSq K N = o
    lib_ring
  have eR : K.add (K.mul (K.add (gs K x (2 * N + 2)) (K.neg (K.mul (cN K (2 * N + 2)) (pwR K x (2 * N + 1)))))
        (K.mul (cN K (N + 1)) (K.mul (K.add K.one (K.neg (K.mul x x))) (pwR K x (N * N)))))
        (K.mul (AltDiff.two K) (K.mul (K.mul (cN K (N + 1)) (cN K (N + 1)))
          (K.mul (K.add K.one (K.neg (K.mul x x))) (pwR K x ((N + 1) * (N + 1))))))
      = K.mul (cN K (N + 1)) (K.add (pwR K x (N * N)) (K.neg (pwR K x ((N + 1 + 1) * (N + 1 + 1))))) := by
    have m := gs_mul K x (2 * N + 2)
    have e1 : K.mul (K.add (gs K x (2 * N + 2)) (K.neg (K.mul (cN K (2 * N + 2)) (pwR K x (2 * N + 1)))))
          (K.mul (cN K (N + 1)) (K.mul (K.add K.one (K.neg (K.mul x x))) (pwR K x (N * N))))
        = K.add (K.mul (K.mul (K.add K.one (K.neg (K.mul x x))) (gs K x (2 * N + 2))) (K.mul (cN K (N + 1)) (pwR K x (N * N))))
          (K.neg (K.mul (K.mul (cN K (2 * N + 2)) (pwR K x (2 * N + 1)))
            (K.mul (cN K (N + 1)) (K.mul (K.add K.one (K.neg (K.mul x x))) (pwR K x (N * N)))))) := by
      generalize gs K x (2 * N + 2) = g
      generalize cN K (2 * N + 2) = c2
      generalize pwR K x (2 * N + 1) = p1
      generalize cN K (N + 1) = c
      generalize pwR K x (N * N) = p
      lib_ring
    rw [e1, m, show 2 * N + 2 = (N + 1) + (N + 1) by lib_nat, SU2Char.cN_add K (N + 1),
      show (N + 1 + 1) * (N + 1 + 1) = N * N + 2 * ((N + 1) + (N + 1)) by lib_nat,
      GKS.pwR_add K x (N * N) (2 * ((N + 1) + (N + 1))),
      show (N + 1) * (N + 1) = N * N + (2 * N + 1) by lib_nat, GKS.pwR_add K x (N * N) (2 * N + 1)]
    show _ = K.mul (cN K (N + 1)) (K.add (pwR K x (N * N)) (K.neg (K.mul (pwR K x (N * N)) (pwR K x (2 * ((N + 1) + (N + 1)))))))
    generalize pwR K x (2 * ((N + 1) + (N + 1))) = p4
    generalize pwR K x (2 * N + 1) = p1
    generalize cN K (N + 1) = c
    generalize pwR K x (N * N) = p
    show K.add (K.add (K.mul (K.add K.one (K.neg p4)) (K.mul c p)) (K.neg (K.mul (K.mul (K.add c c) p1)
        (K.mul c (K.mul (K.add K.one (K.neg (K.mul x x))) p)))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul c c) (K.mul (K.add K.one (K.neg (K.mul x x))) (K.mul p p1))))
      = K.mul c (K.add p (K.neg (K.mul p p4)))
    lib_ring
  rw [eL, eR] at r2
  exact r2

/-- **variance bound with slack**: (1 − x²) V_N + (N+1) x^{N²} + N x^{(N+1)²} + Σ_{M<N} wl x M ≤ ϑ₃⁽ᴺ⁾(x) -/
def W (x : R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (W x N) (wl K x N)

theorem var_low (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) : ∀ N,
    O.le (K.add (K.add (K.mul (K.add K.one (K.neg (K.mul y y))) (V K y N))
        (K.add (K.mul (cN K (N + 1)) (pwR K y (N * N))) (K.mul (cN K N) (pwR K y ((N + 1) * (N + 1)))))) (W K y N))
      (AltDiff.tU K (fun c => pwR K y (c * c)) N)
  | 0 => by
    have e : K.add (K.add (K.mul (K.add K.one (K.neg (K.mul y y))) (V K y 0))
        (K.add (K.mul (cN K (0 + 1)) (pwR K y (0 * 0))) (K.mul (cN K 0) (pwR K y ((0 + 1) * (0 + 1)))))) (W K y 0)
        = AltDiff.tU K (fun c => pwR K y (c * c)) 0 := by
      show K.add (K.add (K.mul (K.add K.one (K.neg (K.mul y y))) K.zero)
          (K.add (K.mul (K.add K.one K.zero) (pwR K y (0 * 0))) (K.mul K.zero (pwR K y ((0 + 1) * (0 + 1)))))) K.zero
          = pwR K y (0 * 0)
      generalize pwR K y (0 * 0) = p
      generalize pwR K y ((0 + 1) * (0 + 1)) = r
      lib_ring
    rw [e]; exact O.le_refl _
  | N + 1 => by
    have ih := var_low h1 y hy0 hy1 N
    have pr := slack_low K O h1 y hy0 hy1 N
    have s := O.add_le_add _ _ _ _ ih pr
    have s2 := O.add_le_add _ _ _ _ s (O.le_refl (K.add (K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1))))
      (K.neg (K.mul (cN K (N + 1)) (K.add (pwR K y (N * N)) (K.neg (pwR K y ((N + 1 + 1) * (N + 1 + 1)))))))))
    have eL : K.add (K.add (K.add (K.add (K.mul (K.add K.one (K.neg (K.mul y y))) (V K y N))
          (K.add (K.mul (cN K (N + 1)) (pwR K y (N * N))) (K.mul (cN K N) (pwR K y ((N + 1) * (N + 1)))))) (W K y N))
          (K.add (wl K y N) (K.mul (AltDiff.two K) (K.mul (K.mul (cN K (N + 1)) (cN K (N + 1)))
            (K.mul (K.add K.one (K.neg (K.mul y y))) (pwR K y ((N + 1) * (N + 1))))))))
        (K.add (K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1))))
          (K.neg (K.mul (cN K (N + 1)) (K.add (pwR K y (N * N)) (K.neg (pwR K y ((N + 1 + 1) * (N + 1 + 1))))))))
        = K.add (K.add (K.mul (K.add K.one (K.neg (K.mul y y))) (V K y (N + 1)))
          (K.add (K.mul (cN K (N + 1 + 1)) (pwR K y ((N + 1) * (N + 1))))
            (K.mul (cN K (N + 1)) (pwR K y ((N + 1 + 1) * (N + 1 + 1)))))) (W K y (N + 1)) := by
      show _ = K.add (K.add (K.mul (K.add K.one (K.neg (K.mul y y))) (K.add (V K y N) (K.mul (K.add K.one K.one)
            (K.mul (K.mul (K.add K.one (cN K N)) (K.add K.one (cN K N))) (pwR K y ((N + 1) * (N + 1)))))))
          (K.add (K.mul (K.add K.one (K.add K.one (cN K N))) (pwR K y ((N + 1) * (N + 1))))
            (K.mul (K.add K.one (cN K N)) (pwR K y ((N + 1 + 1) * (N + 1 + 1)))))) (K.add (W K y N) (wl K y N))
      show K.add (K.add (K.add (K.add (K.mul (K.add K.one (K.neg (K.mul y y))) (V K y N))
          (K.add (K.mul (K.add K.one (cN K N)) (pwR K y (N * N))) (K.mul (cN K N) (pwR K y ((N + 1) * (N + 1)))))) (W K y N))
          (K.add (wl K y N) (K.mul (K.add K.one K.one) (K.mul (K.mul (K.add K.one (cN K N)) (K.add K.one (cN K N)))
            (K.mul (K.add K.one (K.neg (K.mul y y))) (pwR K y ((N + 1) * (N + 1))))))))
        (K.add (K.mul (K.add K.one K.one) (pwR K y ((N + 1) * (N + 1))))
          (K.neg (K.mul (K.add K.one (cN K N)) (K.add (pwR K y (N * N)) (K.neg (pwR K y ((N + 1 + 1) * (N + 1 + 1))))))))
        = _
      generalize V K y N = v
      generalize W K y N = w
      generalize wl K y N = l
      generalize cN K N = c
      generalize pwR K y (N * N) = a
      generalize pwR K y ((N + 1) * (N + 1)) = b
      generalize pwR K y ((N + 1 + 1) * (N + 1 + 1)) = d
      lib_ring
    have eR : K.add (K.add (AltDiff.tU K (fun c => pwR K y (c * c)) N)
          (K.mul (cN K (N + 1)) (K.add (pwR K y (N * N)) (K.neg (pwR K y ((N + 1 + 1) * (N + 1 + 1)))))))
        (K.add (K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1))))
          (K.neg (K.mul (cN K (N + 1)) (K.add (pwR K y (N * N)) (K.neg (pwR K y ((N + 1 + 1) * (N + 1 + 1))))))))
        = AltDiff.tU K (fun c => pwR K y (c * c)) (N + 1) := by
      show _ = K.add (AltDiff.tU K (fun c => pwR K y (c * c)) N) (K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1))))
      generalize AltDiff.tU K (fun c => pwR K y (c * c)) N = T
      generalize K.mul (cN K (N + 1)) (K.add (pwR K y (N * N)) (K.neg (pwR K y ((N + 1 + 1) * (N + 1 + 1))))) = P
      generalize K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1))) = Wv
      lib_ring
    rw [eL, eR] at s2
    exact s2

end GaussVar2

#print axioms GaussVar2.gs1_top
#print axioms GaussVar2.gs1_mul
#print axioms GaussVar2.gs1_low
#print axioms GaussVar2.one_sub
#print axioms GaussVar2.oddSq_nn
#print axioms GaussVar2.resid
#print axioms GaussVar2.slack_low
#print axioms GaussVar2.var_low
