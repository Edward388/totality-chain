/-
  lib/ThetaOddTel.lean — T46 shared library (agent3 request, T45 6f-A′-1): a discrete Euler–Maclaurin
  telescoping for the odd Gaussian sum  E_M(x) = Σ_{k odd < 2M} x^{k²} (1 − k²(1 − x²)).

  Continuous model: d/dt (t e^{−at²}) = e^{−at²}(1 − 2at²), so ∫ e^{−at²}(1 − 2at²) = 0.
  Discrete version, with the central difference of g(j) = j x^{j²} over the odd points k = 2i + 1:
      2 x^{k²}(1 − k²(1 − x²)) = x^{(k−1)²} Q_k(x) + [ (k+1) x^{(k+1)²} − (k−1) x^{(k−1)²} ],
      Q_k(x) = (k − 1) − 2(k² − 1) x^{2k−1} + 2k² x^{2k+1} − (k + 1) x^{4k}      (Q_k(1) = 0, Q_k'(1) = −2).
  Summing, the brackets telescope:

    oddT x i      2 x^{(2i+1)²} (1 − (2i+1)²(1 − x²))
    qpoly x i     Q_{2i+1}(x), written with m = castN i
    tel           Σ_{i<M} oddT x i = Σ_{i<M} x^{(2i)²} Q_{2i+1}(x) + 2M · x^{(2M)²}       (any commutative ring)
    tel_nonneg    0 ≤ x and Q_{2i+1}(x) ≥ 0 for i < M  ⇒  2M x^{(2M)²} ≤ Σ_{i<M} oddT x i   (ordered ring)

  (Q_k ≥ 0 on [0, 1] holds numerically for all odd k ≤ 401; it is the remaining pointwise lemma.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebPow

namespace LibThetaOddTel
open DetChain LibRing YMChain

variable {R : Type} (K : CRing R)

def ssum (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (ssum f n) (f n)

/-- 2 x^{k²}(1 − k²(1 − x²)) with k = 2i + 1. -/
def oddT (x : R) (i : Nat) : R :=
  K.mul (K.add K.one K.one) (K.mul (pw K x ((2 * i + 1) * (2 * i + 1)))
    (sub K K.one (K.mul (K.mul (K.add (K.add (castN K i) (castN K i)) K.one) (K.add (K.add (castN K i) (castN K i)) K.one))
      (sub K K.one (K.mul x x)))))

/-- Q_k(x) for k = 2i + 1: 2m − 8m(m+1) x^{4i+1} + 2(2m+1)² x^{4i+3} − (2m+2) x^{8i+4}, m = i. -/
def qpoly (x : R) (i : Nat) : R :=
  K.add (K.add (K.add (K.add (castN K i) (castN K i))
    (K.neg (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one))
      (K.mul (castN K i) (K.add (castN K i) K.one))) (pw K x (4 * i + 1)))))
    (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add (K.add (castN K i) (castN K i)) K.one) (K.add (K.add (castN K i) (castN K i)) K.one)))
      (pw K x (4 * i + 3))))
    (K.neg (K.mul (K.add (K.add (castN K i) (castN K i)) (K.add K.one K.one)) (pw K x (8 * i + 4))))

theorem e_odd (i : Nat) : (2 * i + 1) * (2 * i + 1) = (2 * i) * (2 * i) + (4 * i + 1) := by lib_nat
theorem e_next (i : Nat) : (2 * (i + 1)) * (2 * (i + 1)) = (2 * i) * (2 * i) + (4 * i + 4 * i + 4) := by lib_nat
theorem e_8 (i : Nat) : 8 * i + 4 = (4 * i + 4 * i) + 4 := by lib_nat

theorem step (x : R) (i : Nat) :
    K.add (oddT K x i) (K.mul (K.add (castN K i) (castN K i)) (pw K x ((2 * i) * (2 * i))))
      = K.add (K.mul (pw K x ((2 * i) * (2 * i))) (qpoly K x i))
          (K.mul (K.add (castN K (i + 1)) (castN K (i + 1))) (pw K x ((2 * (i + 1)) * (2 * (i + 1))))) := by
  unfold oddT qpoly
  rw [e_odd, e_next, e_8, LibChebPow.pw_add K x ((2 * i) * (2 * i)) (4 * i + 1),
    LibChebPow.pw_add K x ((2 * i) * (2 * i)) (4 * i + 4 * i + 4),
    show pw K x (4 * i + 1) = K.mul (pw K x (4 * i)) x from rfl,
    show pw K x (4 * i + 3) = K.mul (K.mul (K.mul (pw K x (4 * i)) x) x) x from rfl,
    show pw K x (4 * i + 4 * i + 4) = K.mul (K.mul (K.mul (K.mul (pw K x (4 * i + 4 * i)) x) x) x) x from rfl,
    LibChebPow.pw_add K x (4 * i) (4 * i),
    show castN K (i + 1) = K.add K.one (castN K i) from rfl]
  unfold sub
  lib_ring

/-- **Odd Gaussian telescoping (exact).** Σ_{i<M} 2x^{k²}(1 − k²(1−x²)) = Σ_{i<M} x^{(2i)²} Q_{2i+1}(x) + 2M x^{(2M)²}. -/
theorem tel (x : R) : ∀ M, ssum K (oddT K x) M
    = K.add (ssum K (fun i => K.mul (pw K x ((2 * i) * (2 * i))) (qpoly K x i)) M)
        (K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M))))
  | 0 => by
    show K.zero = K.add K.zero (K.mul (K.add K.zero K.zero) (pw K x 0))
    show K.zero = K.add K.zero (K.mul (K.add K.zero K.zero) K.one)
    lib_ring
  | M + 1 => by
    show K.add (ssum K (oddT K x) M) (oddT K x M) = K.add (K.add (ssum K (fun i => K.mul (pw K x ((2 * i) * (2 * i))) (qpoly K x i)) M)
        (K.mul (pw K x ((2 * M) * (2 * M))) (qpoly K x M)))
        (K.mul (K.add (castN K (M + 1)) (castN K (M + 1))) (pw K x ((2 * (M + 1)) * (2 * (M + 1)))))
    rw [tel x M]
    have e1 : K.add (K.add (ssum K (fun i => K.mul (pw K x ((2 * i) * (2 * i))) (qpoly K x i)) M)
          (K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M))))) (oddT K x M)
        = K.add (ssum K (fun i => K.mul (pw K x ((2 * i) * (2 * i))) (qpoly K x i)) M)
          (K.add (oddT K x M) (K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M))))) := by lib_ring
    rw [e1, step K x M]
    lib_ring

section Ord
variable (O : ORing K)

theorem ssum_nn (f : Nat → R) (M : Nat) (hf : ∀ i, i < M → O.le K.zero (f i)) : ∀ n, n ≤ M → O.le K.zero (ssum K f n)
  | 0, _ => O.le_refl _
  | n + 1, hn => by
    show O.le K.zero (K.add (ssum K f n) (f n))
    have a := ssum_nn f M hf n (Nat.le_of_succ_le hn)
    have b := hf n hn
    have h := O.add_le_add _ _ _ _ (O.le_refl (ssum K f n)) b
    have e1 : K.add (ssum K f n) K.zero = ssum K f n := by lib_ring
    rw [e1] at h
    exact O.le_trans _ _ _ a h

/-- **Lower bound.** If x ≥ 0 and every Q_{2i+1}(x) ≥ 0 (i < M), then Σ_{i<M} oddT x i ≥ 2M x^{(2M)²} ≥ 0. -/
theorem tel_nonneg (x : R) (hx : O.le K.zero x) (M : Nat)
    (hq : ∀ i, i < M → O.le K.zero (qpoly K x i)) :
    O.le (K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M)))) (ssum K (oddT K x) M) := by
  rw [tel K x M]
  have s := ssum_nn K O (fun i => K.mul (pw K x ((2 * i) * (2 * i))) (qpoly K x i)) M
    (fun i hi => O.mul_nonneg _ _ (LibChebPow.pw_nonneg K O x hx _) (hq i hi)) M (Nat.le_refl M)
  have h := O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M))))) s
  have e1 : K.add (K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M)))) K.zero
      = K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M))) := by lib_ring
  have e2 : K.add (K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M))))
        (ssum K (fun i => K.mul (pw K x ((2 * i) * (2 * i))) (qpoly K x i)) M)
      = K.add (ssum K (fun i => K.mul (pw K x ((2 * i) * (2 * i))) (qpoly K x i)) M)
        (K.mul (K.add (castN K M) (castN K M)) (pw K x ((2 * M) * (2 * M)))) := by lib_ring
  rw [e1, e2] at h; exact h

end Ord

end LibThetaOddTel

#print axioms LibThetaOddTel.tel
#print axioms LibThetaOddTel.tel_nonneg

#print axioms LibThetaOddTel.e_odd
#print axioms LibThetaOddTel.e_next
#print axioms LibThetaOddTel.e_8
#print axioms LibThetaOddTel.step
#print axioms LibThetaOddTel.ssum_nn
