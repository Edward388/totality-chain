/-
  lib/GeomTau.lean — T46 shared library (G1985–G1986, for agent3 T45 G56e-4b4c (4)): the geometric ratio ρ = w^j of a
  base with w(1 + τ) ≤ 1, and the quadratic-weight tail sum in the form A₀(1+τ)/τ + A₁(1+τ)²/τ² + 2A₂(1+τ)³/τ³,
  all division-free (ordered ring).

    shrink_tau    w ≥ 0, τ ≥ 0, w(1+τ) ≤ 1 ⇒ τ ≤ (1 − w^{i+1})(1 + τ)        ("1 − ρ ≥ τ/(1+τ)")
    rho_le_one    w ≥ 0, τ ≥ 0, w(1+τ) ≤ 1 ⇒ 0 ≤ 1 − w^{i+1}
    tau_M0        τ ≤ (1−ρ)u ⇒ τ·Σ_{k<m} ρ^k ≤ u
    tau_M1        τ ≤ (1−ρ)u ⇒ τ²·Σ_{k<m} kρ^k ≤ u²
    tau_M2        τ ≤ (1−ρ)u ⇒ τ³·Σ_{k<m} k²ρ^k ≤ 2u³
    quad_tau      A_i ≥ 0 ⇒ τ³·Σ_{k<m} (A₀ + A₁k + A₂k²)ρ^k ≤ A₀τ²u + A₁τu² + 2A₂u³      (0 ≤ ρ ≤ 1, 0 ≤ τ, u)
  With u = 1 + τ and ρ = w^{i+1} (shrink_tau) this is the tail bound of 4b4c (4).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GeomFall
import lib.BonfRem

namespace LibGeomTau
open DetChain LibRing YMChain LibGeomFall

variable {R : Type} (K : CRing R) (O : ORing K)

theorem mulL (c a b : R) (hc : O.le K.zero c) (h : O.le a b) : O.le (K.mul c a) (K.mul c b) := by
  have s := O.mul_le_mul_right _ _ _ h hc
  rw [K.mul_comm a c, K.mul_comm b c] at s; exact s

theorem sq_mono (a b : R) (ha : O.le K.zero a) (h : O.le a b) : O.le (K.mul a a) (K.mul b b) :=
  O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ h ha) (mulL K O b a b (O.le_trans _ _ _ ha h) h)

theorem cube_mono (a b : R) (ha : O.le K.zero a) (h : O.le a b) :
    O.le (K.mul a (K.mul a a)) (K.mul b (K.mul b b)) :=
  O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ h (O.mul_nonneg _ _ ha ha))
    (mulL K O b _ _ (O.le_trans _ _ _ ha h) (sq_mono K O a b ha h))

theorem sub_nn (a b : R) (h : O.le a b) : O.le K.zero (sub K b a) := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl (K.neg a))
  have e : K.add a (K.neg a) = K.zero := by lib_ring
  rw [e] at s; exact s

theorem le_of_sub (a b : R) (h : O.le K.zero (sub K b a)) : O.le a b := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl a)
  have e1 : K.add K.zero a = a := by lib_ring
  have e2 : K.add (sub K b a) a = b := by unfold sub; lib_ring
  rw [e1, e2] at s; exact s

/-- w ≤ 1 from w(1+τ) ≤ 1. -/
theorem w_le_one (w t : R) (hw : O.le K.zero w) (ht : O.le K.zero t) (h : O.le (K.mul w (K.add K.one t)) K.one) :
    O.le w K.one := by
  have a := LibBinomRem.le_add_nn K O w (K.mul w t) (O.mul_nonneg _ _ hw ht)
  have e : K.add w (K.mul w t) = K.mul w (K.add K.one t) := by lib_ring
  rw [e] at a; exact O.le_trans _ _ _ a h

theorem pw_le_base (h1 : O.le K.zero K.one) (w : R) (hw : O.le K.zero w) (hw1 : O.le w K.one) (i : Nat) :
    O.le (pw K w (i + 1)) w := by
  have s := O.mul_le_mul_right _ _ _ (LibBonfRem.pw_le_one K O h1 w hw hw1 i) hw
  have e : K.mul K.one w = w := by lib_ring
  rw [e] at s; exact s

/-- **G1985.** τ ≤ (1 − w^{i+1})(1 + τ). -/
theorem shrink_tau (h1 : O.le K.zero K.one) (w t : R) (hw : O.le K.zero w) (ht : O.le K.zero t)
    (h : O.le (K.mul w (K.add K.one t)) K.one) (i : Nat) :
    O.le t (K.mul (sub K K.one (pw K w (i + 1))) (K.add K.one t)) := by
  have hu : O.le K.zero (K.add K.one t) := LibBinomTruncK.add_nn K O _ _ h1 ht
  have a := O.mul_le_mul_right _ _ _ (pw_le_base K O h1 w hw (w_le_one K O w t hw ht h) i) hu
  have b := O.le_trans _ _ _ a h
  apply le_of_sub K O
  have c := sub_nn K O _ _ b
  have e : sub K K.one (K.mul (pw K w (i + 1)) (K.add K.one t))
      = sub K (K.mul (sub K K.one (pw K w (i + 1))) (K.add K.one t)) t := by unfold sub; lib_ring
  rw [e] at c; exact c

theorem rho_le_one (h1 : O.le K.zero K.one) (w t : R) (hw : O.le K.zero w) (ht : O.le K.zero t)
    (h : O.le (K.mul w (K.add K.one t)) K.one) (i : Nat) : O.le K.zero (sub K K.one (pw K w (i + 1))) :=
  sub_nn K O _ _ (O.le_trans _ _ _ (pw_le_base K O h1 w hw (w_le_one K O w t hw ht h) i) (w_le_one K O w t hw ht h))

section Tail
variable (h1 : O.le K.zero K.one) (r t u : R) (hr : O.le K.zero r) (h1r : O.le K.zero (sub K K.one r))
  (ht : O.le K.zero t) (hu : O.le K.zero u) (htu : O.le t (K.mul (sub K K.one r) u))

include hr h1r hu htu in
theorem tau_M0 (m : Nat) : O.le (K.mul t (M0 K r m)) u := by
  have hM := Tf_nn K O r hr 0 m
  rw [← M0_eq K r m] at hM
  have a := O.mul_le_mul_right _ _ _ htu hM
  have b := mulL K O u _ _ hu (geo0_le K O r hr h1r m)
  have e : K.mul (K.mul (sub K K.one r) u) (M0 K r m) = K.mul u (K.mul (sub K K.one r) (M0 K r m)) := by lib_ring
  have e2 : K.mul u K.one = u := by lib_ring
  rw [e] at a; rw [e2] at b
  exact O.le_trans _ _ _ a b

include hr h1r ht hu htu in
theorem tau_M1 (m : Nat) : O.le (K.mul (K.mul t t) (M1 K r m)) (K.mul u u) := by
  have hM := Tf_nn K O r hr 1 m
  rw [← M1_eq K r m] at hM
  have a := O.mul_le_mul_right _ _ _ (sq_mono K O _ _ ht htu) hM
  have hr1 : O.le r K.one := le_of_sub K O _ _ h1r
  have b := mulL K O (K.mul u u) _ _ (O.mul_nonneg _ _ hu hu) (O.le_trans _ _ _ (mom1_le K O r hr h1r m) hr1)
  have e : K.mul (K.mul (K.mul (sub K K.one r) u) (K.mul (sub K K.one r) u)) (M1 K r m)
      = K.mul (K.mul u u) (K.mul (K.mul (sub K K.one r) (sub K K.one r)) (M1 K r m)) := by lib_ring
  have e2 : K.mul (K.mul u u) K.one = K.mul u u := by lib_ring
  rw [e] at a; rw [e2] at b
  exact O.le_trans _ _ _ a b

include h1 hr h1r ht hu htu in
theorem tau_M2 (m : Nat) :
    O.le (K.mul (K.mul t (K.mul t t)) (M2 K r m)) (K.add (K.mul u (K.mul u u)) (K.mul u (K.mul u u))) := by
  have hM : O.le K.zero (M2 K r m) := by
    rw [M2_eq K r m]
    exact LibBinomTruncK.add_nn K O _ _ (LibBinomTruncK.add_nn K O _ _ (Tf_nn K O r hr 2 m) (Tf_nn K O r hr 2 m))
      (Tf_nn K O r hr 1 m)
  have a := O.mul_le_mul_right _ _ _ (cube_mono K O _ _ ht htu) hM
  have hr1 : O.le r K.one := le_of_sub K O _ _ h1r
  have h2 : O.le (K.mul r (K.add K.one r)) (K.add K.one K.one) := by
    have x := O.mul_le_mul_right _ _ _ hr1 (LibBinomTruncK.add_nn K O _ _ h1 hr)
    have y := O.add_le_add _ _ _ _ (O.le_refl K.one) hr1
    have e : K.mul K.one (K.add K.one r) = K.add K.one r := by lib_ring
    rw [e] at x; exact O.le_trans _ _ _ x y
  have hu3 : O.le K.zero (K.mul u (K.mul u u)) := O.mul_nonneg _ _ hu (O.mul_nonneg _ _ hu hu)
  have b := mulL K O (K.mul u (K.mul u u)) _ _ hu3 (O.le_trans _ _ _ (mom2_le K O r hr h1r m) h2)
  have e : K.mul (K.mul (K.mul (sub K K.one r) u) (K.mul (K.mul (sub K K.one r) u) (K.mul (sub K K.one r) u))) (M2 K r m)
      = K.mul (K.mul u (K.mul u u)) (K.mul (K.mul (sub K K.one r) (K.mul (sub K K.one r) (sub K K.one r))) (M2 K r m)) := by
    lib_ring
  have e2 : K.mul (K.mul u (K.mul u u)) (K.add K.one K.one) = K.add (K.mul u (K.mul u u)) (K.mul u (K.mul u u)) := by
    lib_ring
  rw [e] at a; rw [e2] at b
  exact O.le_trans _ _ _ a b

include h1 hr h1r ht hu htu in
/-- **G1986.** τ³·Σ_{k<m}(A₀ + A₁k + A₂k²)ρ^k ≤ A₀τ²u + A₁τu² + 2A₂u³. -/
theorem quad_tau (a0 a1 a2 : R) (h0 : O.le K.zero a0) (ha1 : O.le K.zero a1) (ha2 : O.le K.zero a2) (m : Nat) :
    O.le (K.mul (K.mul t (K.mul t t)) (MQ K a0 a1 a2 r m))
      (K.add (K.add (K.mul a0 (K.mul (K.mul t t) u)) (K.mul a1 (K.mul t (K.mul u u))))
        (K.mul a2 (K.add (K.mul u (K.mul u u)) (K.mul u (K.mul u u))))) := by
  have b0 := mulL K O (K.mul a0 (K.mul t t)) _ _ (O.mul_nonneg _ _ h0 (O.mul_nonneg _ _ ht ht))
    (tau_M0 K O r t u hr h1r hu htu m)
  have b1 := mulL K O (K.mul a1 t) _ _ (O.mul_nonneg _ _ ha1 ht) (tau_M1 K O r t u hr h1r ht hu htu m)
  have b2 := mulL K O a2 _ _ ha2 (tau_M2 K O h1 r t u hr h1r ht hu htu m)
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ b0 b1) b2
  have e1 : K.add (K.add (K.mul (K.mul a0 (K.mul t t)) (K.mul t (M0 K r m)))
      (K.mul (K.mul a1 t) (K.mul (K.mul t t) (M1 K r m)))) (K.mul a2 (K.mul (K.mul t (K.mul t t)) (M2 K r m)))
      = K.mul (K.mul t (K.mul t t)) (MQ K a0 a1 a2 r m) := by
    rw [MQ_eq K a0 a1 a2 r m]; lib_ring
  have e2 : K.add (K.add (K.mul (K.mul a0 (K.mul t t)) u) (K.mul (K.mul a1 t) (K.mul u u)))
      (K.mul a2 (K.add (K.mul u (K.mul u u)) (K.mul u (K.mul u u))))
      = K.add (K.add (K.mul a0 (K.mul (K.mul t t) u)) (K.mul a1 (K.mul t (K.mul u u))))
        (K.mul a2 (K.add (K.mul u (K.mul u u)) (K.mul u (K.mul u u)))) := by lib_ring
  rw [e1, e2] at s; exact s

end Tail

end LibGeomTau

#print axioms LibGeomTau.shrink_tau
#print axioms LibGeomTau.rho_le_one
#print axioms LibGeomTau.tau_M0
#print axioms LibGeomTau.tau_M1
#print axioms LibGeomTau.tau_M2
#print axioms LibGeomTau.quad_tau

#print axioms LibGeomTau.mulL
#print axioms LibGeomTau.sq_mono
#print axioms LibGeomTau.cube_mono
#print axioms LibGeomTau.sub_nn
#print axioms LibGeomTau.le_of_sub
#print axioms LibGeomTau.w_le_one
#print axioms LibGeomTau.pw_le_base
