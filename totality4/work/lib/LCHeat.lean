/-
  lib/LCHeat.lean — T46 shared library (G983–G986): the heat-kernel coefficients (n+1) q^{n(n+2)} are log-concave.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0:
    zero_le_one            0 ≤ 1
    lc_mul_pointwise       positive log-concave w, x ⇒ (w_n x_n) positive log-concave
    lc_succ                (n+1) is positive log-concave: (n+1)(n+3) ≤ (n+2)²
    lc_gauss               0 < q ≤ 1 ⇒ q^{n(n+2)} positive log-concave
    lc_heat                H_n = (n+1) q^{n(n+2)} positive log-concave
    heat_conv_lc           the Cauchy product of two heat-kernel sequences is log-concave (LibLCConv)
  (agent3 T45 G44: log-concavity of heat-kernel coefficient sequences.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCConv

namespace LibLCHeat
open DetChain LibRing LibSum LibSemi LibNewton YMChain LibLCSpread LibLCConv

variable {R : Type} (K : CRing R) (O : ORing K)

theorem zero_le_one : O.le K.zero K.one := by
  cases O.le_total K.zero K.one with
  | inl h => exact h
  | inr h =>
    have h2 := O.add_le_add _ _ _ _ h (O.le_refl (K.neg K.one))
    rw [show K.add K.one (K.neg K.one) = K.zero by lib_ring, show K.add K.zero (K.neg K.one) = K.neg K.one by lib_ring] at h2
    have h3 := O.mul_nonneg _ _ h2 h2
    rw [show K.mul (K.neg K.one) (K.neg K.one) = K.one by lib_ring] at h3
    exact h3

theorem lc_mul_pointwise (w x : Nat → R)
    (hw : ∀ n, Pos K O (w n)) (hlw : ∀ n, O.le (K.mul (w n) (w (n + 2))) (K.mul (w (n + 1)) (w (n + 1))))
    (hx : ∀ n, Pos K O (x n)) (hlx : ∀ n, O.le (K.mul (x n) (x (n + 2))) (K.mul (x (n + 1)) (x (n + 1)))) :
    (∀ n, Pos K O (K.mul (w n) (x n))) ∧
      ∀ n, O.le (K.mul (K.mul (w n) (x n)) (K.mul (w (n + 2)) (x (n + 2)))) (K.mul (K.mul (w (n + 1)) (x (n + 1))) (K.mul (w (n + 1)) (x (n + 1)))) := by
  refine ⟨fun n => ⟨O.mul_nonneg _ _ (hw n).1 (hx n).1, fun h => (hx n).2 (O.pos_mul_eq_zero _ _ (hw n).1 (hw n).2 h)⟩, fun n => ?_⟩
  have h := mul_le_mul2 K O _ _ _ _ (O.mul_nonneg _ _ (hw _).1 (hw _).1) (hlw n) (O.mul_nonneg _ _ (hx _).1 (hx _).1) (hlx n)
  rw [show K.mul (K.mul (w n) (x n)) (K.mul (w (n + 2)) (x (n + 2))) = K.mul (K.mul (w n) (w (n + 2))) (K.mul (x n) (x (n + 2))) by lib_ring,
    show K.mul (K.mul (w (n + 1)) (x (n + 1))) (K.mul (w (n + 1)) (x (n + 1))) = K.mul (K.mul (w (n + 1)) (w (n + 1))) (K.mul (x (n + 1)) (x (n + 1))) by lib_ring]
  exact h

theorem castN_nonneg : ∀ n, O.le K.zero (castN K n)
  | 0 => O.le_refl _
  | n + 1 => by
    have h := O.add_le_add _ _ _ _ (zero_le_one K O) (castN_nonneg n)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at h
    exact h

theorem castN_succ_pos (h10 : K.one ≠ K.zero) (n : Nat) : Pos K O (castN K (n + 1)) := by
  refine ⟨castN_nonneg K O (n + 1), fun h => h10 ?_⟩
  have h1 : O.le K.one K.zero := by
    have e := O.add_le_add _ _ _ _ (O.le_refl K.one) (castN_nonneg K O n)
    rw [show K.add K.one K.zero = K.one by lib_ring] at e
    have : castN K (n + 1) = K.add K.one (castN K n) := rfl
    rw [← this, h] at e; exact e
  exact O.le_antisymm _ _ h1 (zero_le_one K O)

theorem lc_succ (n : Nat) : O.le (K.mul (castN K (n + 1)) (castN K (n + 1 + 2))) (K.mul (castN K (n + 1 + 1)) (castN K (n + 1 + 1))) := by
  have e : K.mul (castN K (n + 1 + 1)) (castN K (n + 1 + 1)) = K.add (K.mul (castN K (n + 1)) (castN K (n + 1 + 2))) K.one := by
    show K.mul (K.add K.one (K.add K.one (castN K n))) (K.add K.one (K.add K.one (castN K n)))
      = K.add (K.mul (K.add K.one (castN K n)) (K.add K.one (K.add K.one (K.add K.one (castN K n))))) K.one
    lib_ring
  rw [e]
  have h := O.add_le_add _ _ _ _ (O.le_refl (K.mul (castN K (n + 1)) (castN K (n + 1 + 2)))) (zero_le_one K O)
  rw [show ∀ z : R, K.add z K.zero = z from fun z => by lib_ring] at h
  exact h

variable (q : R) (hq0 : O.le K.zero q) (hqne : q ≠ K.zero) (hq1 : O.le q K.one)

include hq0 hqne in
theorem pw_pos : ∀ m, Pos K O (pw K q m)
  | 0 => by
    refine ⟨zero_le_one K O, fun h => hqne ?_⟩
    have : q = K.mul K.one q := by lib_ring
    rw [this, show K.one = pw K q 0 from rfl, h]; lib_ring
  | m + 1 => ⟨O.mul_nonneg _ _ (pw_pos m).1 hq0, fun h => hqne (O.pos_mul_eq_zero _ _ (pw_pos m).1 (pw_pos m).2 h)⟩

include hq0 hqne hq1 in
theorem lc_gauss (n : Nat) :
    O.le (K.mul (pw K q (n * (n + 2))) (pw K q ((n + 2) * (n + 2 + 2)))) (K.mul (pw K q ((n + 1) * (n + 1 + 2))) (pw K q ((n + 1) * (n + 1 + 2)))) := by
  rw [← LibQBinom.pw_add', ← LibQBinom.pw_add']
  have ex : n * (n + 2) + (n + 2) * (n + 2 + 2) = ((n + 1) * (n + 1 + 2) + (n + 1) * (n + 1 + 2)) + 2 := by lib_nat
  rw [ex, LibQBinom.pw_add']
  have hA := (pw_pos K O q hq0 hqne ((n + 1) * (n + 1 + 2) + (n + 1) * (n + 1 + 2))).1
  have hqq : O.le (pw K q 2) K.one := by
    have h := mul_le_mul2 K O q K.one q K.one hq0 hq1 hq0 hq1
    have e1 : pw K q 2 = K.mul q q := by show K.mul (K.mul K.one q) q = _; lib_ring
    have e2 : K.mul K.one K.one = K.one := by lib_ring
    rw [e1]; rw [e2] at h; exact h
  generalize pw K q ((n + 1) * (n + 1 + 2) + (n + 1) * (n + 1 + 2)) = A at hA ⊢
  have h := O.mul_le_mul_right _ _ _ hqq hA
  have e3 : K.mul K.one A = A := by lib_ring
  rw [e3] at h
  rw [K.mul_comm A (pw K q 2)]
  exact h

include hq0 hqne hq1 in
/-- **Heat-kernel coefficients are log-concave.** -/
theorem lc_heat (h10 : K.one ≠ K.zero) :
    (∀ n, Pos K O (K.mul (castN K (n + 1)) (pw K q (n * (n + 2))))) ∧
      ∀ n, O.le (K.mul (K.mul (castN K (n + 1)) (pw K q (n * (n + 2)))) (K.mul (castN K (n + 2 + 1)) (pw K q ((n + 2) * (n + 2 + 2)))))
        (K.mul (K.mul (castN K (n + 1 + 1)) (pw K q ((n + 1) * (n + 1 + 2)))) (K.mul (castN K (n + 1 + 1)) (pw K q ((n + 1) * (n + 1 + 2))))) :=
  lc_mul_pointwise K O (fun n => castN K (n + 1)) (fun n => pw K q (n * (n + 2)))
    (fun n => castN_succ_pos K O h10 n) (fun n => lc_succ K O n)
    (fun _ => pw_pos K O q hq0 hqne _) (fun n => lc_gauss K O q hq0 hqne hq1 n)

include hq0 hqne hq1 in
/-- **The Cauchy product of two heat-kernel sequences is log-concave.** -/
theorem heat_conv_lc (h10 : K.one ≠ K.zero) (q' : R) (hq0' : O.le K.zero q') (hqne' : q' ≠ K.zero) (hq1' : O.le q' K.one) (k : Nat) :
    let H := fun (r : R) (n : Nat) => K.mul (castN K (n + 1)) (pw K r (n * (n + 2)))
    O.le (K.mul (cv K (H q') (H q) k) (cv K (H q') (H q) (k + 2))) (K.mul (cv K (H q') (H q) (k + 1)) (cv K (H q') (H q) (k + 1))) := by
  intro H
  have A := lc_heat K O q hq0 hqne hq1 h10
  have B := lc_heat K O q' hq0' hqne' hq1' h10
  exact conv_logconcave K O (H q) (H q') A.1 A.2 B.1 B.2 k

end LibLCHeat

#print axioms LibLCHeat.zero_le_one
#print axioms LibLCHeat.lc_mul_pointwise
#print axioms LibLCHeat.lc_succ
#print axioms LibLCHeat.lc_gauss
#print axioms LibLCHeat.lc_heat
#print axioms LibLCHeat.heat_conv_lc

#print axioms LibLCHeat.castN_nonneg
#print axioms LibLCHeat.castN_succ_pos
#print axioms LibLCHeat.pw_pos
