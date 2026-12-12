/-
  ym/WeightPosJ — T45, G37: the flowed plaquette weight stays strictly near 1, hence positive: if 1 :: a ∈ Cone(2⁻⁸),
  then after j Migdal steps 1 − 2^{-(16j+29)} ≤ 1 + Σ_{n≥1} a_n^{(j)} χ_n ≤ 1 + 2^{-(16j+29)} for every χ with |χ_n| ≤ n+1,
  in particular the weight is ≥ 0 (positivity input for reflection positivity / the transfer matrix). Lean 4 core only,
  no axioms.
-/
import ym.ActivityDecay

namespace WeightPosJ

open YMChain LinkIntegral SU2Char ConeBound MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **Two-sided bound and positivity of the flowed weight.** -/
theorem weight_pos_j (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (a : List R) (ha : Bd K O (pwR K h 8) 0 (K.one :: a)) (L j : Nat) (χ : Nat → R)
    (hχ : ∀ n, O.le (K.neg (cN K (n + 1))) (χ n) ∧ O.le (χ n) (cN K (n + 1))) :
    O.le (K.add K.one (K.neg (pwR K h (16 * j + 29)))) (K.add K.one (SU2Char.dot K 1 (mkIt K O F L a j) χ)) ∧
    O.le (K.add K.one (SU2Char.dot K 1 (mkIt K O F L a j) χ)) (K.add K.one (pwR K h (16 * j + 29))) ∧
    O.le K.zero (K.add K.one (SU2Char.dot K 1 (mkIt K O F L a j) χ)) := by
  have hl : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  obtain ⟨lo, hi⟩ := ActivityDecay.activity_decay K O F h1 h10 h hh h0 a ha L j χ hχ
  have e30 : 16 * j + 30 = (16 * j + 29) + 1 := by lib_nat
  have x2 : K.add (pwR K h (16 * j + 30)) (pwR K h (16 * j + 30)) = pwR K h (16 * j + 29) := by
    rw [e30]; exact ActivityDecay.half_add K h hh _
  rw [x2] at lo hi
  have l := O.add_le_add _ _ _ _ (O.le_refl K.one) lo
  have u := O.add_le_add _ _ _ _ (O.le_refl K.one) hi
  refine ⟨l, u, O.le_trans _ _ _ ?_ l⟩
  have p1 : O.le (pwR K h (16 * j + 29)) K.one := ConeBound.pw_anti K O h1 h h0 hl _ 0 (Nat.zero_le _)
  have n1 := O.add_le_add _ _ _ _ (O.le_refl K.one) (ConeGap.neg_le K O _ _ p1)
  rw [K.add_neg] at n1; exact n1

end WeightPosJ

#print axioms WeightPosJ.weight_pos_j
