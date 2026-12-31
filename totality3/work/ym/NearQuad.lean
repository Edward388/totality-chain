/-
  ym/NearQuad — T45, CL1-b3 (Band0, region of BandP, step 47m-11b): an action close to a quadratic form gives the step inequality of ym/ReachSwap.
  b is the action of a step, q the sum over the modes of the quadratic actions of ym/QuadSwap with fixed masses, a = Ma - b.
    near     **if |b - q| ≤ ε at the step x → y, x' → y' and at the shifted step, then the exponents satisfy the inequality with k = 4 ε**:
             only the size of the remainder is needed, not its change
    stp      **so StpP holds with E_t = e(F + the terms of the modes) and c_t = (1 + 2 ε') e(4 ε) ϑ²**
  For the box q has the holonomy of the cell as its background, and |b - q| ≤ ε has to be shown on the sets P_t (OPEN).
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ReachSwap
import ym.QuadStart

namespace NearQuad

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussSum CellLoss
open QuadSwap (sb s ch El)
open QuadStart (Bt Cm cm_bt)
open RadMom (ab)
open ExpSwap (Bd three)
open ExpGain (ex ex_nn)

variable {A J : Type} (ms : List J) (κ μ : J → Q) (h : J → Nat → Q) (φ : J → A → Q) (b : A → A → Q) (Ma F : Q) (α β : Nat → A → A)

/-- the quadratic form -/
def qf (x y : A) : Q := sm ratR (fun i => s ratR (κ i) (μ i) (φ i x) (φ i y)) ms

/-- four times -/
def four (e : Q) : Q := ratR.add (ratR.add e e) (ratR.add e e)

/-- **the inequality of the exponents from the size of the remainder** -/
theorem near (hE : ∀ i, El ratR (κ i) (μ i) (h i)) (ha : ∀ i t x, φ i (α t x) = ratR.add (φ i x) (h i t)) (hb : ∀ i t x, φ i (β t x) = sb ratR (φ i x) (h i t)) (ε : Q) (t : Nat) (x x' y y' : A)
    (n1 : ab ratR ratO (sb ratR (b x y) (qf ms κ μ φ x y)) ε) (n2 : ab ratR ratO (sb ratR (b x' y') (qf ms κ μ φ x' y')) ε)
    (n3 : ab ratR ratO (sb ratR (b (α t x) (α (t + 1) y)) (qf ms κ μ φ (α t x) (α (t + 1) y))) ε)
    (n4 : ab ratR ratO (sb ratR (b (β t x') (β (t + 1) y')) (qf ms κ μ φ (β t x') (β (t + 1) y'))) ε) :
    ratO.le (ratR.add (ratR.add (ratR.add Ma (ratR.neg (b x y))) (ratR.add Ma (ratR.neg (b x' y')))) (ratR.add F (Bt ms κ μ h φ (t + 1) y y')))
      (ratR.add (four ε) (ratR.add (ratR.add F (Bt ms κ μ h φ t x x'))
        (ratR.add (ratR.add Ma (ratR.neg (b (α t x) (α (t + 1) y)))) (ratR.add Ma (ratR.neg (b (β t x') (β (t + 1) y'))))))) := by
  have e : ratR.add (qf ms κ μ φ (α t x) (α (t + 1) y)) (qf ms κ μ φ (β t x') (β (t + 1) y')) =
      ratR.add (ratR.add (qf ms κ μ φ x y) (qf ms κ μ φ x' y')) (Cm ms κ μ h φ t x x' y y') := by
    unfold qf Cm
    rw [← sm_ad, ← sm_ad, ← sm_ad]
    refine sm_cg ratR _ _ (fun i => ?_) ms
    rw [ha, ha, hb, hb]
    unfold ch
    generalize ratR.add (s ratR (κ i) (μ i) (ratR.add (φ i x) (h i t)) (ratR.add (φ i y) (h i (t + 1)))) (s ratR (κ i) (μ i) (sb ratR (φ i x') (h i t)) (sb ratR (φ i y') (h i (t + 1)))) = x1
    generalize ratR.add (s ratR (κ i) (μ i) (φ i x) (φ i y)) (s ratR (κ i) (μ i) (φ i x') (φ i y')) = x2
    unfold sb
    lib_ring
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ n1.2) (to_sub ratR ratO _ _ n2.2)) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ n3.1) (to_sub ratR ratO _ _ n4.1))) ?_
  rw [← cm_bt ms κ μ h φ hE t x x' y y']
  generalize Bt ms κ μ h φ (t + 1) y y' = x1
  generalize Cm ms κ μ h φ t x x' y y' = x2 at e ⊢
  generalize b (α t x) (α (t + 1) y) = x3
  generalize b (β t x') (β (t + 1) y') = x4
  generalize qf ms κ μ φ (α t x) (α (t + 1) y) = x5 at e ⊢
  generalize qf ms κ μ φ (β t x') (β (t + 1) y') = x6 at e ⊢
  generalize qf ms κ μ φ x y = x7 at e ⊢
  generalize qf ms κ μ φ x' y' = x8 at e ⊢
  have e5 : x5 = ratR.add (ratR.add (ratR.add x7 x8) x2) (ratR.neg x6) := by
    rw [← e]
    lib_ring
  rw [e5]
  unfold four sb
  lib_ring

/-- **the step inequality from the size of the remainder** -/
theorem stp (hE : ∀ i, El ratR (κ i) (μ i) (h i)) (ha : ∀ i t x, φ i (α t x) = ratR.add (φ i x) (h i t)) (hb : ∀ i t x, φ i (β t x) = sb ratR (φ i x) (h i t))
    (ε ε' M : Q) (P P' : Nat → A → Prop) (T : Nat) (S1 S2 : Nat → A → A → Prop)
    (n1 : ∀ t x y, S1 t x y → ab ratR ratO (sb ratR (b x y) (qf ms κ μ φ x y)) ε ∧ ab ratR ratO (sb ratR (b (α t x) (α (t + 1) y)) (qf ms κ μ φ (α t x) (α (t + 1) y))) ε)
    (n2 : ∀ t x y, S2 t x y → ab ratR ratO (sb ratR (b x y) (qf ms κ μ φ x y)) ε ∧ ab ratR ratO (sb ratR (b (β t x) (β (t + 1) y)) (qf ms κ μ φ (β t x) (β (t + 1) y))) ε)
    (hM : ratO.le ratR.zero M) (hε : ratO.le ratR.zero ε') (hε0 : ε' ≠ ratR.zero) (hk : Bd M (four ε))
    (hB : ∀ x y, Bd M (ratR.add Ma (ratR.neg (b x y)))) (hF : ∀ t x x', Bd M (ratR.add F (Bt ms κ μ h φ t x x'))) :
    ∃ N0, ∀ j (V1 V2 : A → A → Q) (θ ϑ : Q), ratO.le ratR.zero θ → ratO.le ratR.zero ϑ → ratR.mul ϑ θ = ratR.one → (∀ x y, ratO.le ratR.zero (V2 x y)) →
      (∀ t x y, P t x → V1 x y = ratR.zero ∨ (S1 t x y ∧ V1 x y = ex (N0 + j) (ratR.add Ma (ratR.neg (b x y))))) →
      (∀ t x y, P' t x → V1 x y = ratR.zero ∨ (S2 t x y ∧ V1 x y = ex (N0 + j) (ratR.add Ma (ratR.neg (b x y))))) →
      (∀ t x y, S1 t x y → ratO.le (ratR.mul θ (ex (N0 + j) (ratR.add Ma (ratR.neg (b (α t x) (α (t + 1) y)))))) (V2 (α t x) (α (t + 1) y))) →
      (∀ t x y, S2 t x y → ratO.le (ratR.mul θ (ex (N0 + j) (ratR.add Ma (ratR.neg (b (β t x) (β (t + 1) y)))))) (V2 (β t x) (β (t + 1) y))) →
      ReachSwap.StpP ratR ratO V1 V2 α β (fun t x y => ex (N0 + j) (ratR.add F (Bt ms κ μ h φ t x y)))
        (fun _ => ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex (N0 + j) (four ε))) (ratR.mul ϑ ϑ)) P P' T := by
  obtain ⟨N0, h3⟩ := three M ε' hM hε hε0
  refine ⟨N0, fun j V1 V2 θ ϑ θ0 ϑ0 hθ V20 hV1 hV1' hV2 hV2' t _ _ x x' y y' p p' => ?_⟩
  have h3 := h3 j
  generalize N0 + j = N at h3 hV1 hV1' hV2 hV2' ⊢
  have e2 : ratO.le ratR.zero (ratR.add ratR.one (ratR.add ε' ε')) := nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (nn_add ratR ratO _ _ hε hε)
  have c0 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ e2 (ex_nn N _ hk.1)) (ratO.mul_nonneg _ _ ϑ0 ϑ0)
  have r0 : ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex N (four ε))) (ratR.mul ϑ ϑ))
      (ratR.mul (ex N (ratR.add F (Bt ms κ μ h φ t x x'))) (ratR.mul (V2 (α t x) (α (t + 1) y)) (V2 (β t x') (β (t + 1) y'))))) :=
    ratO.mul_nonneg _ _ c0 (ratO.mul_nonneg _ _ (ex_nn N _ (hF t x x').1) (ratO.mul_nonneg _ _ (V20 _ _) (V20 _ _)))
  show ratO.le (ratR.mul (ratR.mul (V1 x y) (V1 x' y')) (ex N (ratR.add F (Bt ms κ μ h φ (t + 1) y y'))))
    (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex N (four ε))) (ratR.mul ϑ ϑ))
      (ratR.mul (ex N (ratR.add F (Bt ms κ μ h φ t x x'))) (ratR.mul (V2 (α t x) (α (t + 1) y)) (V2 (β t x') (β (t + 1) y')))))
  cases hV1 t x y p with
  | inl z =>
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) r0
    rw [z]
    lib_ring
  | inr z =>
    cases hV1' t x' y' p' with
    | inl z' =>
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) r0
      rw [z']
      lib_ring
    | inr z' =>
      rw [z.2, z'.2]
      have u1 := n1 t x y z.1
      have u2 := n2 t x' y' z'.1
      have q := h3 _ _ _ _ _ _ _ (hB x y) (hB x' y') (hF (t + 1) y y') hk (hF t x x') (hB (α t x) (α (t + 1) y)) (hB (β t x') (β (t + 1) y'))
        (near ms κ μ h φ b Ma F α β hE ha hb ε t x x' y y' u1.1 u2.1 u1.2 u2.2)
      have v3 := TwGroup.mul2 ratR ratO _ _ _ _ (ratO.mul_nonneg _ _ θ0 (ex_nn N _ (hB _ _).1)) (ratO.mul_nonneg _ _ θ0 (ex_nn N _ (hB _ _).1)) (hV2 t x y z.1) (hV2' t x' y' z'.1)
      refine ratO.le_trans _ _ _ q (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ c0 (ex_nn N _ (hF t x x').1)) (to_sub ratR ratO _ _ v3)) ?_)
      generalize V2 (α t x) (α (t + 1) y) = x1
      generalize V2 (β t x') (β (t + 1) y') = x2
      generalize ex N (ratR.add Ma (ratR.neg (b (α t x) (α (t + 1) y)))) = x3
      generalize ex N (ratR.add Ma (ratR.neg (b (β t x') (β (t + 1) y')))) = x4
      generalize ex N (ratR.add F (Bt ms κ μ h φ t x x')) = x5
      generalize ex N (four ε) = x6
      have hh : ratR.mul (ratR.mul ϑ θ) (ratR.mul ϑ θ) = ratR.one := by
        rw [hθ]
        exact ratR.one_mul _
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) x6) (ratR.mul ϑ ϑ)) x5) (ratR.mul x1 x2))
        (ratR.neg (ratR.mul (ratR.mul (ratR.mul ϑ θ) (ratR.mul ϑ θ)) (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ratR.mul x6 (ratR.mul x5 (ratR.mul x3 x4))))))) ?_ (by lib_ring)
      rw [hh]
      lib_ring

end NearQuad
#print axioms NearQuad.near
#print axioms NearQuad.stp
