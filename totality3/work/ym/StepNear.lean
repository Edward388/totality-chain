/-
  ym/StepNear — T45, CL1-b3 (Band0, region of BandP, step 47m-11l): the step inequality when the shift of the points is only near the shift of the coordinates.
  The points are moved by a group, x ↦ α_t x, so that the sums do not change.  In coordinates this is an addition only up to an error of second order.
  In ym/FormSwap.stp the coordinates of α_t x had to be the sum exactly.  Here qa t x y stands for the form at the shifted coordinates, qb for the other path.
    Exn      the exact exchange, asked only at the times ≤ T
    near     the inequality of the exponents from four remainders ≤ ε
    stp      **the step inequality of ym/ReachSwap from |b(x, y) − q(x, y)| ≤ ε and |b(α x, α y) − qa t x y| ≤ ε**, and the same for β
    ex_gen   **the forms of ym/GenSwap satisfy Exn along a classical path**, with an additive linear part and a constant
  So the error of the group law goes into ε, together with the remainder of the action.  Lean 4 core only, no axioms.
-/
import ym.FormBase
import ym.GenSwap

namespace StepNear

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open QuadSwap (sb)
open NearQuad (four)
open RadMom (ab)
open ExpSwap (Bd three)
open ExpGain (ex ex_nn)

variable {A : Type} (q : A → A → Q) (qa qb : Nat → A → A → Q) (f : Nat → A → A → Q) (b : A → A → Q) (Ma F : Q) (α β : Nat → A → A)

/-- **the exact exchange at the times ≤ T** -/
def Exn (T : Nat) : Prop := ∀ t j, T = t + j → ∀ x x' y y', ratR.add (ratR.add (qa t x y) (qb t x' y')) (f (t + 1) y y') = ratR.add (ratR.add (q x y) (q x' y')) (f t x x')

/-- **the inequality of the exponents from the size of the remainder** -/
theorem near (ε : Q) (t : Nat) (x x' y y' : A)
    (e : ratR.add (ratR.add (qa t x y) (qb t x' y')) (f (t + 1) y y') = ratR.add (ratR.add (q x y) (q x' y')) (f t x x'))
    (n1 : ab ratR ratO (sb ratR (b x y) (q x y)) ε) (n2 : ab ratR ratO (sb ratR (b x' y') (q x' y')) ε)
    (n3 : ab ratR ratO (sb ratR (b (α t x) (α (t + 1) y)) (qa t x y)) ε)
    (n4 : ab ratR ratO (sb ratR (b (β t x') (β (t + 1) y')) (qb t x' y')) ε) :
    ratO.le (ratR.add (ratR.add (ratR.add Ma (ratR.neg (b x y))) (ratR.add Ma (ratR.neg (b x' y')))) (ratR.add F (f (t + 1) y y')))
      (ratR.add (four ε) (ratR.add (ratR.add F (f t x x'))
        (ratR.add (ratR.add Ma (ratR.neg (b (α t x) (α (t + 1) y)))) (ratR.add Ma (ratR.neg (b (β t x') (β (t + 1) y'))))))) := by
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ n1.2) (to_sub ratR ratO _ _ n2.2)) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ n3.1) (to_sub ratR ratO _ _ n4.1))) ?_
  generalize f (t + 1) y y' = x1 at e ⊢
  generalize f t x x' = x2 at e ⊢
  generalize b (α t x) (α (t + 1) y) = x3
  generalize b (β t x') (β (t + 1) y') = x4
  generalize qa t x y = x5 at e ⊢
  generalize qb t x' y' = x6 at e ⊢
  generalize q x y = x7 at e ⊢
  generalize q x' y' = x8 at e ⊢
  have e2 : x2 = ratR.add (ratR.add (ratR.add x5 x6) x1) (ratR.neg (ratR.add x7 x8)) := by
    rw [e]
    lib_ring
  rw [e2]
  unfold four sb
  lib_ring

/-- **the step inequality from the size of the remainder** -/
theorem stp (T : Nat) (hq : Exn q qa qb f T)
    (ε ε' M : Q) (P P' : Nat → A → Prop) (S1 S2 : Nat → A → A → Prop)
    (n1 : ∀ t x y, S1 t x y → ab ratR ratO (sb ratR (b x y) (q x y)) ε ∧ ab ratR ratO (sb ratR (b (α t x) (α (t + 1) y)) (qa t x y)) ε)
    (n2 : ∀ t x y, S2 t x y → ab ratR ratO (sb ratR (b x y) (q x y)) ε ∧ ab ratR ratO (sb ratR (b (β t x) (β (t + 1) y)) (qb t x y)) ε)
    (hM : ratO.le ratR.zero M) (hε : ratO.le ratR.zero ε') (hε0 : ε' ≠ ratR.zero) (hk : Bd M (four ε))
    (hB : ∀ x y, Bd M (ratR.add Ma (ratR.neg (b x y)))) (hF : ∀ t x x', Bd M (ratR.add F (f t x x'))) :
    ∃ N0, ∀ j (V1 V2 : A → A → Q) (θ ϑ : Q), ratO.le ratR.zero θ → ratO.le ratR.zero ϑ → ratR.mul ϑ θ = ratR.one → (∀ x y, ratO.le ratR.zero (V2 x y)) →
      (∀ t x y, P t x → V1 x y = ratR.zero ∨ (S1 t x y ∧ V1 x y = ex (N0 + j) (ratR.add Ma (ratR.neg (b x y))))) →
      (∀ t x y, P' t x → V1 x y = ratR.zero ∨ (S2 t x y ∧ V1 x y = ex (N0 + j) (ratR.add Ma (ratR.neg (b x y))))) →
      (∀ t x y, S1 t x y → ratO.le (ratR.mul θ (ex (N0 + j) (ratR.add Ma (ratR.neg (b (α t x) (α (t + 1) y)))))) (V2 (α t x) (α (t + 1) y))) →
      (∀ t x y, S2 t x y → ratO.le (ratR.mul θ (ex (N0 + j) (ratR.add Ma (ratR.neg (b (β t x) (β (t + 1) y)))))) (V2 (β t x) (β (t + 1) y))) →
      ReachSwap.StpP ratR ratO V1 V2 α β (fun t x y => ex (N0 + j) (ratR.add F (f t x y)))
        (fun _ => ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex (N0 + j) (four ε))) (ratR.mul ϑ ϑ)) P P' T := by
  obtain ⟨N0, h3⟩ := three M ε' hM hε hε0
  refine ⟨N0, fun j V1 V2 θ ϑ θ0 ϑ0 hθ V20 hV1 hV1' hV2 hV2' t jj eN x x' y y' p p' => ?_⟩
  have h3 := h3 j
  generalize N0 + j = N at h3 hV1 hV1' hV2 hV2' ⊢
  have e2 : ratO.le ratR.zero (ratR.add ratR.one (ratR.add ε' ε')) := nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (nn_add ratR ratO _ _ hε hε)
  have c0 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ e2 (ex_nn N _ hk.1)) (ratO.mul_nonneg _ _ ϑ0 ϑ0)
  have r0 : ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex N (four ε))) (ratR.mul ϑ ϑ))
      (ratR.mul (ex N (ratR.add F (f t x x'))) (ratR.mul (V2 (α t x) (α (t + 1) y)) (V2 (β t x') (β (t + 1) y'))))) :=
    ratO.mul_nonneg _ _ c0 (ratO.mul_nonneg _ _ (ex_nn N _ (hF t x x').1) (ratO.mul_nonneg _ _ (V20 _ _) (V20 _ _)))
  show ratO.le (ratR.mul (ratR.mul (V1 x y) (V1 x' y')) (ex N (ratR.add F (f (t + 1) y y'))))
    (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex N (four ε))) (ratR.mul ϑ ϑ))
      (ratR.mul (ex N (ratR.add F (f t x x'))) (ratR.mul (V2 (α t x) (α (t + 1) y)) (V2 (β t x') (β (t + 1) y')))))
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
      have qq := h3 _ _ _ _ _ _ _ (hB x y) (hB x' y') (hF (t + 1) y y') hk (hF t x x') (hB (α t x) (α (t + 1) y)) (hB (β t x') (β (t + 1) y'))
        (near q qa qb f b Ma F α β ε t x x' y y' (hq t jj eN x x' y y') u1.1 u2.1 u1.2 u2.2)
      have v3 := TwGroup.mul2 ratR ratO _ _ _ _ (ratO.mul_nonneg _ _ θ0 (ex_nn N _ (hB _ _).1)) (ratO.mul_nonneg _ _ θ0 (ex_nn N _ (hB _ _).1)) (hV2 t x y z.1) (hV2' t x' y' z'.1)
      refine ratO.le_trans _ _ _ qq (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ c0 (ex_nn N _ (hF t x x').1)) (to_sub ratR ratO _ _ v3)) ?_)
      generalize V2 (α t x) (α (t + 1) y) = x1
      generalize V2 (β t x') (β (t + 1) y') = x2
      generalize ex N (ratR.add Ma (ratR.neg (b (α t x) (α (t + 1) y)))) = x3
      generalize ex N (ratR.add Ma (ratR.neg (b (β t x') (β (t + 1) y')))) = x4
      generalize ex N (ratR.add F (f t x x')) = x5
      generalize ex N (four ε) = x6
      have hh : ratR.mul (ratR.mul ϑ θ) (ratR.mul ϑ θ) = ratR.one := by
        rw [hθ]
        exact ratR.one_mul _
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) x6) (ratR.mul ϑ ϑ)) x5) (ratR.mul x1 x2))
        (ratR.neg (ratR.mul (ratR.mul (ratR.mul ϑ θ) (ratR.mul ϑ θ)) (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ratR.mul x6 (ratR.mul x5 (ratR.mul x3 x4))))))) ?_ (by lib_ring)
      rw [hh]
      lib_ring

section
open ClassPath (Lb)
open GenSwap (Bl E3)
variable {X : Type} {ad : X → X → X} {ng : X → X} {sc : Q → X → X} {ze : X} {B C D : X → X → Q}
  (bB : Lb ratR ad ng sc ze B) (bD : Lb ratR ad ng sc ze D) (bC : Bl ratR ad ng sc ze C)

/-- the form with a linear part and a constant -/
def qf (B C D : X → X → Q) (μ ν : X → Q) (c : Q) (x y : X) : Q := ratR.add (ratR.add (GenSwap.q ratR B C D x y) (ratR.add (μ x) (ν y))) c

include bB bD bC in
/-- **the exchange along a classical path** -/
theorem ex_gen (h : Nat → X) (T : Nat) (E : ∀ t j, T = t + j → E3 ratR B C D (h t) (h (t + 1)) (h (t + 2))) (μ ν : X → Q) (ma : ∀ u v, μ (ad u v) = ratR.add (μ u) (μ v)) (mn : ∀ u, μ (ng u) = ratR.neg (μ u))
    (na : ∀ u v, ν (ad u v) = ratR.add (ν u) (ν v)) (nn : ∀ u, ν (ng u) = ratR.neg (ν u)) (c : Q) (φ : A → X) :
    Exn (fun x y => qf B C D μ ν c (φ x) (φ y)) (fun t x y => qf B C D μ ν c (ad (φ x) (h t)) (ad (φ y) (h (t + 1)))) (fun t x y => qf B C D μ ν c (ad (φ x) (ng (h t))) (ad (φ y) (ng (h (t + 1)))))
      (fun t x x' => GenSwap.P ratR B C h t (ad (ad (φ x) (ng (φ x'))) (h t))) T := fun t j e x x' y y' => by
  have s := GenSwap.step bB bD bC h t (E t j e) (φ x) (φ x') (φ y) (φ y')
  show ratR.add (ratR.add (qf B C D μ ν c (ad (φ x) (h t)) (ad (φ y) (h (t + 1)))) (qf B C D μ ν c (ad (φ x') (ng (h t))) (ad (φ y') (ng (h (t + 1)))))) (GenSwap.P ratR B C h (t + 1) (ad (ad (φ y) (ng (φ y'))) (h (t + 1)))) =
    ratR.add (ratR.add (qf B C D μ ν c (φ x) (φ y)) (qf B C D μ ν c (φ x') (φ y'))) (GenSwap.P ratR B C h t (ad (ad (φ x) (ng (φ x'))) (h t)))
  unfold qf
  rw [ma, ma, mn, na, na, nn]
  generalize GenSwap.P ratR B C h (t + 1) (ad (ad (φ y) (ng (φ y'))) (h (t + 1))) = x1 at s ⊢
  generalize GenSwap.P ratR B C h t (ad (ad (φ x) (ng (φ x'))) (h t)) = x2 at s ⊢
  generalize GenSwap.q ratR B C D (ad (φ x) (h t)) (ad (φ y) (h (t + 1))) = x3 at s ⊢
  generalize GenSwap.q ratR B C D (ad (φ x') (ng (h t))) (ad (φ y') (ng (h (t + 1)))) = x4 at s ⊢
  generalize GenSwap.q ratR B C D (φ x) (φ y) = x5 at s ⊢
  generalize GenSwap.q ratR B C D (φ x') (φ y') = x6 at s ⊢
  have s' : x1 = ratR.add (ratR.add (ratR.add x5 x6) x2) (ratR.neg (ratR.add x3 x4)) := by
    rw [← s]
    lib_ring
  rw [s']
  lib_ring
end

end StepNear
#print axioms StepNear.near
#print axioms StepNear.stp
#print axioms StepNear.ex_gen
