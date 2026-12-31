/-
  ym/FormSwap — T45, CL1-b3 (Band0, region of BandP, step 47m-11d): the exchange of two paths for a quadratic action which is not divided into modes.
  The frequencies of the box are not rational numbers, so its quadratic form is not a sum of modes over the rational numbers.  Here X has a sum and a negative,
  T and M are symmetric biadditive forms, and a step costs T(x - y, x - y) + M(x, x) + M(y, y).
    El       the classical equation: T(h_(t+1) - h_(t+2), v) - T(h_t - h_(t+1), v) + 2 M(h_(t+1), v) = 0 for all v
    P        the momentum P_t(v) = 2 T(h_t - h_(t+1), v) + 2 M(h_t, v)
    step     **the change of the two actions in one step is P_t(x - x' + h_t) - P_(t+1)(y - y' + h_(t+1))**
    ex       so ym/QuadSwap holds for forms: Ex, the exact change by terms at the two times
    near, stp   **the step inequality of ym/ReachSwap from Ex and the size of the remainder**, for any q and f with Ex
  That a classical solution from δ to 0 exists and that its last momentum is small is not shown here.  Lean 4 core only, no axioms.
-/
import ym.NearQuad

namespace FormSwap

section
variable {R : Type} (K : DetChain.CRing R) {X : Type} (ad : X → X → X) (ng : X → X)

/-- symmetric and additive -/
structure Bi (B : X → X → R) : Prop where
  sy : ∀ x y, B x y = B y x
  ar : ∀ z x y, B z (ad x y) = K.add (B z x) (B z y)
  nr : ∀ z x, B z (ng x) = K.neg (B z x)

variable {K ad ng}
theorem Bi.al {B : X → X → R} (b : Bi K ad ng B) (x y z : X) : B (ad x y) z = K.add (B x z) (B y z) := by
  rw [b.sy, b.ar, b.sy z x, b.sy z y]
theorem Bi.nl {B : X → X → R} (b : Bi K ad ng B) (x z : X) : B (ng x) z = K.neg (B x z) := by
  rw [b.sy, b.nr, b.sy z x]
variable (K ad ng)
variable (T M : X → X → R) (bT : Bi K ad ng T) (bM : Bi K ad ng M) (h : Nat → X)

/-- the cost of a step -/
def s (x y : X) : R := K.add (T (ad x (ng y)) (ad x (ng y))) (K.add (M x x) (M y y))
/-- twice -/
def tw (a : R) : R := K.add a a
/-- **the classical equation** -/
def El : Prop := ∀ t v, K.add (K.add (T (ad (h (t + 1)) (ng (h (t + 2)))) v) (K.neg (T (ad (h t) (ng (h (t + 1)))) v))) (tw K (M (h (t + 1)) v)) = K.zero
/-- the momentum -/
def P (t : Nat) (v : X) : R := K.add (tw K (T (ad (h t) (ng (h (t + 1)))) v)) (tw K (M (h t) v))

theorem mom (E : El K ad ng T M h) (t : Nat) (v : X) : P K ad ng T M h (t + 1) v = K.add (tw K (T (ad (h t) (ng (h (t + 1)))) v)) (K.neg (tw K (M (h (t + 1)) v))) := by
  have e := E t v
  unfold P
  generalize T (ad (h (t + 1)) (ng (h (t + 1 + 1)))) v = x1 at e ⊢
  generalize T (ad (h t) (ng (h (t + 1)))) v = x2 at e ⊢
  generalize M (h (t + 1)) v = x3 at e ⊢
  refine Eq.trans (b := K.add (tw K (K.add (K.add x1 (K.neg x2)) (tw K x3))) (K.add (tw K x2) (K.neg (tw K x3)))) ?_ ?_
  · unfold tw
    lib_ring
  · rw [e]
    unfold tw
    lib_ring

include bT bM in
/-- **one step** -/
theorem step (E : El K ad ng T M h) (t : Nat) (x x' y y' : X) :
    K.add (s K ad ng T M (ad x (h t)) (ad y (h (t + 1)))) (s K ad ng T M (ad x' (ng (h t))) (ad y' (ng (h (t + 1))))) =
      K.add (K.add (s K ad ng T M x y) (s K ad ng T M x' y'))
        (K.add (P K ad ng T M h t (ad (ad x (ng x')) (h t))) (K.neg (P K ad ng T M h (t + 1) (ad (ad y (ng y')) (h (t + 1)))))) := by
  rw [mom K ad ng T M h E t]
  unfold P s tw
  generalize h (t + 1) = k
  generalize h t = i
  simp only [bT.ar, bT.nr, bT.al, bT.nl, bM.ar, bM.nr, bM.al, bM.nl]
  rw [bT.sy x i, bT.sy x k, bT.sy y i, bT.sy y k, bT.sy x y, bT.sy x' i, bT.sy x' k, bT.sy y' i, bT.sy y' k, bT.sy x' y', bT.sy i k, bM.sy x i, bM.sy y k, bM.sy x' i, bM.sy y' k]
  generalize T i x = a1
  generalize T k x = a2
  generalize T i y = a3
  generalize T k y = a4
  generalize T y x = a5
  generalize T i x' = a6
  generalize T k x' = a7
  generalize T i y' = a8
  generalize T k y' = a9
  generalize T y' x' = a10
  generalize T k i = a11
  generalize T x x = a12
  generalize T y y = a13
  generalize T x' x' = a14
  generalize T y' y' = a15
  generalize T i i = a16
  generalize T k k = a17
  generalize M i x = b1
  generalize M k y = b2
  generalize M i x' = b3
  generalize M k y' = b4
  generalize M x x = b5
  generalize M y y = b6
  generalize M x' x' = b7
  generalize M y' y' = b8
  generalize M i i = b9
  generalize M k k = b10
  lib_ring
end

section
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open QuadSwap (sb)
open NearQuad (four)
open RadMom (ab)
open ExpSwap (Bd three)
open ExpGain (ex ex_nn)

variable {A : Type} (q : A → A → Q) (f : Nat → A → A → Q) (b : A → A → Q) (Ma F : Q) (α β : Nat → A → A)

/-- **the exact change by terms at the two times** -/
def Ex : Prop := ∀ t x x' y y', ratR.add (ratR.add (q (α t x) (α (t + 1) y)) (q (β t x') (β (t + 1) y'))) (f (t + 1) y y') = ratR.add (ratR.add (q x y) (q x' y')) (f t x x')

/-- forms have it -/
theorem ex_form {X : Type} (ad : X → X → X) (ng : X → X) (T M : X → X → Q) (bT : Bi ratR ad ng T) (bM : Bi ratR ad ng M) (h : Nat → X) (E : El ratR ad ng T M h) (φ : A → X)
    (ha : ∀ t x, φ (α t x) = ad (φ x) (h t)) (hb : ∀ t x, φ (β t x) = ad (φ x) (ng (h t))) :
    Ex (fun x y => s ratR ad ng T M (φ x) (φ y)) (fun t x x' => P ratR ad ng T M h t (ad (ad (φ x) (ng (φ x'))) (h t))) α β := fun t x x' y y' => by
  show ratR.add (ratR.add (s ratR ad ng T M (φ (α t x)) (φ (α (t + 1) y))) (s ratR ad ng T M (φ (β t x')) (φ (β (t + 1) y')))) (P ratR ad ng T M h (t + 1) (ad (ad (φ y) (ng (φ y'))) (h (t + 1)))) =
    ratR.add (ratR.add (s ratR ad ng T M (φ x) (φ y)) (s ratR ad ng T M (φ x') (φ y'))) (P ratR ad ng T M h t (ad (ad (φ x) (ng (φ x'))) (h t)))
  rw [ha, ha, hb, hb, step ratR ad ng T M bT bM h E t]
  generalize P ratR ad ng T M h (t + 1) (ad (ad (φ y) (ng (φ y'))) (h (t + 1))) = x1
  generalize P ratR ad ng T M h t (ad (ad (φ x) (ng (φ x'))) (h t)) = x2
  generalize ratR.add (s ratR ad ng T M (φ x) (φ y)) (s ratR ad ng T M (φ x') (φ y')) = x3
  lib_ring

/-- **the inequality of the exponents from the size of the remainder** -/
theorem near (hq : Ex q f α β) (ε : Q) (t : Nat) (x x' y y' : A)
    (n1 : ab ratR ratO (sb ratR (b x y) (q x y)) ε) (n2 : ab ratR ratO (sb ratR (b x' y') (q x' y')) ε)
    (n3 : ab ratR ratO (sb ratR (b (α t x) (α (t + 1) y)) (q (α t x) (α (t + 1) y))) ε)
    (n4 : ab ratR ratO (sb ratR (b (β t x') (β (t + 1) y')) (q (β t x') (β (t + 1) y'))) ε) :
    ratO.le (ratR.add (ratR.add (ratR.add Ma (ratR.neg (b x y))) (ratR.add Ma (ratR.neg (b x' y')))) (ratR.add F (f (t + 1) y y')))
      (ratR.add (four ε) (ratR.add (ratR.add F (f t x x'))
        (ratR.add (ratR.add Ma (ratR.neg (b (α t x) (α (t + 1) y)))) (ratR.add Ma (ratR.neg (b (β t x') (β (t + 1) y'))))))) := by
  have e := hq t x x' y y'
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ n1.2) (to_sub ratR ratO _ _ n2.2)) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ n3.1) (to_sub ratR ratO _ _ n4.1))) ?_
  generalize f (t + 1) y y' = x1 at e ⊢
  generalize f t x x' = x2 at e ⊢
  generalize b (α t x) (α (t + 1) y) = x3
  generalize b (β t x') (β (t + 1) y') = x4
  generalize q (α t x) (α (t + 1) y) = x5 at e ⊢
  generalize q (β t x') (β (t + 1) y') = x6 at e ⊢
  generalize q x y = x7 at e ⊢
  generalize q x' y' = x8 at e ⊢
  have e2 : x2 = ratR.add (ratR.add (ratR.add x5 x6) x1) (ratR.neg (ratR.add x7 x8)) := by
    rw [e]
    lib_ring
  rw [e2]
  unfold four sb
  lib_ring

/-- **the step inequality from the size of the remainder** -/
theorem stp (hq : Ex q f α β)
    (ε ε' M : Q) (P P' : Nat → A → Prop) (T : Nat) (S1 S2 : Nat → A → A → Prop)
    (n1 : ∀ t x y, S1 t x y → ab ratR ratO (sb ratR (b x y) (q x y)) ε ∧ ab ratR ratO (sb ratR (b (α t x) (α (t + 1) y)) (q (α t x) (α (t + 1) y))) ε)
    (n2 : ∀ t x y, S2 t x y → ab ratR ratO (sb ratR (b x y) (q x y)) ε ∧ ab ratR ratO (sb ratR (b (β t x) (β (t + 1) y)) (q (β t x) (β (t + 1) y))) ε)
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
  refine ⟨N0, fun j V1 V2 θ ϑ θ0 ϑ0 hθ V20 hV1 hV1' hV2 hV2' t _ _ x x' y y' p p' => ?_⟩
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
        (near q f b Ma F α β hq ε t x x' y y' u1.1 u2.1 u1.2 u2.2)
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
end

end FormSwap
#print axioms FormSwap.Bi.al
#print axioms FormSwap.Bi.nl
#print axioms FormSwap.mom
#print axioms FormSwap.step
#print axioms FormSwap.ex_form
#print axioms FormSwap.near
#print axioms FormSwap.stp
