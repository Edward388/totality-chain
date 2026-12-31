/-
  ym/ExpSwap — T45, CL1-b3 (Band0, region of BandP, step 47m-10p): the step inequality of ym/EndSwap from an inequality of the exponents.
  ex N is the truncated exponential; it is not multiplicative, but for arguments in [0, M] and all large N it is so up to a small error.
    three    **a1 + a2 + a3 ≤ k + (b1 + (b2 + b3)), all in [0, M], gives e(a1) e(a2) e(a3) ≤ (1 + 2 ε) e(k) e(b1) e(b2) e(b3)** at all orders N ≥ N0(M, ε)
    stp      for V1 = e(a) on good points and 0 elsewhere, and V2 ≥ θ e(a) on a larger set which contains the shifted good points, the inequality of the
             exponents a(x,y) + a(x',y') + f_(t+1)(y,y') ≤ k_t + a(α x, α y) + a(β x', β y') + f_t(x,x') gives **EndSwap.Stp with E_t = e(f_t) and
             c_t = (1 + 2 ε) e(k_t) ϑ²**, ϑ θ = 1
  With ε ≤ 1/(a + 1) the errors of all a + 1 steps stay bounded.  N0 depends on M, so on the box and the coupling, and not on the points.
  The inequality of the exponents is a hypothesis.  The gauge average inside one step of the box is not treated here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.EndSwap
import ym.StepVal

namespace ExpSwap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos
open UVRec (to_sub of_sub of_cert nn_add)
open ExpGain (ex ex_nn)
open RadMom (ab)
open StepVal (ex_ge)
open TrunStep (ex_mo)

/-- the entries of a list -/
def sel : List Q → Nat → Q
  | [], _ => ratR.zero
  | a :: _, 0 => a
  | _ :: l, i + 1 => sel l i

/-- in [0, M] -/
def Bd (M a : Q) : Prop := ratO.le ratR.zero a ∧ ratO.le a M

theorem sel_ab (M : Q) (hM : ratO.le ratR.zero M) : ∀ (l : List Q), (∀ a, a ∈ l → Bd M a) → ∀ i, ab ratR ratO (sel l i) M
  | [], _, _ => ⟨hM, of_cert ratR ratO _ _ _ hM (by
      show ratR.add M (ratR.neg (ratR.neg ratR.zero)) = M
      lib_ring)⟩
  | a :: _, h, 0 => by
    have q := h a (List.Mem.head _)
    exact ⟨q.2, of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ hM q.1) (by
      show ratR.add M (ratR.neg (ratR.neg a)) = ratR.add M a
      lib_ring)⟩
  | _ :: l, h, i + 1 => sel_ab M hM l (fun a ha => h a (List.Mem.tail _ ha)) i

theorem ge1 (x y : Q) (hx : ratO.le ratR.one x) (hy : ratO.le ratR.one y) : ratO.le ratR.one (ratR.mul x y) := by
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hx) (ratO.le_trans _ _ _ (GaussPos.one_nn ratR ratO) hy)) (to_sub ratR ratO _ _ hy)) ?_
  lib_ring

/-- **the product of three truncated exponentials against four** -/
theorem three (M ε : Q) (hM : ratO.le ratR.zero M) (hε : ratO.le ratR.zero ε) (hε0 : ε ≠ ratR.zero) : ∃ N0, ∀ j a1 a2 a3 k b1 b2 b3,
    Bd M a1 → Bd M a2 → Bd M a3 → Bd M k → Bd M b1 → Bd M b2 → Bd M b3 →
    ratO.le (ratR.add (ratR.add a1 a2) a3) (ratR.add k (ratR.add b1 (ratR.add b2 b3))) →
    ratO.le (ratR.mul (ratR.mul (ex (N0 + j) a1) (ex (N0 + j) a2)) (ex (N0 + j) a3))
      (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (ratR.mul (ex (N0 + j) k) (ratR.mul (ex (N0 + j) b1) (ratR.mul (ex (N0 + j) b2) (ex (N0 + j) b3))))) := by
  obtain ⟨N1, h1⟩ := TruncErr.T_small M ε (BoxConv.nn0 hM) (BoxConv.nn0 hε) hε0 2
  obtain ⟨N2, h2⟩ := TruncErr.T_small M ε (BoxConv.nn0 hM) (BoxConv.nn0 hε) hε0 3
  refine ⟨N1 + N2, fun j a1 a2 a3 k b1 b2 b3 i1 i2 i3 i4 i5 i6 i7 h => ?_⟩
  have t1 := h1 (N2 + j)
  have t2 := h2 (N1 + j)
  rw [show N1 + (N2 + j) = N1 + N2 + j by lib_nat] at t1
  rw [show N2 + (N1 + j) = N1 + N2 + j by lib_nat] at t2
  generalize N1 + N2 + j = N at t1 t2 ⊢
  have p1 := TrunProd.prod_close N 3 (sel [a1, a2, a3]) (fun _ => M) (sel_ab M hM _ (fun a ha => by
    cases ha with
    | head => exact i1
    | tail _ ha => cases ha with
      | head => exact i2
      | tail _ ha => cases ha with
        | head => exact i3
        | tail _ ha => exact nomatch ha))
  have p2 := TrunProd.prod_close N 4 (sel [k, b1, b2, b3]) (fun _ => M) (sel_ab M hM _ (fun a ha => by
    cases ha with
    | head => exact i4
    | tail _ ha => cases ha with
      | head => exact i5
      | tail _ ha => cases ha with
        | head => exact i6
        | tail _ ha => cases ha with
          | head => exact i7
          | tail _ ha => exact nomatch ha))
  have q1 : ratO.le (ratR.add (ratR.mul (ratR.mul (ratR.mul ratR.one (ex N a1)) (ex N a2)) (ex N a3)) (ratR.neg (ex N (ratR.add (ratR.add (ratR.add ratR.zero a1) a2) a3)))) ε :=
    ratO.le_trans _ _ _ p1.1 t1
  have q2 : ratO.le (ratR.neg (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.mul ratR.one (ex N k)) (ex N b1)) (ex N b2)) (ex N b3))
      (ratR.neg (ex N (ratR.add (ratR.add (ratR.add (ratR.add ratR.zero k) b1) b2) b3))))) ε := ratO.le_trans _ _ _ p2.2 t2
  have m : ratO.le (ex N (ratR.add (ratR.add (ratR.add ratR.zero a1) a2) a3)) (ex N (ratR.add (ratR.add (ratR.add (ratR.add ratR.zero k) b1) b2) b3)) :=
    ex_mo N _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.le_refl _) i1.1) i2.1) i3.1) (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h) (by lib_ring))
  have o := ge1 _ _ (ex_ge N k i4.1) (ge1 _ _ (ex_ge N b1 i5.1) (ge1 _ _ (ex_ge N b2 i6.1) (ex_ge N b3 i7.1)))
  have d := to_sub ratR ratO _ _ o
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ q1) (to_sub ratR ratO _ _ q2)) (to_sub ratR ratO _ _ m))
    (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hε d) (ratO.mul_nonneg _ _ hε d))) ?_
  generalize ex N (ratR.add (ratR.add (ratR.add ratR.zero a1) a2) a3) = x1
  generalize ex N (ratR.add (ratR.add (ratR.add (ratR.add ratR.zero k) b1) b2) b3) = x2
  generalize ex N a1 = x3
  generalize ex N a2 = x4
  generalize ex N a3 = x5
  generalize ex N k = x6
  generalize ex N b1 = x7
  generalize ex N b2 = x8
  generalize ex N b3 = x9
  lib_ring

section
variable {A : Type} (a : A → A → Q) (f : Nat → A → A → Q) (k : Nat → Q) (α β : Nat → A → A) (G G' : A → Prop) (M : Q)

/-- **the inequality of the exponents at good points** -/
def Ie : Prop := ∀ t x x' y y', G x → G x' → G y → G y' →
  ratO.le (ratR.add (ratR.add (a x y) (a x' y')) (f (t + 1) y y')) (ratR.add (k t) (ratR.add (f t x x') (ratR.add (a (α t x) (α (t + 1) y)) (a (β t x') (β (t + 1) y')))))

/-- **the step inequality** -/
theorem stp (hM : ratO.le ratR.zero M) (ε : Q) (hε : ratO.le ratR.zero ε) (hε0 : ε ≠ ratR.zero)
    (ha : ∀ x y, Bd M (a x y)) (hf : ∀ t x y, Bd M (f t x y)) (hk : ∀ t, Bd M (k t)) (hα : ∀ t x, G x → G' (α t x)) (hβ : ∀ t x, G x → G' (β t x)) (H : Ie a f k α β G) :
    ∃ N0, ∀ j (V1 V2 : A → A → Q) (θ ϑ : Q), ratO.le ratR.zero θ → ratO.le ratR.zero ϑ → ratR.mul ϑ θ = ratR.one → (∀ x y, ratO.le ratR.zero (V2 x y)) →
      (∀ x y, V1 x y = ratR.zero ∨ (G x ∧ G y ∧ V1 x y = ex (N0 + j) (a x y))) → (∀ x y, G' x → G' y → ratO.le (ratR.mul θ (ex (N0 + j) (a x y))) (V2 x y)) →
      EndSwap.Stp ratR ratO V1 V2 α β (fun t x y => ex (N0 + j) (f t x y)) (fun t => ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (ex (N0 + j) (k t))) (ratR.mul ϑ ϑ)) := by
  obtain ⟨N0, h⟩ := three M ε hM hε hε0
  refine ⟨N0, fun j V1 V2 θ ϑ θ0 ϑ0 hθ V20 hV1 hV2 t x x' y y' => ?_⟩
  have h := h j
  generalize N0 + j = N at h hV1 hV2 ⊢
  have e2 : ratO.le ratR.zero (ratR.add ratR.one (ratR.add ε ε)) := nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (nn_add ratR ratO _ _ hε hε)
  have r0 : ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (ex N (k t))) (ratR.mul ϑ ϑ))
      (ratR.mul (ex N (f t x x')) (ratR.mul (V2 (α t x) (α (t + 1) y)) (V2 (β t x') (β (t + 1) y'))))) :=
    ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ e2 (ex_nn N _ (hk t).1)) (ratO.mul_nonneg _ _ ϑ0 ϑ0)) (ratO.mul_nonneg _ _ (ex_nn N _ (hf t x x').1) (ratO.mul_nonneg _ _ (V20 _ _) (V20 _ _)))
  show ratO.le (ratR.mul (ratR.mul (V1 x y) (V1 x' y')) (ex N (f (t + 1) y y')))
    (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (ex N (k t))) (ratR.mul ϑ ϑ)) (ratR.mul (ex N (f t x x')) (ratR.mul (V2 (α t x) (α (t + 1) y)) (V2 (β t x') (β (t + 1) y')))))
  cases hV1 x y with
  | inl z =>
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) r0
    rw [z]
    lib_ring
  | inr z =>
    cases hV1 x' y' with
    | inl z' =>
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) r0
      rw [z']
      lib_ring
    | inr z' =>
      rw [z.2.2, z'.2.2]
      have q := h (a x y) (a x' y') (f (t + 1) y y') (k t) (f t x x') (a (α t x) (α (t + 1) y)) (a (β t x') (β (t + 1) y')) (ha _ _) (ha _ _) (hf _ _ _) (hk t) (hf _ _ _) (ha _ _) (ha _ _)
        (H t x x' y y' z.1 z'.1 z.2.1 z'.2.1)
      have v1 := hV2 (α t x) (α (t + 1) y) (hα _ _ z.1) (hα _ _ z.2.1)
      have v2 := hV2 (β t x') (β (t + 1) y') (hβ _ _ z'.1) (hβ _ _ z'.2.1)
      have v3 := TwGroup.mul2 ratR ratO _ _ _ _ (ratO.mul_nonneg _ _ θ0 (ex_nn N _ (ha _ _).1)) (ratO.mul_nonneg _ _ θ0 (ex_nn N _ (ha _ _).1)) v1 v2
      have c0 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ e2 (ex_nn N _ (hk t).1)) (ratO.mul_nonneg _ _ ϑ0 ϑ0)) (ex_nn N _ (hf t x x').1)
      refine ratO.le_trans _ _ _ q (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ v3)) ?_)
      generalize V2 (α t x) (α (t + 1) y) = x1
      generalize V2 (β t x') (β (t + 1) y') = x2
      generalize ex N (a (α t x) (α (t + 1) y)) = x3
      generalize ex N (a (β t x') (β (t + 1) y')) = x4
      generalize ex N (f t x x') = x5
      generalize ex N (k t) = x6
      have hh : ratR.mul (ratR.mul ϑ θ) (ratR.mul ϑ θ) = ratR.one := by
        rw [hθ]
        exact ratR.one_mul _
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) x6) (ratR.mul ϑ ϑ)) (ratR.mul x5 (ratR.mul x1 x2)))
        (ratR.neg (ratR.mul (ratR.mul (ratR.mul ϑ θ) (ratR.mul ϑ θ)) (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (ratR.mul x6 (ratR.mul x5 (ratR.mul x3 x4))))))) ?_ (by lib_ring)
      rw [hh, ratR.one_mul]
end

end ExpSwap
#print axioms ExpSwap.sel_ab
#print axioms ExpSwap.ge1
#print axioms ExpSwap.three
#print axioms ExpSwap.stp
