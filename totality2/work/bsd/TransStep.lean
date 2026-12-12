/-
  bsd/TransStep.lean — T39 (goal G289e-6b): translating a descent class along a chord, over Q.
  For rational points P₁ (class (β₁, β₂)) and P₂ (class (γ₁, γ₂)) of E_n (n = 42486) with x₁ ≠ x₂ and both away from
  E[2], the third chord point P₃ either is away from E[2] with class (β₁ ⊕ γ₁, β₂ ⊕ γ₂), or is a 2-torsion point and then
  (β₁ ⊕ γ₁, β₂ ⊕ γ₂) is the class of that torsion point, which lies in V.
    HC x β₁ β₂        x = cq β₁·s², x − n = cq β₂·r²   (QCls.HasCls)
    third_cq          a = cq β·s², b = cq γ·t², a·b ≠ 0, a·b·c = w²  ⇒  c = cq (β ⊕ γ)·T²
    cls3              the third coordinate: x + n = cq (β₁ ⊕ β₂)·T²
    bits_of_eq        castQ (cls κ·m²) = cq δ·T²  ⇒  δ = κ
    step              the dichotomy above
  Lean 4 core plus bsd/B5, bsd/TransQ, bsd/TransCls, bsd/VSet.
-/
import bsd.B5
import bsd.TransQ
import bsd.TransCls
import bsd.VSet

namespace TransStep
open DetChain LibRing LibRat LibInt QModel QCls B5S TransQ

def HC (x : Q) (β1 β2 : B5) : Prop := HasCls x β1.s β1.a β1.b β1.c β1.d β2.s β2.a β2.b β2.c β2.d

/-- nondegenerate: x, x − n, x + n all nonzero -/
def ND (x : Q) : Prop := x ≠ zeroQ ∧ sub ratR x nQ ≠ zeroQ ∧ sub ratR x (negQ nQ) ≠ zeroQ

theorem sub0 (x : Q) : sub ratR x zeroQ = x := by
  show sub ratR x ratR.zero = x; lib_ring

theorem mul_ne (a b : Q) (ha : a ≠ zeroQ) (hb : b ≠ zeroQ) : ratR.mul a b ≠ zeroQ := fun h => by
  cases rat_noZD a b h with
  | inl h1 => exact ha h1
  | inr h1 => exact hb h1

theorem third_cq (β γ : B5) (a b c sa sb w : Q) (ha : a = ratR.mul (cq β) (ratR.mul sa sa))
    (hb : b = ratR.mul (cq γ) (ratR.mul sb sb)) (hab : ratR.mul a b ≠ zeroQ)
    (hc : ratR.mul (ratR.mul a b) c = ratR.mul w w) : ∃ T : Q, c = ratR.mul (cq (β.xor γ)) (ratR.mul T T) := by
  have e := TransCls.third_cls ratR invQ (fun a h => mul_invQ a h) a b c (cq β) (cq γ) sa sb w ha hb hab hc
  refine ⟨ratR.mul (cq (β.and γ)) (ratR.mul w (invQ (ratR.mul (ratR.mul (cq β) (cq γ)) (ratR.mul sa sb)))), ?_⟩
  rw [e, cq_mul β γ]; lib_ring

theorem T_ne (δ : B5) (c T : Q) (hc : c ≠ zeroQ) (e : c = ratR.mul (cq δ) (ratR.mul T T)) : T ≠ zeroQ :=
  fun h0 => hc (by rw [e, h0]; show ratR.mul (cq δ) (ratR.mul ratR.zero ratR.zero) = ratR.zero; lib_ring)

/-- the third coordinate x + n -/
theorem cls3 (x y : Q) (o : OnE x y) (β1 β2 : B5) (h : HC x β1 β2) (hx : x ≠ zeroQ) (hxn : sub ratR x nQ ≠ zeroQ) :
    ∃ T : Q, sub ratR x (negQ nQ) = ratR.mul (cq (β1.xor β2)) (ratR.mul T T) := by
  obtain ⟨s, r, _, _, hs, hr⟩ := h
  have o' : ratR.mul (ratR.mul x (sub ratR x nQ)) (sub ratR x (negQ nQ)) = ratR.mul y y := by
    have o2 : ratR.mul y y = ratR.mul (ratR.mul (sub ratR x zeroQ) (sub ratR x nQ)) (sub ratR x (negQ nQ)) := o
    rw [o2, sub0]
  exact third_cq β1 β2 x (sub ratR x nQ) (sub ratR x (negQ nQ)) s r y hs hr (mul_ne _ _ hx hxn) o'

theorem bits_of_eq (κ δ : B5) (m : Int) (hm : m ≠ 0) (T : Q)
    (h : castQ (κ.cls * (m * m)) = ratR.mul (cq δ) (ratR.mul T T)) : δ = κ := by
  have h2 : ratR.mul (cq δ) (ratR.mul T T)
      = normQ (δ.cls * (T.num * T.num)) (1 * (T.den * T.den)) (mul_pos' (Nat.succ_pos 0) (mul_pos' T.den_pos T.den_pos)) :=
    (congrArg (ratR.mul (cq δ)) (e_yy T)).trans (rmul δ.cls (T.num * T.num) 1 (T.den * T.den) (Nat.succ_pos 0) (mul_pos' T.den_pos T.den_pos))
  have e := (normQ_eq_iff _ _ _ _ _ _).1 (h.trans h2)
  have hq : Int.ofNat T.den ≠ 0 := CopReduce.ofNat_ne_zero T.den_pos
  have hmq : m * Int.ofNat T.den ≠ 0 := fun h0 => by
    cases int_noZD m _ h0 with
    | inl h1 => exact hm h1
    | inr h1 => exact hq h1
  have e2 : κ.cls * ((m * Int.ofNat T.den) * (m * Int.ofNat T.den)) = δ.cls * (T.num * T.num) := by
    calc κ.cls * ((m * Int.ofNat T.den) * (m * Int.ofNat T.den))
        = κ.cls * (m * m) * Int.ofNat (1 * (T.den * T.den)) := by lib_int
      _ = δ.cls * (T.num * T.num) * Int.ofNat 1 := e
      _ = δ.cls * (T.num * T.num) := by lib_int
  exact (eq_of_cls κ δ _ _ hmq e2).symm

/-! ## Bit algebra -/

theorem xor4 : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xor_cancel : ∀ x k : Bool, x = xor (xor x k) k := by
  intro x k; cases x <;> cases k <;> rfl

theorem xor4B (β1 β2 γ1 γ2 : B5) : (β1.xor β2).xor (γ1.xor γ2) = (β1.xor γ1).xor (β2.xor γ2) := by
  obtain ⟨s1, a1, b1, c1, d1⟩ := β1
  obtain ⟨s2, a2, b2, c2, d2⟩ := β2
  obtain ⟨s3, a3, b3, c3, d3⟩ := γ1
  obtain ⟨s4, a4, b4, c4, d4⟩ := γ2
  show B5.mk (xor (xor s1 s2) (xor s3 s4)) (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4))
      (xor (xor c1 c2) (xor c3 c4)) (xor (xor d1 d2) (xor d3 d4))
    = B5.mk (xor (xor s1 s3) (xor s2 s4)) (xor (xor a1 a3) (xor a2 a4)) (xor (xor b1 b3) (xor b2 b4))
      (xor (xor c1 c3) (xor c2 c4)) (xor (xor d1 d3) (xor d2 d4))
  rw [xor4 s1 s2 s3 s4, xor4 a1 a2 a3 a4, xor4 b1 b2 b3 b4, xor4 c1 c2 c3 c4, xor4 d1 d2 d3 d4]

theorem solve (δ1 δ2 K12 K2 : B5) (h12 : δ1.xor δ2 = K12) (h2 : δ2 = K2) : δ1 = K12.xor K2 := by
  rw [← h12, h2]
  obtain ⟨s1, a1, b1, c1, d1⟩ := δ1
  obtain ⟨s2, a2, b2, c2, d2⟩ := K2
  show B5.mk s1 a1 b1 c1 d1
    = B5.mk (xor (xor s1 s2) s2) (xor (xor a1 a2) a2) (xor (xor b1 b2) b2) (xor (xor c1 c2) c2) (xor (xor d1 d2) d2)
  rw [← xor_cancel s1 s2, ← xor_cancel a1 a2, ← xor_cancel b1 b2, ← xor_cancel c1 c2, ← xor_cancel d1 d2]

end TransStep

#print axioms TransStep.sub0
#print axioms TransStep.mul_ne
#print axioms TransStep.third_cq
#print axioms TransStep.T_ne
#print axioms TransStep.cls3
#print axioms TransStep.bits_of_eq
#print axioms TransStep.xor4
#print axioms TransStep.xor_cancel
#print axioms TransStep.xor4B
#print axioms TransStep.solve
