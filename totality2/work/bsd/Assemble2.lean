/-
  bsd/Assemble2.lean — T39 (goal G289e-6f): clearing the first-coordinate bits of a descent class of E_42486 not in V by
  chord steps with the translation points Q0 (−1), Q1 (2), Q2 (3), Q3 (73), Q4 (97).
    St x y β₁ β₂      (x, y) ∈ E(Q), x(x − n)(x + n) ≠ 0, class (β₁, β₂), and (β₁, β₂) ∉ V
    trans_by          St for (β₁, β₂) ⇒ St for (β₁ ⊕ q₁, β₂ ⊕ q₂) when (q₁, q₂) is the class of an explicit point in V
    clear             St for (β₁, β₂) ⇒ St for some (0, β₂′)
  Lean 4 core plus bsd/Assemble1, bsd/TransPts.
-/
import bsd.Assemble1
import bsd.TransPts

namespace Assemble2
open DetChain LibRing LibRat LibInt QModel QCls B5S TransStep TransStep2 TransQ Assemble1 TransPts

def St (x y : Q) (β1 β2 : B5) : Prop := OnE x y ∧ ND x ∧ HC x β1 β2 ∧ inVB β1 β2 = false

theorem trans_by (x y : Q) (β1 β2 : B5) (hs : St x y β1 β2) (qx qy : Q) (q1 q2 : B5) (qon : OnE qx qy) (qnd : ND qx)
    (qhc : HC qx q1 q2) (qV : inVB q1 q2 = true) (qinv : inVB (β1.xor q1) (β2.xor q2) = inVB β1 β2) :
    ∃ x' y' : Q, St x' y' (β1.xor q1) (β2.xor q2) := by
  obtain ⟨o, nd, hc, hV⟩ := hs
  have hxq : x ≠ qx := fun h => by
    rw [h] at hc
    obtain ⟨e1, e2⟩ := hc_unique qx β1 β2 q1 q2 hc qhc
    rw [e1, e2, qV] at hV
    exact Bool.noConfusion hV
  cases step x y qx qy o qon hxq β1 β2 q1 q2 hc qhc nd qnd with
  | inl h =>
    exact ⟨x3 x y qx qy, y3 x y qx qy, third_onE x y qx qy hxq o qon, h.1, h.2, qinv.trans hV⟩
  | inr h =>
    rw [qinv, hV] at h
    exact Bool.noConfusion h

theorem xf (a : Bool) : xor a false = a := by cases a <;> rfl

theorem xt (a : Bool) (h : a = true) : xor a true = false := by rw [h]; rfl

theorem clear_s (x y : Q) (β1 β2 : B5) (hs : St x y β1 β2) :
    ∃ x' y' : Q, ∃ γ1 γ2 : B5, St x' y' γ1 γ2 ∧ γ1.s = false ∧ γ1.a = β1.a ∧ γ1.b = β1.b ∧ γ1.c = β1.c ∧ γ1.d = β1.d := by
  cases hb : β1.s with
  | false => exact ⟨x, y, β1, β2, hs, hb, rfl, rfl, rfl, rfl⟩
  | true =>
    obtain ⟨x', y', h'⟩ := trans_by x y β1 β2 hs Q0x Q0y Q0b1 Q0b2 Q0_on Q0_nd Q0_hc rfl
      (inv_of true false false false false true true true true true VSet.xorInv_T0 β1 β2)
    exact ⟨x', y', _, _, h', xt _ hb, xf _, xf _, xf _, xf _⟩

theorem clear_a (x y : Q) (β1 β2 : B5) (hs : St x y β1 β2) :
    ∃ x' y' : Q, ∃ γ1 γ2 : B5, St x' y' γ1 γ2 ∧ γ1.s = β1.s ∧ γ1.a = false ∧ γ1.b = β1.b ∧ γ1.c = β1.c ∧ γ1.d = β1.d := by
  cases hb : β1.a with
  | false => exact ⟨x, y, β1, β2, hs, rfl, hb, rfl, rfl, rfl⟩
  | true =>
    obtain ⟨x', y', h'⟩ := trans_by x y β1 β2 hs Q1x Q1y Q1b1 Q1b2 Q1_on Q1_nd Q1_hc rfl
      (inv_of false true false false false false false true false false VSet.xorInv_G1 β1 β2)
    exact ⟨x', y', _, _, h', xf _, xt _ hb, xf _, xf _, xf _⟩

theorem clear_b (x y : Q) (β1 β2 : B5) (hs : St x y β1 β2) :
    ∃ x' y' : Q, ∃ γ1 γ2 : B5, St x' y' γ1 γ2 ∧ γ1.s = β1.s ∧ γ1.a = β1.a ∧ γ1.b = false ∧ γ1.c = β1.c ∧ γ1.d = β1.d := by
  cases hb : β1.b with
  | false => exact ⟨x, y, β1, β2, hs, rfl, rfl, hb, rfl, rfl⟩
  | true =>
    obtain ⟨x', y', h'⟩ := trans_by x y β1 β2 hs Q2x Q2y Q2b1 Q2b2 Q2_on Q2_nd Q2_hc rfl
      (inv_of false false true false false false true true true false VSet.xorInv_G2 β1 β2)
    exact ⟨x', y', _, _, h', xf _, xf _, xt _ hb, xf _, xf _⟩

theorem clear_c (x y : Q) (β1 β2 : B5) (hs : St x y β1 β2) :
    ∃ x' y' : Q, ∃ γ1 γ2 : B5, St x' y' γ1 γ2 ∧ γ1.s = β1.s ∧ γ1.a = β1.a ∧ γ1.b = β1.b ∧ γ1.c = false ∧ γ1.d = β1.d := by
  cases hb : β1.c with
  | false => exact ⟨x, y, β1, β2, hs, rfl, rfl, rfl, hb, rfl⟩
  | true =>
    obtain ⟨x', y', h'⟩ := trans_by x y β1 β2 hs Q3x Q3y Q3b1 Q3b2 Q3_on Q3_nd Q3_hc rfl
      (inv_of false false false true false false false false false true xorInv_Q3 β1 β2)
    exact ⟨x', y', _, _, h', xf _, xf _, xf _, xt _ hb, xf _⟩

theorem clear_d (x y : Q) (β1 β2 : B5) (hs : St x y β1 β2) :
    ∃ x' y' : Q, ∃ γ1 γ2 : B5, St x' y' γ1 γ2 ∧ γ1.s = β1.s ∧ γ1.a = β1.a ∧ γ1.b = β1.b ∧ γ1.c = β1.c ∧ γ1.d = false := by
  cases hb : β1.d with
  | false => exact ⟨x, y, β1, β2, hs, rfl, rfl, rfl, rfl, hb⟩
  | true =>
    obtain ⟨x', y', h'⟩ := trans_by x y β1 β2 hs Q4x Q4y Q4b1 Q4b2 Q4_on Q4_nd Q4_hc rfl
      (inv_of false false false false true false false false true true xorInv_Q4 β1 β2)
    exact ⟨x', y', _, _, h', xf _, xf _, xf _, xf _, xt _ hb⟩

theorem eta0 (γ : B5) (h1 : γ.s = false) (h2 : γ.a = false) (h3 : γ.b = false) (h4 : γ.c = false) (h5 : γ.d = false) :
    γ = ⟨false, false, false, false, false⟩ := by
  obtain ⟨s, a, b, c, d⟩ := γ
  cases h1; cases h2; cases h3; cases h4; cases h5; rfl

/-- **Reduction to the first coordinate 1.** -/
theorem clear (x y : Q) (β1 β2 : B5) (hs : St x y β1 β2) :
    ∃ x' y' : Q, ∃ γ2 : B5, St x' y' ⟨false, false, false, false, false⟩ γ2 := by
  obtain ⟨x1, y1, g1, g2, h1, s1, a1, b1, c1, d1⟩ := clear_s x y β1 β2 hs
  obtain ⟨x2, y2, k1, k2, h2, s2, a2, b2, c2, d2⟩ := clear_a x1 y1 g1 g2 h1
  obtain ⟨x3', y3', l1, l2, h3, s3, a3, b3, c3, d3⟩ := clear_b x2 y2 k1 k2 h2
  obtain ⟨x4, y4, m1, m2, h4, s4, a4, b4, c4, d4⟩ := clear_c x3' y3' l1 l2 h3
  obtain ⟨x5, y5, p1, p2, h5, s5, a5, b5, c5, d5⟩ := clear_d x4 y4 m1 m2 h4
  have e := eta0 p1 (s5.trans (s4.trans (s3.trans (s2.trans s1)))) (a5.trans (a4.trans (a3.trans a2)))
    (b5.trans (b4.trans b3)) (c5.trans c4) d5
  rw [e] at h5
  exact ⟨x5, y5, p2, h5⟩

end Assemble2

#print axioms Assemble2.trans_by
#print axioms Assemble2.xf
#print axioms Assemble2.xt
#print axioms Assemble2.clear_s
#print axioms Assemble2.clear_a
#print axioms Assemble2.clear_b
#print axioms Assemble2.clear_c
#print axioms Assemble2.clear_d
#print axioms Assemble2.eta0
#print axioms Assemble2.clear
