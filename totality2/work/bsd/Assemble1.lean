/-
  bsd/Assemble1.lean — T39 (goal G289e-6f): bookkeeping for the reduction of a descent class of E_42486 to (1, d₂).
    hc_unique       HC x β₁ β₂ and HC x γ₁ γ₂  ⇒  β₁ = γ₁ (the first coordinate determines its bits)
    hc_unique2      … and β₂ = γ₂
    all2_app        all2 f = true ⇒ f b = true
    inv_of          VSet.xorInv γ = true  ⇒  inVB (β ⊕ γ) = inVB β   (for every β)
    xorInv_Q3, Q4   the translation classes (73, 97) and (97, 7081) leave V-membership unchanged (rfl)
  Lean 4 core plus bsd/TransStep2, bsd/VSet.
-/
import bsd.TransStep2

namespace Assemble1
open DetChain LibRing LibRat LibInt QModel QCls B5S TransStep TransStep2

theorem cq_sq_eq (β γ : B5) (s t : Q) (hs : s ≠ zeroQ)
    (h : ratR.mul (cq β) (ratR.mul s s) = ratR.mul (cq γ) (ratR.mul t t)) : β = γ := by
  have h2 : normQ (β.cls * (s.num * s.num)) (1 * (s.den * s.den)) (mul_pos' (Nat.succ_pos 0) (mul_pos' s.den_pos s.den_pos))
      = normQ (γ.cls * (t.num * t.num)) (1 * (t.den * t.den)) (mul_pos' (Nat.succ_pos 0) (mul_pos' t.den_pos t.den_pos)) :=
    ((rmul β.cls (s.num * s.num) 1 (s.den * s.den) (Nat.succ_pos 0) (mul_pos' s.den_pos s.den_pos)).symm.trans
      ((congrArg (ratR.mul (cq β)) (e_yy s)).symm.trans h)).trans
      ((congrArg (ratR.mul (cq γ)) (e_yy t)).trans (rmul γ.cls (t.num * t.num) 1 (t.den * t.den) (Nat.succ_pos 0) (mul_pos' t.den_pos t.den_pos)))
  have e := (normQ_eq_iff _ _ _ _ _ _).1 h2
  have hs0 : s.num ≠ 0 := fun h0 => hs (zero_eq s h0)
  have ht0 : Int.ofNat t.den ≠ 0 := CopReduce.ofNat_ne_zero t.den_pos
  have hP : s.num * Int.ofNat t.den ≠ 0 := fun h0 => by
    cases int_noZD _ _ h0 with
    | inl h1 => exact hs0 h1
    | inr h1 => exact ht0 h1
  apply eq_of_cls β γ (s.num * Int.ofNat t.den) (t.num * Int.ofNat s.den) hP
  calc β.cls * ((s.num * Int.ofNat t.den) * (s.num * Int.ofNat t.den))
      = β.cls * (s.num * s.num) * Int.ofNat (1 * (t.den * t.den)) := by lib_int
    _ = γ.cls * (t.num * t.num) * Int.ofNat (1 * (s.den * s.den)) := e
    _ = γ.cls * ((t.num * Int.ofNat s.den) * (t.num * Int.ofNat s.den)) := by lib_int

theorem hc_unique (x : Q) (β1 β2 γ1 γ2 : B5) (h1 : HC x β1 β2) (h2 : HC x γ1 γ2) : β1 = γ1 ∧ β2 = γ2 := by
  obtain ⟨s, r, hs, hr, e1, e2⟩ := h1
  obtain ⟨s', r', _, _, e1', e2'⟩ := h2
  exact ⟨cq_sq_eq β1 γ1 s s' hs (e1.symm.trans e1'), cq_sq_eq β2 γ2 r r' hr (e2.symm.trans e2')⟩

theorem band_left : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem band_right : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

theorem all2_app (f : Bool → Bool) (h : VSet.all2 f = true) : ∀ b, f b = true
  | true => band_left h
  | false => band_right h

theorem beqB_eq : ∀ x y : Bool, VSet.beqB x y = true → x = y
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h

theorem inv_of (g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 : Bool) (h : VSet.xorInv g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 = true)
    (β1 β2 : B5) : inVB (β1.xor ⟨g1, g2, g3, g4, g5⟩) (β2.xor ⟨g6, g7, g8, g9, g10⟩) = inVB β1 β2 := by
  obtain ⟨s1, a1, b1, c1, d1⟩ := β1
  obtain ⟨s2, a2, b2, c2, d2⟩ := β2
  have h1 := all2_app _ (all2_app _ (all2_app _ (all2_app _ (all2_app _ (all2_app _ (all2_app _ (all2_app _
    (all2_app _ (all2_app _ h s1) a1) b1) c1) d1) s2) a2) b2) c2) d2
  exact beqB_eq _ _ h1

theorem xorInv_Q3 : VSet.xorInv false false false true false false false false false true = true := rfl
theorem xorInv_Q4 : VSet.xorInv false false false false true false false false true true = true := rfl

end Assemble1

#print axioms Assemble1.cq_sq_eq
#print axioms Assemble1.hc_unique
#print axioms Assemble1.band_left
#print axioms Assemble1.band_right
#print axioms Assemble1.all2_app
#print axioms Assemble1.beqB_eq
#print axioms Assemble1.inv_of
#print axioms Assemble1.xorInv_Q3
#print axioms Assemble1.xorInv_Q4
