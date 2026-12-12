/-
  ym/RefFinal — T45, G78g route (B): glue for the generated final assembly. itM M k ≥ M; the step "rungs below n
  and rung n give rungs below n + 1"; the end reference in RC(1/7) from Bool data; chaining of t-cells.
  Lean 4 core only, no axioms.
-/
import ym.RefEnd
import ym.WStartRef

namespace RefFinal

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem itM_ge (M : Nat) : ∀ k, M ≤ FlowIter.itM M k
  | 0 => Nat.le_refl M
  | k + 1 => Nat.le_trans (itM_ge M k) (by show FlowIter.itM M k ≤ 4 * FlowIter.itM M k + 3; lib_nat_le)

theorem upto (P : Nat → Prop) (n : Nat) (h : ∀ k, k < n → P k) (hn : P n) : ∀ k, k < n + 1 → P k := fun k hk => by
  cases Nat.lt_or_ge k n with
  | inl hl => exact h k hl
  | inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) hg]; exact hn

theorem upto0 (P : Nat → Prop) : ∀ k, k < 0 → P k := fun k hk => absurd hk (Nat.not_lt_zero k)

/-- the end reference from its Bool data -/
theorem end_of_ok (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (H : List Nat) (P a d c e w E : Nat)
    (r : RefData.refOK H P a d c e w = true) (hPE : P + 4 ≤ E) (hend : RefEnd.endOK H (P + 2) = true) (h7 : 7 * c ≤ e) :
    RatioStep.RC K O (RefScalar.rat K O F 1 7)
      (RefB.refL K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) (RefScalar.rat K O F a d) E) := by
  obtain ⟨pos, vv, j1, j2, ry, base, _, ha, hd, he, hw, hew, hR, _, _⟩ := RefData.refOK_sound H P a d c e w r
  have sc := RefScalar.package K O F h1 h10 a d c e w ha hd he hw hew hR
  have G := RefGood.ref_good K O F h1 h10 H P _ _ E a d c e hPE (RefScalar.rat_nn K O F h1 h10 a d hd)
    (RefScalar.rat_ne K O F h1 h10 a d ha hd) (fun k => (sc.1 k).1) (fun k => (sc.1 k).2)
    (RefScalar.rat_mul K O F h1 h10 a d hd) hd (RefScalar.rat_mul K O F h1 h10 c e he) he (sc.2.1 E) pos vv j1 j2 ry base
  exact RefEnd.end_rc K O F h1 h10 H P E a d c e w ha hd he hw hew hR G.1 (Nat.le_trans (Nat.le_add_right _ 2) hPE) hend h7

/-- chaining one more cell in front -/
theorem cover_cons (H : List Nat) (Kk N den a b : Nat) (rest : List Nat)
    (h0 : WilsonHeatLR.cellOK a den b den Kk H N = true) (h1 : WStartRef.coverOK H Kk N den (b :: rest) = true) :
    WStartRef.coverOK H Kk N den (a :: b :: rest) = true := by
  show (WilsonHeatLR.cellOK a den b den Kk H N && WStartRef.coverOK H Kk N den (b :: rest)) = true
  rw [h0]; exact h1

theorem cover_one (H : List Nat) (Kk N den a : Nat) : WStartRef.coverOK H Kk N den [a] = true := rfl

end RefFinal

#print axioms RefFinal.itM_ge
#print axioms RefFinal.upto
#print axioms RefFinal.upto0
#print axioms RefFinal.end_of_ok
#print axioms RefFinal.cover_cons
#print axioms RefFinal.cover_one
