/-
  lib/PtDivMonic.lean — T46 shared library: division with remainder by a monic polynomial in the polynomial
  ring Pt K of lib/PolyCRing, over any commutative ring with decidable equality:
    cf_addT, cf_negT, cf_CmulT, cf_XT0, cf_XTs, cf_CT     coefficients of sums, negatives, c·g, x·h, constants
    Small d r            every coefficient of r from index d on vanishes (deg r < d)
    div_monic_list       g monic of degree d  ⇒  emb l = q g + r with Small d r
    div_monic            the same for every f in Pt K
  The quotient is built by Horner recursion: one reduction step by the top coefficient per new coefficient.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtUnits

namespace LibPtDivMonic
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyEv LibPtFactor LibPtDomain

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem cf_addT (a b : Pt K) (j : Nat) : cf K ((polyR K).add a b).1 j = K.add (cf K a.1 j) (cf K b.1 j) := by
  show cf K (emb K (addP K a.1 b.1)).1 j = _
  rw [val_emb, cf_addP]

theorem cf_negT (a : Pt K) (j : Nat) : cf K ((polyR K).neg a).1 j = K.neg (cf K a.1 j) := by
  show cf K (emb K (mulC K (K.neg K.one) a.1)).1 j = _
  rw [val_emb, cf_mulC]; lib_ring

theorem cf_CmulT (c : R) (g : Pt K) (j : Nat) : cf K ((polyR K).mul (Cp K c) g).1 j = K.mul c (cf K g.1 j) := by
  show cf K (emb K (mulP K (emb K [c]).1 g.1)).1 j = _
  rw [val_emb, cf_mulP_congr K _ [c] g.1 g.1 (val_emb K _) (fun _ => rfl), LibCompLaws.cf_mulP_single]

theorem cf_XT0 (h : Pt K) : cf K ((polyR K).mul (Xp K) h).1 0 = K.zero := by
  rw [← emb_self K h, ← LibPolyCRingDemo.emb_cons0, val_emb]; rfl

theorem cf_XTs (h : Pt K) (j : Nat) : cf K ((polyR K).mul (Xp K) h).1 (j + 1) = cf K h.1 j := by
  rw [← emb_self K h, ← LibPolyCRingDemo.emb_cons0, val_emb]; show cf K h.1 j = cf K (emb K h.1).1 j
  rw [emb_self]

theorem cf_CT (c : R) (j : Nat) : cf K (Cp K c).1 j = cf K [c] j := val_emb K [c] j

/-- deg r < d. -/
def Small (d : Nat) (r : Pt K) : Prop := ∀ j, d ≤ j → cf K r.1 j = K.zero

/-- **Division by a monic polynomial (lists).** -/
theorem div_monic_list (g : Pt K) (d : Nat) (hg1 : cf K g.1 d = K.one) (hg0 : ∀ j, d < j → cf K g.1 j = K.zero) :
    ∀ l : List R, ∃ q r : Pt K, emb K l = (polyR K).add ((polyR K).mul q g) r ∧ Small K d r
  | [] => ⟨(polyR K).zero, (polyR K).zero, by show (polyR K).zero = _; lib_ring, fun _ _ => rfl⟩
  | c :: p => by
    cases div_monic_list g d hg1 hg0 p with
    | intro q' hq =>
      cases hq with
      | intro r' hr =>
        have e := hr.1
        have hs := hr.2
        refine ⟨(polyR K).add ((polyR K).mul (Xp K) q') (Cp K (cf K ((polyR K).add (Cp K c) ((polyR K).mul (Xp K) r')).1 d)),
          (polyR K).add ((polyR K).add (Cp K c) ((polyR K).mul (Xp K) r'))
            ((polyR K).neg ((polyR K).mul (Cp K (cf K ((polyR K).add (Cp K c) ((polyR K).mul (Xp K) r')).1 d)) g)), ?_, ?_⟩
        · rw [emb_cons, e]; lib_ring
        · intro j hj
          have hsj : ∀ j, d < j → cf K ((polyR K).add (Cp K c) ((polyR K).mul (Xp K) r')).1 j = K.zero := by
            intro j hj
            cases j with
            | zero => exact absurd hj (Nat.not_lt_zero _)
            | succ j =>
              rw [cf_addT, cf_XTs, cf_CT, hs j (Nat.le_of_lt_succ hj)]
              show K.add K.zero K.zero = K.zero; lib_ring
          rw [cf_addT, cf_negT, cf_CmulT]
          cases Nat.eq_or_lt_of_le hj with
          | inl he =>
            cases he
            rw [hg1]; lib_ring
          | inr hlt =>
            rw [hsj j hlt, hg0 j hlt]; lib_ring

/-- **Division by a monic polynomial.** -/
theorem div_monic (g : Pt K) (d : Nat) (hg1 : cf K g.1 d = K.one) (hg0 : ∀ j, d < j → cf K g.1 j = K.zero)
    (f : Pt K) : ∃ q r : Pt K, f = (polyR K).add ((polyR K).mul q g) r ∧ Small K d r := by
  rw [← emb_self K f]; exact div_monic_list K g d hg1 hg0 f.1

end LibPtDivMonic

#print axioms LibPtDivMonic.cf_addT
#print axioms LibPtDivMonic.cf_negT
#print axioms LibPtDivMonic.cf_CmulT
#print axioms LibPtDivMonic.cf_XT0
#print axioms LibPtDivMonic.cf_XTs
#print axioms LibPtDivMonic.cf_CT
#print axioms LibPtDivMonic.div_monic_list
#print axioms LibPtDivMonic.div_monic
