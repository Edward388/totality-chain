/-
  lang/IndGlue — T51 / G4 (b1) at all n, (pp2) step (h4) glue: **divisibility of T + X by p as an equation in ℤ/p**:
    glue    md j (T + X) = 0  ↔  mk X = −mk T   in ℤ/(j + 1)
  so the count #{(s, t) : p | T + su + tv} becomes the linear count of lang/LinCountAll with c = −T.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.PrimeOneModQ

namespace IndGlue

open FTAChain ZMod DetChain

theorem glue (j T X : Nat) : md j (T + X) = 0 ↔ mk j X = (ring j).neg (mk j T) := by
  constructor
  · intro h
    have e : (ring j).add (mk j X) (mk j T) = (ring j).zero := by
      rw [PrimeOneModQ.mk_add]
      apply Subtype.ext
      show md j (X + T) = md j 0
      exact (congrArg (md j) (nadd_comm X T)).trans h
    exact neg_unique (ring j) _ _ e
  · intro h
    have e : mk j (T + X) = (ring j).zero := by
      rw [← PrimeOneModQ.mk_add, h]
      exact (ring j).add_neg (mk j T)
    exact congrArg Subtype.val e

end IndGlue

#print axioms IndGlue.glue
