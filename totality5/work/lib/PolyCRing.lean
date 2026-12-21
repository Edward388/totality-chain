/-
  lib/PolyCRing.lean — T46 shared library: the polynomial ring R[x] over a commutative ring R with decidable
  equality, as a DetChain.CRing on normal forms (lib/PolyNorm), so that lib_ring proves polynomial
  identities. (General version of agent2's bsd/PolyRing, which is for ℚ[t] only.)
    Pt K          lists in normal form
    emb K a       the normal form of a list, as an element of Pt K
    polyR K       the commutative ring structure
    emb_add, emb_mul, emb_neg, emb_zero, emb_one     emb is additive and multiplicative
    emb_eq_iff    emb a = emb b  ↔  CEq a b
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyNorm
import lib.CfRing
import lib.CompLaws

namespace LibPolyCRing
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyNorm

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- Lists in normal form. -/
def Pt : Type := { a : List R // trim K a = a }

/-- The normal form of a list. -/
def emb (a : List R) : Pt K := ⟨trim K a, trim_idem K a⟩

theorem emb_ext (a b : List R) (h : CEq K a b) : emb K a = emb K b := Subtype.ext (trim_ceq K a b h)

theorem val_emb (a : List R) (j : Nat) : cf K (emb K a).1 j = cf K a j := cf_trim K a j

/-- **The polynomial ring.** -/
def polyR : CRing (Pt K) where
  add a b := emb K (addP K a.1 b.1)
  mul a b := emb K (mulP K a.1 b.1)
  neg a := emb K (mulC K (K.neg K.one) a.1)
  zero := ⟨[], rfl⟩
  one := emb K [K.one]
  add_assoc a b c := emb_ext K _ _ (fun j => by
    rw [cf_addP, val_emb, cf_addP, cf_addP, val_emb, cf_addP]; lib_ring)
  add_comm a b := emb_ext K _ _ (fun j => by rw [cf_addP, cf_addP]; lib_ring)
  zero_add a := Subtype.ext a.2
  add_neg a := Subtype.ext (trim_zero K _ (fun j => by
    rw [cf_addP, val_emb, cf_mulC]; show K.add _ _ = K.zero; lib_ring))
  mul_assoc a b c := emb_ext K _ _ (fun j => by
    rw [cf_mulP_congr K _ (mulP K a.1 b.1) c.1 c.1 (val_emb K _) (fun _ => rfl),
      cf_mulP_assoc, cf_mulP_congr K a.1 a.1 _ (mulP K b.1 c.1) (fun _ => rfl) (val_emb K _)])
  mul_comm a b := emb_ext K _ _ (fun j => LibResMulFirstAll.cf_mulP_comm K a.1 b.1 j)
  one_mul a := Subtype.ext ((trim_ceq K _ _ (fun j => by
    rw [cf_mulP_congr K _ [K.one] a.1 a.1 (val_emb K _) (fun _ => rfl), LibResMulFirstAll.cf_one_mul])).trans a.2)
  distrib a b c := emb_ext K _ _ (fun j => by
    rw [cf_mulP_congr K a.1 a.1 _ (addP K b.1 c.1) (fun _ => rfl) (val_emb K _), cf_mulP_addP_r, cf_addP, val_emb, val_emb])

theorem emb_add (a b : List R) : emb K (addP K a b) = (polyR K).add (emb K a) (emb K b) :=
  emb_ext K _ _ (fun j => by rw [cf_addP, cf_addP, val_emb, val_emb])

theorem emb_mul (a b : List R) : emb K (mulP K a b) = (polyR K).mul (emb K a) (emb K b) :=
  emb_ext K _ _ (fun j => (cf_mulP_congr K a _ b _ (fun i => (val_emb K a i).symm) (fun i => (val_emb K b i).symm) j))

theorem emb_neg (a : List R) : emb K (mulC K (K.neg K.one) a) = (polyR K).neg (emb K a) :=
  emb_ext K _ _ (fun j => by rw [cf_mulC, cf_mulC, val_emb])

theorem emb_mulC (c : R) (a : List R) : emb K (mulC K c a) = (polyR K).mul (emb K [c]) (emb K a) :=
  emb_ext K _ _ (fun j => by
    rw [cf_mulC, cf_mulP_congr K _ [c] _ a (val_emb K _) (val_emb K _), LibCompLaws.cf_mulP_single])

theorem emb_zero : emb K ([] : List R) = (polyR K).zero := rfl

theorem emb_one : emb K [K.one] = (polyR K).one := rfl

/-- **emb a = emb b ↔ CEq a b.** -/
theorem emb_eq_iff (a b : List R) : emb K a = emb K b ↔ CEq K a b :=
  ⟨fun h j => by rw [← val_emb K a j, ← val_emb K b j, h], emb_ext K a b⟩

end LibPolyCRing

#print axioms LibPolyCRing.emb_ext
#print axioms LibPolyCRing.val_emb
#print axioms LibPolyCRing.polyR
#print axioms LibPolyCRing.emb_add
#print axioms LibPolyCRing.emb_mul
#print axioms LibPolyCRing.emb_neg
#print axioms LibPolyCRing.emb_mulC
#print axioms LibPolyCRing.emb_zero
#print axioms LibPolyCRing.emb_one
#print axioms LibPolyCRing.emb_eq_iff
