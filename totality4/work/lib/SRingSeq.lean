/-
  lib/SRingSeq.lean — T46 shared library: constructions of commutative rings up to equivalence (lib/CReal's SRing).
    seqSR S        sequences in S with componentwise operations and componentwise equivalence
    subSR S P      the elements satisfying P, when P is closed under the operations and respects the equivalence
  With lib/WittSR this gives W of a ring of compatible sequences, e.g. A_inf = W(O-flat) once O/l is given as an SRing
  and the tilt condition is shown to be closed under the operations.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CReal

namespace LibSRingSeq
open LibCReal

variable {T : Type} (S : SRing T)

/-- **Sequences with componentwise operations.** -/
def seqSR : SRing (Nat → T) where
  eqv a b := ∀ n, S.eqv (a n) (b n)
  add a b n := S.add (a n) (b n)
  mul a b n := S.mul (a n) (b n)
  neg a n := S.neg (a n)
  zero _ := S.zero
  one _ := S.one
  refl _ _ := S.refl _
  symm h n := S.symm (h n)
  trans h1 h2 n := S.trans (h1 n) (h2 n)
  add_congr h1 h2 n := S.add_congr (h1 n) (h2 n)
  mul_congr h1 h2 n := S.mul_congr (h1 n) (h2 n)
  neg_congr h n := S.neg_congr (h n)
  add_assoc _ _ _ _ := S.add_assoc _ _ _
  add_comm _ _ _ := S.add_comm _ _
  zero_add _ _ := S.zero_add _
  add_neg _ _ := S.add_neg _
  mul_assoc _ _ _ _ := S.mul_assoc _ _ _
  mul_comm _ _ _ := S.mul_comm _ _
  one_mul _ _ := S.one_mul _
  distrib _ _ _ _ := S.distrib _ _ _

/-- A predicate closed under the operations. -/
structure Closed (P : T → Prop) : Prop where
  add : ∀ a b, P a → P b → P (S.add a b)
  mul : ∀ a b, P a → P b → P (S.mul a b)
  neg : ∀ a, P a → P (S.neg a)
  zero : P S.zero
  one : P S.one

/-- **The elements satisfying a closed predicate.** -/
def subSR (P : T → Prop) (h : Closed S P) : SRing { a : T // P a } where
  eqv a b := S.eqv a.1 b.1
  add a b := ⟨S.add a.1 b.1, h.add _ _ a.2 b.2⟩
  mul a b := ⟨S.mul a.1 b.1, h.mul _ _ a.2 b.2⟩
  neg a := ⟨S.neg a.1, h.neg _ a.2⟩
  zero := ⟨S.zero, h.zero⟩
  one := ⟨S.one, h.one⟩
  refl _ := S.refl _
  symm h := S.symm h
  trans h1 h2 := S.trans h1 h2
  add_congr h1 h2 := S.add_congr h1 h2
  mul_congr h1 h2 := S.mul_congr h1 h2
  neg_congr h := S.neg_congr h
  add_assoc _ _ _ := S.add_assoc _ _ _
  add_comm _ _ := S.add_comm _ _
  zero_add _ := S.zero_add _
  add_neg _ := S.add_neg _
  mul_assoc _ _ _ := S.mul_assoc _ _ _
  mul_comm _ _ := S.mul_comm _ _
  one_mul _ := S.one_mul _
  distrib _ _ _ := S.distrib _ _ _

/-- Componentwise closure: if every component lies in a closed predicate, so does the sequence. -/
theorem seq_closed (P : T → Prop) (h : Closed S P) : Closed (seqSR S) (fun a => ∀ n, P (a n)) where
  add _ _ ha hb n := h.add _ _ (ha n) (hb n)
  mul _ _ ha hb n := h.mul _ _ (ha n) (hb n)
  neg _ ha n := h.neg _ (ha n)
  zero _ := h.zero
  one _ := h.one

end LibSRingSeq

#print axioms LibSRingSeq.seqSR
#print axioms LibSRingSeq.subSR
#print axioms LibSRingSeq.seq_closed
