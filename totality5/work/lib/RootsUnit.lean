/-
  lib/RootsUnit.lean — T46 shared library (G1596): roots with unit differences over any commutative ring.

    DistU l        for every pair a before b in l, b − a is a unit
    allZ_of_rootsU |p| ≤ |l|, DistU l, p vanishes on l ⇒ every coefficient of p is 0
  (LibPoly.allZ_of_roots without "no zero divisors": only differences of roots need to be invertible.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Poly

namespace LibRootsUnit
open DetChain LibRing LibPoly

variable {R : Type} (K : CRing R)

/-- pairwise differences are units -/
def DistU : List R → Prop
  | [] => True
  | a :: l => (∀ b, b ∈ l → ∃ u, K.mul (sub K b a) u = K.one) ∧ DistU l

/-- **Roots with unit differences.** -/
theorem allZ_of_rootsU : ∀ (l p : List R), DistU K l → p.length ≤ l.length →
    (∀ x, x ∈ l → ev K p x = K.zero) → AllZ K p
  | [], p, _, hl, _ => by rw [le_zero_nil hl]; trivial
  | _ :: _, [], _, _, _ => trivial
  | a :: l, c :: p, hd, hl, hr => by
    have ha : ev K (c :: p) a = K.zero := hr a (List.Mem.head l)
    apply allZ_of_quot K a (c :: p) _ (by rw [remainder]; exact ha)
    apply allZ_of_rootsU l (divLin K a (c :: p)).1 hd.2
    · rw [len_quot']; exact Nat.le_of_succ_le_succ hl
    · intro b hb
      have e := factor K a b (c :: p) ha
      rw [hr b (List.Mem.tail a hb)] at e
      obtain ⟨u, hu⟩ := hd.1 b hb
      have e2 : ev K (divLin K a (c :: p)).1 b
          = K.mul u (K.mul (sub K b a) (ev K (divLin K a (c :: p)).1 b)) := by
        rw [show K.mul u (K.mul (sub K b a) (ev K (divLin K a (c :: p)).1 b))
            = K.mul (K.mul (sub K b a) u) (ev K (divLin K a (c :: p)).1 b) by
              generalize sub K b a = s; generalize ev K (divLin K a (c :: p)).1 b = q; lib_ring, hu]
        generalize ev K (divLin K a (c :: p)).1 b = q; lib_ring
      rw [e2, ← e]; lib_ring

end LibRootsUnit

#print axioms LibRootsUnit.allZ_of_rootsU
