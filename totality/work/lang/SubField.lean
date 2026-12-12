/-
  lang/SubField — T49 (residue fields without extensions): **the corner ring of a greedy atom has no zero divisors**.
  E a commutative ring with decidable equality, all of whose elements are listed, with y^(M+2) = y for every y; then
  g(y) = y^(M+1) is idempotent, and for the greedy atom u below u0 (lang/AtomList) the ring uE (lang/SubRing) has no
  zero divisors: for a ∈ uE nonzero, g(a) = u·g(a) ∈ {u, 0} and g(a) ≠ 0, so g(a) = u and ab = 0 ⇒ b = g(a)b = 0.
    gp, gp_idem, atom, atom_idem, atom_ne, nozd_sub
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SubRing
import lang.AtomList
import lang.TwistRing

namespace SubField

open FTAChain DetChain FiniteRecChain YMChain Frobenius AtomList

variable {S : Type} (E : CRing S) (M : Nat)

def gp (y : S) : S := pw E y (M + 1)

theorem gp_idem (hM : ∀ y, pw E y (M + 1 + 1) = y) (y : S) : E.mul (gp E M y) (gp E M y) = gp E M y := by
  unfold gp
  rw [← TwistRing.pw_add, show M + 1 + (M + 1) = M + (M + 1 + 1) by lib_nat, TwistRing.pw_add, hM]
  rfl

variable [DecidableEq S] (els : List S) (u0 : S)

def atom : S := grL E (gp E M) u0 els

theorem atom_spec (hM : ∀ y, pw E y (M + 1 + 1) = y) (hu0 : u0 ≠ E.zero) (huu : E.mul u0 u0 = u0) :
    Spec E (gp E M) u0 els :=
  grL_spec E (gp E M) u0 (gp_idem E M hM) hu0 huu els

theorem atom_idem (hM : ∀ y, pw E y (M + 1 + 1) = y) (hu0 : u0 ≠ E.zero) (huu : E.mul u0 u0 = u0) :
    E.mul (atom E M els u0) (atom E M els u0) = atom E M els u0 :=
  (atom_spec E M els u0 hM hu0 huu).2.1

/-- **uE has no zero divisors.** -/
theorem nozd_sub (hM : ∀ y, pw E y (M + 1 + 1) = y) (hall : ∀ y, memL y els) (hu0 : u0 ≠ E.zero)
    (huu : E.mul u0 u0 = u0) :
    NoZD (SubRing.sub E (atom E M els u0) (atom_idem E M els u0 hM hu0 huu)) := fun a b hab => by
  have hab' : E.mul a.1 b.1 = E.zero := congrArg Subtype.val hab
  have hat := (atom_spec E M els u0 hM hu0 huu).2.2.2 a.1 (hall a.1)
  by_cases ha : a.1 = E.zero
  · exact Or.inl (Subtype.ext ha)
  · right
    apply Subtype.ext
    show b.1 = E.zero
    have hug : E.mul (atom E M els u0) (gp E M a.1) = gp E M a.1 := by
      unfold gp
      show E.mul (atom E M els u0) (E.mul (pw E a.1 M) a.1) = E.mul (pw E a.1 M) a.1
      calc E.mul (atom E M els u0) (E.mul (pw E a.1 M) a.1) = E.mul (pw E a.1 M) (E.mul (atom E M els u0) a.1) := by lib_ring
        _ = E.mul (pw E a.1 M) a.1 := by rw [a.2]
    have hga : E.mul (gp E M a.1) a.1 = a.1 := hM a.1
    have hat2 : E.mul (atom E M els u0) (gp E M a.1) = atom E M els u0 ∨ E.mul (atom E M els u0) (gp E M a.1) = E.zero := hat
    rw [hug] at hat2
    rcases hat2 with h1 | h0
    · calc b.1 = E.mul (atom E M els u0) b.1 := b.2.symm
        _ = E.mul (gp E M a.1) b.1 := by rw [h1]
        _ = E.mul (pw E a.1 M) (E.mul a.1 b.1) := by
            unfold gp
            show E.mul (E.mul (pw E a.1 M) a.1) b.1 = _
            lib_ring
        _ = E.zero := by rw [hab']; lib_ring
    · exact absurd (calc a.1 = E.mul (gp E M a.1) a.1 := hga.symm
        _ = E.mul E.zero a.1 := by rw [h0]
        _ = E.zero := by lib_ring) ha

end SubField

#print axioms SubField.gp
#print axioms SubField.gp_idem
#print axioms SubField.atom
#print axioms SubField.atom_spec
#print axioms SubField.atom_idem
#print axioms SubField.nozd_sub
