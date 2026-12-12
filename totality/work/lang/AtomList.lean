/-
  lang/AtomList — T49 (residue fields without extensions): **a greedy atom below u0 for a list of idempotents**. For a
  map g : E → E with every g(y) idempotent and a nonzero idempotent u0: v_[] = u0, v_(y::l) = v_l g(y) if that is
  nonzero, else v_l (1 − g(y)). Every v_l is a nonzero idempotent with v_l u0 = v_l and v_l g(y) ∈ {v_l, 0} for y ∈ l.
    grL, Spec, grL_spec
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import YMChain
import FiniteRecChain
import lib.RingTac

namespace AtomList

open FTAChain DetChain FiniteRecChain YMChain

variable {S : Type} [DecidableEq S] (E : CRing S) (g : S → S) (u0 : S)

def grL : List S → S
  | [] => u0
  | y :: l =>
    if E.mul (grL l) (g y) = E.zero then E.mul (grL l) (E.add E.one (E.neg (g y)))
    else E.mul (grL l) (g y)

abbrev Spec (l : List S) : Prop :=
  grL E g u0 l ≠ E.zero ∧ E.mul (grL E g u0 l) (grL E g u0 l) = grL E g u0 l ∧
    E.mul (grL E g u0 l) u0 = grL E g u0 l ∧
    ∀ y, memL y l → (E.mul (grL E g u0 l) (g y) = grL E g u0 l ∨ E.mul (grL E g u0 l) (g y) = E.zero)

/-- **The greedy atom.** -/
theorem grL_spec (hg : ∀ y, E.mul (g y) (g y) = g y) (hu0 : u0 ≠ E.zero) (huu : E.mul u0 u0 = u0) :
    ∀ l, Spec E g u0 l
  | [] => ⟨hu0, huu, huu, fun _ h => False.elim h⟩
  | y :: l => by
    match grL_spec hg hu0 huu l with
    | ⟨hv0, hvv, hvu, hat⟩ =>
      have hff := hg y
      by_cases hvf : E.mul (grL E g u0 l) (g y) = E.zero
      · have hgr : grL E g u0 (y :: l) = E.mul (grL E g u0 l) (E.add E.one (E.neg (g y))) := ite_pos' _ _ hvf
        have hgv : grL E g u0 (y :: l) = grL E g u0 l := by
          rw [hgr]
          calc E.mul (grL E g u0 l) (E.add E.one (E.neg (g y)))
              = E.add (grL E g u0 l) (E.neg (E.mul (grL E g u0 l) (g y))) := by lib_ring
            _ = E.add (grL E g u0 l) (E.neg E.zero) := by rw [hvf]
            _ = grL E g u0 l := by lib_ring
        refine ⟨by rw [hgv]; exact hv0, by rw [hgv]; exact hvv, by rw [hgv]; exact hvu, fun z hz => ?_⟩
        rw [hgv]
        match hz with
        | Or.inl e => rw [e]; exact Or.inr hvf
        | Or.inr hz' => exact hat z hz'
      · have hgr : grL E g u0 (y :: l) = E.mul (grL E g u0 l) (g y) := ite_neg' _ _ hvf
        refine ⟨by rw [hgr]; exact hvf, ?_, ?_, fun z hz => ?_⟩
        · rw [hgr]
          calc E.mul (E.mul (grL E g u0 l) (g y)) (E.mul (grL E g u0 l) (g y))
              = E.mul (E.mul (grL E g u0 l) (grL E g u0 l)) (E.mul (g y) (g y)) := by lib_ring
            _ = E.mul (grL E g u0 l) (g y) := by rw [hvv, hff]
        · rw [hgr]
          calc E.mul (E.mul (grL E g u0 l) (g y)) u0 = E.mul (E.mul (grL E g u0 l) u0) (g y) := by lib_ring
            _ = E.mul (grL E g u0 l) (g y) := by rw [hvu]
        · rw [hgr]
          match hz with
          | Or.inl e =>
            rw [e]
            left
            calc E.mul (E.mul (grL E g u0 l) (g y)) (g y) = E.mul (grL E g u0 l) (E.mul (g y) (g y)) := by lib_ring
              _ = E.mul (grL E g u0 l) (g y) := by rw [hff]
          | Or.inr hz' =>
            match hat z hz' with
            | Or.inl h1 =>
              left
              calc E.mul (E.mul (grL E g u0 l) (g y)) (g z) = E.mul (E.mul (grL E g u0 l) (g z)) (g y) := by lib_ring
                _ = E.mul (grL E g u0 l) (g y) := by rw [h1]
            | Or.inr h0 =>
              right
              calc E.mul (E.mul (grL E g u0 l) (g y)) (g z) = E.mul (E.mul (grL E g u0 l) (g z)) (g y) := by lib_ring
                _ = E.mul E.zero (g y) := by rw [h0]
                _ = E.zero := by lib_ring

end AtomList

#print axioms AtomList.grL
#print axioms AtomList.grL_spec
