/-
  lang/PtsDist — T49 (O3') (i'): **the points z^n, …, z^1 have pairwise unit differences** once every difference
  z^b − z^a (a < b ≤ n) is a unit (in ℤ/p^k: red(z) of order ℓ and UnitPk).
    pts        [z^n, …, z^1]
    mem_pts    s ∈ pts n ⇒ s = z^a with 1 ≤ a ≤ n
    udist_pts  UDist (pts n)       (UnitRoots.UDist: later minus earlier is a unit)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.UnitRoots

namespace PtsDist

open Frobenius YMChain UnitRoots

variable {S : Type} (E : DetChain.CRing S) (z : S)

def pts : Nat → List S
  | 0 => []
  | n + 1 => pw E z (n + 1) :: pts n

theorem len_pts : ∀ n, (pts E z n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_pts n)

theorem mem_pts : ∀ n s, memL s (pts E z n) → ∃ a, 1 ≤ a ∧ a ≤ n ∧ s = pw E z a
  | 0, _, h => h.elim
  | n + 1, s, h => by
    cases h with
    | inl h => exact ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), Nat.le_refl _, h⟩
    | inr h =>
      obtain ⟨a, h1, h2, h3⟩ := mem_pts n s h
      exact ⟨a, h1, Nat.le_trans h2 (Nat.le_succ n), h3⟩

theorem udist_pts (hU : ∀ a b, 1 ≤ a → a < b → ∃ w, E.mul (E.add (pw E z a) (E.neg (pw E z b))) w = E.one) :
    ∀ n, UDist E (pts E z n)
  | 0 => trivial
  | n + 1 => by
    refine ⟨fun s hs => ?_, udist_pts hU n⟩
    obtain ⟨a, h1, h2, h3⟩ := mem_pts E z n s hs
    rw [h3]
    exact hU a (n + 1) h1 (Nat.lt_succ_of_le h2)

end PtsDist

#print axioms PtsDist.len_pts
#print axioms PtsDist.mem_pts
#print axioms PtsDist.udist_pts
