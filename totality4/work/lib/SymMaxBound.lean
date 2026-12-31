/-
  lib/SymMaxBound.lean — T46 shared library: bounds by the largest entry.

    LeL_rep      0 ≤ x_i ≤ M ⇒ LeL x (M, …, M)
    esym_max     0 ≤ x_i ≤ M:  e_k ≤ C(n,k) M^k
    hh_max       0 ≤ x_i ≤ M, n = m + 1:  h_k ≤ C(m+k, k) M^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymMono
import lib.HHRep

namespace LibSymMaxBound
open DetChain LibRing LibNewton YMChain LibSymMono LibHDual LibBinom

variable {R : Type} (K : CRing R) (O : ORing K)

theorem LeL_rep (M : R) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x ∧ O.le x M) → LeL K O l (List.replicate l.length M)
  | [], _ => trivial
  | a :: l, h => ⟨(h a (List.Mem.head l)).1, (h a (List.Mem.head l)).2, LeL_rep M l (fun x hm => h x (List.Mem.tail a hm))⟩

theorem esym_max (M : R) (l : List R) (h : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x M) (k : Nat) :
    O.le (esym K l k) (K.mul (castN K (C l.length k)) (pw K M k)) := by
  rw [← LibEsymRep.esym_rep]; exact esym_mono K O l _ (LeL_rep K O M l h) k

theorem hh_max (M : R) (l : List R) (m : Nat) (hl : l.length = m + 1) (h : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x M) (k : Nat) :
    O.le (hh K l k) (K.mul (castN K (C (m + k) k)) (pw K M k)) := by
  rw [← LibHHRep.hh_rep, ← hl]; exact hh_mono2 K O l _ (LeL_rep K O M l h) k

end LibSymMaxBound

#print axioms LibSymMaxBound.esym_max
#print axioms LibSymMaxBound.hh_max

#print axioms LibSymMaxBound.LeL_rep
