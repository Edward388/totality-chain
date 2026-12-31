/-
  lib/SymMinBound.lean — T46 shared library: bounds by the smallest entry.

    rep_LeL      0 ≤ m ≤ x_i ⇒ LeL (m, …, m) x
    esym_min     0 ≤ m ≤ x_i:  C(n,k) m^k ≤ e_k
    hh_min       0 ≤ m ≤ x_i, n = r + 1:  C(r+k, k) m^k ≤ h_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymMaxBound

namespace LibSymMinBound
open DetChain LibRing LibNewton YMChain LibSymMono LibHDual LibBinom

variable {R : Type} (K : CRing R) (O : ORing K)

theorem rep_LeL (m : R) (hm : O.le K.zero m) : ∀ l : List R, (∀ x, List.Mem x l → O.le m x) → LeL K O (List.replicate l.length m) l
  | [], _ => trivial
  | a :: l, h => ⟨hm, h a (List.Mem.head l), rep_LeL m hm l (fun x hx => h x (List.Mem.tail a hx))⟩

theorem esym_min (m : R) (hm : O.le K.zero m) (l : List R) (h : ∀ x, List.Mem x l → O.le m x) (k : Nat) :
    O.le (K.mul (castN K (C l.length k)) (pw K m k)) (esym K l k) := by
  rw [← LibEsymRep.esym_rep]; exact esym_mono K O _ l (rep_LeL K O m hm l h) k

theorem hh_min (m : R) (hm : O.le K.zero m) (l : List R) (r : Nat) (hl : l.length = r + 1) (h : ∀ x, List.Mem x l → O.le m x) (k : Nat) :
    O.le (K.mul (castN K (C (r + k) k)) (pw K m k)) (hh K l k) := by
  rw [← LibHHRep.hh_rep, ← hl]; exact hh_mono2 K O _ l (rep_LeL K O m hm l h) k

end LibSymMinBound

#print axioms LibSymMinBound.esym_min
#print axioms LibSymMinBound.hh_min

#print axioms LibSymMinBound.rep_LeL
