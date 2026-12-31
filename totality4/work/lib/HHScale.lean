/-
  lib/HHScale.lean — T46 shared library: scaling of complete homogeneous sums.

    hh_smul    h_k(c·x) = c^k h_k(x)                    (LibNewtonLast.smul)
    esym_neg   e_k(−x) = (−1)^k e_k(x),  hh_neg  h_k(−x) = (−1)^k h_k(x)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHBridge
import lib.EsymRev

namespace LibHHScale
open DetChain LibRing LibNewton LibHDual LibNewtonLast LibEsymRev

variable {R : Type} (K : CRing R)

theorem hstep_smul (c a : R) (g g' : Nat → R) (hg : ∀ k, g' k = K.mul (pw K c k) (g k)) :
    ∀ k, hstep K (K.mul c a) g' k = K.mul (pw K c k) (hstep K a g k)
  | 0 => by show g' 0 = K.mul K.one (g 0); rw [hg]; show K.mul K.one (g 0) = _; rfl
  | k + 1 => by
    show K.add (g' (k + 1)) (K.mul (K.mul c a) (hstep K (K.mul c a) g' k)) = K.mul (K.mul (pw K c k) c) (K.add (g (k + 1)) (K.mul a (hstep K a g k)))
    rw [hg, hstep_smul c a g g' hg k]
    show K.add (K.mul (K.mul (pw K c k) c) (g (k + 1))) _ = _
    lib_ring

/-- **h_k(c·x) = c^k h_k(x).** -/
theorem hh_smul (c : R) : ∀ (l : List R) (k : Nat), hh K (smul K c l) k = K.mul (pw K c k) (hh K l k)
  | [], 0 => by show K.one = K.mul K.one K.one; lib_ring
  | [], k + 1 => by show K.zero = K.mul _ K.zero; lib_ring
  | a :: l, k => hstep_smul K c a (hh K l) (hh K (smul K c l)) (hh_smul c l) k

theorem esym_neg (l : List R) (k : Nat) : esym K (smul K (K.neg K.one) l) k = K.mul (sg K k) (esym K l k) :=
  esym_smul K (K.neg K.one) l k

theorem hh_neg (l : List R) (k : Nat) : hh K (smul K (K.neg K.one) l) k = K.mul (sg K k) (hh K l k) :=
  hh_smul K (K.neg K.one) l k

end LibHHScale

#print axioms LibHHScale.hh_smul
#print axioms LibHHScale.hh_neg

#print axioms LibHHScale.hstep_smul
#print axioms LibHHScale.esym_neg
