/-
  lib/EsymMarkov.lean — T46 shared library: Markov-type lower bounds for e_k and h_k through a sublist.

    esym_markov   S ⊑ l, entries of l ≥ 0, t ≤ x on S (t ≥ 0):  C(|S|, k) t^k ≤ e_k(l)
    hh_markov     the same with |S| = r + 1:  C(r + k, k) t^k ≤ h_k(l)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSublist
import lib.SymMinBound

namespace LibEsymMarkov
open DetChain LibRing LibNewton YMChain LibHDual LibBinom

variable {R : Type} (K : CRing R) (O : ORing K)

theorem esym_markov (t : R) (ht : O.le K.zero t) (k : Nat) {S l : List R} (hS : List.Sublist S l)
    (hl : ∀ x, List.Mem x l → O.le K.zero x) (h : ∀ x, List.Mem x S → O.le t x) :
    O.le (K.mul (castN K (C S.length k)) (pw K t k)) (esym K l k) :=
  O.le_trans _ _ _ (LibSymMinBound.esym_min K O t ht S h k) (LibEsymSublist.esym_sub K O hS hl k)

theorem hh_markov (t : R) (ht : O.le K.zero t) (k r : Nat) {S l : List R} (hS : List.Sublist S l)
    (hr : S.length = r + 1) (hl : ∀ x, List.Mem x l → O.le K.zero x) (h : ∀ x, List.Mem x S → O.le t x) :
    O.le (K.mul (castN K (C (r + k) k)) (pw K t k)) (hh K l k) :=
  O.le_trans _ _ _ (LibSymMinBound.hh_min K O t ht S r hr h k) (LibEsymSublist.hh_sub K O hS hl k)

end LibEsymMarkov

#print axioms LibEsymMarkov.esym_markov
#print axioms LibEsymMarkov.hh_markov
