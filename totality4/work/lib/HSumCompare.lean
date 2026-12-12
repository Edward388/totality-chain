/-
  lib/HSumCompare.lean — T46 shared library: comparisons of partial sums Σ_{k ≤ N} of e_k, h_k and p_1^k
  (nonnegative entries).

    geoTo c N       Σ_{k ≤ N} c^k
    hsumTo_sub      S ⊑ l:  Σ_{k≤N} h_k(S) ≤ Σ_{k≤N} h_k(l)
    hsumTo_le_geo   Σ_{k≤N} h_k ≤ Σ_{k≤N} p_1^k
    esumTo_le_hsum  Σ_{k≤N} e_k ≤ Σ_{k≤N} h_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HSumBound
import lib.EsymSublist
import lib.EsymSumProd
import lib.HHPow

namespace LibHSumCompare
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual LibHHIneq LibHSumBound LibEsymSumProd

variable {R : Type} (K : CRing R) (O : ORing K)

def geoTo (c : R) : Nat → R
  | 0 => K.one
  | N + 1 => K.add (geoTo c N) (pw K c (N + 1))

/-- termwise comparison of partial sums -/
theorem sum_le (f g : Nat → R) (h : ∀ k, O.le (f k) (g k)) (F G : Nat → R)
    (hF0 : F 0 = f 0) (hG0 : G 0 = g 0) (hF : ∀ N, F (N + 1) = K.add (F N) (f (N + 1)))
    (hG : ∀ N, G (N + 1) = K.add (G N) (g (N + 1))) : ∀ N, O.le (F N) (G N)
  | 0 => by rw [hF0, hG0]; exact h 0
  | N + 1 => by rw [hF N, hG N]; exact O.add_le_add _ _ _ _ (sum_le f g h F G hF0 hG0 hF hG N) (h (N + 1))

theorem hsumTo_sub {S l : List R} (hS : List.Sublist S l) (hx : ∀ x, List.Mem x l → O.le K.zero x) (N : Nat) :
    O.le (hsumTo K S N) (hsumTo K l N) :=
  sum_le K O (hh K S) (hh K l) (LibEsymSublist.hh_sub K O hS hx) (hsumTo K S) (hsumTo K l) rfl rfl (fun _ => rfl) (fun _ => rfl) N

theorem hsumTo_le_geo (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (N : Nat) :
    O.le (hsumTo K l N) (geoTo K (esym K l 1) N) :=
  sum_le K O (hh K l) (fun k => pw K (esym K l 1) k)
    (fun k => LibHHPow.hh_pow K O l hx k) (hsumTo K l) (geoTo K (esym K l 1))
    rfl rfl (fun _ => rfl) (fun _ => rfl) N

theorem esumTo_le_hsum (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (N : Nat) :
    O.le (esumTo K l N) (hsumTo K l N) :=
  sum_le K O (esym K l) (hh K l) (esym_le_hh K O l hx) (esumTo K l) (hsumTo K l) rfl rfl (fun _ => rfl) (fun _ => rfl) N

end LibHSumCompare

#print axioms LibHSumCompare.sum_le
#print axioms LibHSumCompare.hsumTo_sub
#print axioms LibHSumCompare.hsumTo_le_geo
#print axioms LibHSumCompare.esumTo_le_hsum
