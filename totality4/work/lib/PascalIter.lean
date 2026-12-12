/-
  lib/PascalIter.lean — T46 shared library (G1017–G1018): iterated Pascal steps.

  Ordered commutative ring (YMChain.ORing):
    psn            psn a 0 = a, psn a (n+1) = ps (psn a n)               ((1+t)^n · a)
    psn_pos_lc     a positive log-concave ⇒ every psn a n positive log-concave
    psn_col        a positive log-concave ⇒ (psn a n)_k (psn a (n+2))_k ≤ (psn a (n+1))_k²
    psn_binom      psn δ n k = C(n,k)  for δ k = C(0,k)
    psn_binom_col  C(n,k) C(n+2,k) ≤ C(n+1,k)² recovered from PascalLC.pascal_col
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PascalLC

namespace LibPascalIter
open DetChain LibRing YMChain LibPascalLC LibLCBinom

variable {R : Type} (K : CRing R) (O : ORing K)

def psn (a : Nat → R) : Nat → Nat → R
  | 0 => a
  | n + 1 => ps K (psn a n)

theorem psn_pos_lc (a : Nat → R) (hpos : ∀ k, Pos K O (a k))
    (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) :
    ∀ n, (∀ k, Pos K O (psn K a n k)) ∧
      ∀ k, O.le (K.mul (psn K a n k) (psn K a n (k + 2))) (K.mul (psn K a n (k + 1)) (psn K a n (k + 1)))
  | 0 => ⟨hpos, hla⟩
  | n + 1 => pascal_pos_lc K O (psn K a n) (psn_pos_lc a hpos hla n).1 (psn_pos_lc a hpos hla n).2

theorem psn_col (a : Nat → R) (hpos : ∀ k, Pos K O (a k))
    (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) (n k : Nat) :
    O.le (K.mul (psn K a n k) (psn K a (n + 2) k)) (K.mul (psn K a (n + 1) k) (psn K a (n + 1) k)) :=
  pascal_col K O (psn K a n) (fun j => ((psn_pos_lc K O a hpos hla n).1 j).1) (psn_pos_lc K O a hpos hla n).2 k

theorem psn_binom : ∀ n k, psn K (fun k => castN K (LibBinom.C 0 k)) n k = castN K (LibBinom.C n k)
  | 0, _ => rfl
  | n + 1, 0 => by
    show psn K (fun k => castN K (LibBinom.C 0 k)) n 0 = castN K (LibBinom.C (n + 1) 0)
    rw [psn_binom n 0, LibBinom.C_zero_right, LibBinom.C_zero_right]
  | n + 1, k + 1 => by
    show K.add (psn K (fun k => castN K (LibBinom.C 0 k)) n k) (psn K (fun k => castN K (LibBinom.C 0 k)) n (k + 1))
      = castN K (LibBinom.C n k + LibBinom.C n (k + 1))
    rw [psn_binom n k, psn_binom n (k + 1), LibBinom.castN_add]

theorem psn_binom_col (h10 : K.one ≠ K.zero) (n k : Nat) :
    O.le (K.mul (castN K (LibBinom.C n k)) (castN K (LibBinom.C (n + 2) k)))
      (K.mul (castN K (LibBinom.C (n + 1) k)) (castN K (LibBinom.C (n + 1) k))) := by
  have row := binom_row_lc K O h10 K.one (one_pos K O h10) n
  have nn : ∀ j, O.le K.zero (castN K (LibBinom.C n j)) := fun j => by
    have h := row.1 j
    rw [pw_one K j, show K.mul (castN K (LibBinom.C n j)) K.one = castN K (LibBinom.C n j) by lib_ring] at h
    exact h
  have nn' : ∀ j, O.le K.zero (psn K (fun k => castN K (LibBinom.C 0 k)) n j) := fun j => by
    rw [psn_binom K n j]; exact nn j
  have hl' : ∀ j, O.le (K.mul (psn K (fun k => castN K (LibBinom.C 0 k)) n j) (psn K (fun k => castN K (LibBinom.C 0 k)) n (j + 2)))
      (K.mul (psn K (fun k => castN K (LibBinom.C 0 k)) n (j + 1)) (psn K (fun k => castN K (LibBinom.C 0 k)) n (j + 1))) := fun j => by
    rw [psn_binom K n j, psn_binom K n (j + 1), psn_binom K n (j + 2)]; exact binom_lc K O h10 n j
  have h := pascal_col K O (psn K (fun k => castN K (LibBinom.C 0 k)) n) nn' hl' k
  rw [← psn_binom K n k, ← psn_binom K (n + 2) k, ← psn_binom K (n + 1) k]
  exact h

end LibPascalIter

#print axioms LibPascalIter.psn_pos_lc
#print axioms LibPascalIter.psn_col
#print axioms LibPascalIter.psn_binom
#print axioms LibPascalIter.psn_binom_col
