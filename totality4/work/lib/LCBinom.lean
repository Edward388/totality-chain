/-
  lib/LCBinom.lean — T46 shared library (G1002–G1004): binomial rows are log-concave.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0:
    cv_lin_tail      (shifted coefficients of 1 + y t) ⋆ g = y · g
    es_rep           e_k(y, …, y) (n copies) = C(n,k) · y^k
    binom_row_lc     y > 0 ⇒ k ↦ C(n,k) y^k is log-concave, ≥ 0, nonzero exactly for k ≤ n
    binom_lc         C(n,k) C(n,k+2) ≤ C(n,k+1)²   (images in the ring)
    binom_ne_zero    k ≤ n ⇒ image of C(n,k) ≠ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Binom
import lib.LCSupport

namespace LibLCBinom
open DetChain LibRing LibNewton YMChain LibLCHeat LibLCGeom LibLCSupport

variable {R : Type} (K : CRing R) (O : ORing K)

theorem cv_lin_tail (y : R) (g : Nat → R) : ∀ k, cv K (fun i => lin K y (i + 1)) g k = K.mul y (g k)
  | 0 => rfl
  | k + 1 => by
    show K.add (K.mul y (g (k + 1))) (cv K (fun i => lin K y (i + 1 + 1)) g k) = K.mul y (g (k + 1))
    rw [cv_zero_l K k (fun i => lin K y (i + 1 + 1)) g (fun _ => rfl)]; lib_ring

def rep (y : R) : Nat → List R
  | 0 => []
  | n + 1 => y :: rep y n

theorem rep_length (y : R) : ∀ n, (rep y n).length = n
  | 0 => rfl
  | n + 1 => by show (rep y n).length + 1 = n + 1; rw [rep_length y n]

theorem rep_mem (y : R) : ∀ n z, z ∈ rep y n → z = y
  | 0, _, h => nomatch h
  | _ + 1, _, List.Mem.head _ => rfl
  | n + 1, z, List.Mem.tail _ h => rep_mem y n z h

theorem es_rep (y : R) : ∀ n k, es K (rep y n) k = K.mul (castN K (LibBinom.C n k)) (pw K y k)
  | 0, 0 => by show K.one = K.mul (K.add K.one K.zero) K.one; lib_ring
  | 0, 1 => by show K.zero = K.mul K.zero (K.mul K.one y); lib_ring
  | 0, _ + 2 => by show K.zero = K.mul K.zero (pw K y _); lib_ring
  | n + 1, 0 => by
    show K.mul K.one (es K (rep y n) 0) = K.mul (castN K 1) K.one
    rw [es_rep y n 0, LibBinom.C_zero_right]; show K.mul K.one (K.mul (castN K 1) K.one) = K.mul (castN K 1) K.one; lib_ring
  | n + 1, k + 1 => by
    show K.add (K.mul K.one (es K (rep y n) (k + 1))) (cv K (fun i => lin K y (i + 1)) (es K (rep y n)) k)
      = K.mul (castN K (LibBinom.C n k + LibBinom.C n (k + 1))) (K.mul (pw K y k) y)
    rw [cv_lin_tail K y, es_rep y n (k + 1), es_rep y n k, LibBinom.castN_add]
    show K.add (K.mul K.one (K.mul (castN K (LibBinom.C n (k + 1))) (K.mul (pw K y k) y)))
        (K.mul y (K.mul (castN K (LibBinom.C n k)) (pw K y k)))
      = K.mul (K.add (castN K (LibBinom.C n k)) (castN K (LibBinom.C n (k + 1)))) (K.mul (pw K y k) y)
    lib_ring

/-- **Binomial rows are log-concave**: for y > 0, k ↦ C(n,k) y^k. -/
theorem binom_row_lc (h10 : K.one ≠ K.zero) (y : R) (hy : Pos K O y) (n : Nat) :
    (∀ k, O.le K.zero (K.mul (castN K (LibBinom.C n k)) (pw K y k))) ∧
    (∀ k, k ≤ n → K.mul (castN K (LibBinom.C n k)) (pw K y k) ≠ K.zero) ∧
    (∀ k, n < k → K.mul (castN K (LibBinom.C n k)) (pw K y k) = K.zero) ∧
    ∀ k, O.le (K.mul (K.mul (castN K (LibBinom.C n k)) (pw K y k)) (K.mul (castN K (LibBinom.C n (k + 2))) (pw K y (k + 2))))
      (K.mul (K.mul (castN K (LibBinom.C n (k + 1))) (pw K y (k + 1))) (K.mul (castN K (LibBinom.C n (k + 1))) (pw K y (k + 1)))) := by
  have h := es_lc K O h10 (rep y n) (fun z hz => by rw [rep_mem y n z hz]; exact hy)
  rw [rep_length y n] at h
  refine ⟨fun k => ?_, fun k hk => ?_, fun k hk => ?_, fun k => ?_⟩
  · rw [← es_rep K y n k]; exact h.1 k
  · rw [← es_rep K y n k]; exact h.2.1 k hk
  · rw [← es_rep K y n k]; exact h.2.2.1 k hk
  · rw [← es_rep K y n k, ← es_rep K y n (k + 1), ← es_rep K y n (k + 2)]; exact h.2.2.2 k

theorem pw_one : ∀ k, pw K K.one k = K.one
  | 0 => rfl
  | k + 1 => by show K.mul (pw K K.one k) K.one = K.one; rw [pw_one k]; lib_ring

theorem one_pos (h10 : K.one ≠ K.zero) : Pos K O K.one := ⟨zero_le_one K O, h10⟩

/-- **Binomial coefficients are log-concave**: C(n,k) C(n,k+2) ≤ C(n,k+1)². -/
theorem binom_lc (h10 : K.one ≠ K.zero) (n k : Nat) :
    O.le (K.mul (castN K (LibBinom.C n k)) (castN K (LibBinom.C n (k + 2))))
      (K.mul (castN K (LibBinom.C n (k + 1))) (castN K (LibBinom.C n (k + 1)))) := by
  have h := (binom_row_lc K O h10 K.one (one_pos K O h10) n).2.2.2 k
  rw [pw_one K k, pw_one K (k + 1), pw_one K (k + 2)] at h
  rw [show K.mul (castN K (LibBinom.C n k)) (castN K (LibBinom.C n (k + 2)))
      = K.mul (K.mul (castN K (LibBinom.C n k)) K.one) (K.mul (castN K (LibBinom.C n (k + 2))) K.one) by lib_ring,
    show K.mul (castN K (LibBinom.C n (k + 1))) (castN K (LibBinom.C n (k + 1)))
      = K.mul (K.mul (castN K (LibBinom.C n (k + 1))) K.one) (K.mul (castN K (LibBinom.C n (k + 1))) K.one) by lib_ring]
  exact h

include O in
theorem binom_ne_zero (h10 : K.one ≠ K.zero) (n k : Nat) (hk : k ≤ n) : castN K (LibBinom.C n k) ≠ K.zero := by
  have h := (binom_row_lc K O h10 K.one (one_pos K O h10) n).2.1 k hk
  rw [pw_one K k, show K.mul (castN K (LibBinom.C n k)) K.one = castN K (LibBinom.C n k) by lib_ring] at h
  exact h

end LibLCBinom

#print axioms LibLCBinom.es_rep
#print axioms LibLCBinom.binom_row_lc
#print axioms LibLCBinom.binom_lc
#print axioms LibLCBinom.binom_ne_zero

#print axioms LibLCBinom.cv_lin_tail
#print axioms LibLCBinom.rep_length
#print axioms LibLCBinom.rep_mem
#print axioms LibLCBinom.pw_one
#print axioms LibLCBinom.one_pos
