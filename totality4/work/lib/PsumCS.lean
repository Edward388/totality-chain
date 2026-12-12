/-
  lib/PsumCS.lean — T46 shared library: Cauchy–Schwarz for power sums (no sign conditions).

    sq_nn_     0 ≤ t²
    cs_pt      2 a^(j+k) b^(j+k) ≤ a^(2j) b^(2k) + a^(2k) b^(2j)
    cs_row     2 a^(j+k) p_(j+k) ≤ a^(2j) p_(2k) + a^(2k) p_(2j)
    psum_cs    p_(j+k)² ≤ p_(2j) · p_(2k)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumCheb

namespace LibPsumCS
open DetChain LibRing LibNewton YMChain LibPascalLC LibPsumCheb

variable {R : Type} (K : CRing R) (O : ORing K)

theorem sq_nn_ (t : R) : O.le K.zero (K.mul t t) := by
  cases O.le_total K.zero t with
  | inl h => exact O.mul_nonneg _ _ h h
  | inr h =>
    have h' : O.le K.zero (K.neg t) :=
      congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ h (O.le_refl (K.neg t)))
    exact congr_le K O rfl (by lib_ring) (O.mul_nonneg _ _ h' h')

theorem cs_pt (a b : R) (j k : Nat) :
    O.le (K.add (K.mul (pw K a (j + k)) (pw K b (j + k))) (K.mul (pw K a (j + k)) (pw K b (j + k))))
      (K.add (K.mul (pw K a (j + j)) (pw K b (k + k))) (K.mul (pw K a (k + k)) (pw K b (j + j)))) := by
  rw [pw_add_ K a j k, pw_add_ K b j k, pw_add_ K a j j, pw_add_ K b j j, pw_add_ K a k k, pw_add_ K b k k]
  have h := sq_nn_ K O (sub K (K.mul (pw K a j) (pw K b k)) (K.mul (pw K a k) (pw K b j)))
  have h2 := O.add_le_add _ _ _ _ h
    (O.le_refl (K.add (K.mul (K.mul (pw K a j) (pw K a k)) (K.mul (pw K b j) (pw K b k)))
      (K.mul (K.mul (pw K a j) (pw K a k)) (K.mul (pw K b j) (pw K b k)))))
  exact congr_le K O (by lib_ring) (by lib_ring) h2

theorem cs_row (a : R) (j k : Nat) : ∀ l : List R,
    O.le (K.add (K.mul (pw K a (j + k)) (psum K l (j + k))) (K.mul (pw K a (j + k)) (psum K l (j + k))))
      (K.add (K.mul (pw K a (j + j)) (psum K l (k + k))) (K.mul (pw K a (k + k)) (psum K l (j + j))))
  | [] => by
    show O.le (K.add (K.mul (pw K a (j + k)) K.zero) (K.mul (pw K a (j + k)) K.zero))
      (K.add (K.mul (pw K a (j + j)) K.zero) (K.mul (pw K a (k + k)) K.zero))
    exact congr_le K O (by lib_ring) (by lib_ring) (O.le_refl K.zero)
  | b :: l => by
    have h1 := cs_pt K O a b j k
    have h2 := cs_row a j k l
    show O.le (K.add (K.mul (pw K a (j + k)) (K.add (pw K b (j + k)) (psum K l (j + k))))
        (K.mul (pw K a (j + k)) (K.add (pw K b (j + k)) (psum K l (j + k)))))
      (K.add (K.mul (pw K a (j + j)) (K.add (pw K b (k + k)) (psum K l (k + k))))
        (K.mul (pw K a (k + k)) (K.add (pw K b (j + j)) (psum K l (j + j)))))
    exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ h1 h2)

theorem psum_cs (j k : Nat) : ∀ l : List R,
    O.le (K.mul (psum K l (j + k)) (psum K l (j + k))) (K.mul (psum K l (j + j)) (psum K l (k + k)))
  | [] => by
    show O.le (K.mul K.zero K.zero) (K.mul K.zero K.zero)
    exact O.le_refl _
  | a :: l => by
    have h1 := psum_cs j k l
    have h2 := cs_row K O a j k l
    have h3 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 h2)
      (O.le_refl (K.mul (pw K a (j + k)) (pw K a (j + k))))
    show O.le (K.mul (K.add (pw K a (j + k)) (psum K l (j + k))) (K.add (pw K a (j + k)) (psum K l (j + k))))
      (K.mul (K.add (pw K a (j + j)) (psum K l (j + j))) (K.add (pw K a (k + k)) (psum K l (k + k))))
    rw [pw_add_ K a j k, pw_add_ K a j j, pw_add_ K a k k] at h3 ⊢
    exact congr_le K O (by lib_ring) (by lib_ring) h3

end LibPsumCS

#print axioms LibPsumCS.sq_nn_
#print axioms LibPsumCS.cs_pt
#print axioms LibPsumCS.cs_row
#print axioms LibPsumCS.psum_cs
