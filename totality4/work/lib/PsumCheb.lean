/-
  lib/PsumCheb.lean — T46 shared library: Chebyshev's sum inequality for power sums.

    cheb_pt     a, b ≥ 0:  a^j b^k + a^k b^j ≤ a^(j+k) + b^(j+k)
    cheb_row    a, x_i ≥ 0:  a^j p_k + a^k p_j ≤ p_(j+k) + n a^(j+k)
    psum_cheb   x_i ≥ 0:  p_j · p_k ≤ n · p_(j+k)     (n = length)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumBasic

namespace LibPsumCheb
open DetChain LibRing LibNewton YMChain LibPascalLC LibChebPow

variable {R : Type} (K : CRing R) (O : ORing K)

theorem pw_add_ (a : R) (m : Nat) : ∀ n, pw K a (m + n) = K.mul (pw K a m) (pw K a n)
  | 0 => by show pw K a m = K.mul (pw K a m) K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K a (m + n)) a = K.mul (pw K a m) (K.mul (pw K a n) a)
    rw [pw_add_ a m n]; lib_ring

theorem sub_nn {u v : R} (h : O.le v u) : O.le K.zero (sub K u v) :=
  congr_le K O (show K.add v (K.neg v) = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ h (O.le_refl (K.neg v)))

theorem cheb_pt (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) (j k : Nat) :
    O.le (K.add (K.mul (pw K a j) (pw K b k)) (K.mul (pw K a k) (pw K b j)))
      (K.add (pw K a (j + k)) (pw K b (j + k))) := by
  rw [pw_add_ K a j k, pw_add_ K b j k]
  cases O.le_total a b with
  | inl hab =>
    have hd := O.mul_nonneg _ _ (sub_nn K O (pw_mono K O b a ha hab j)) (sub_nn K O (pw_mono K O b a ha hab k))
    exact congr_le K O (by lib_ring) (by lib_ring)
      (O.add_le_add _ _ _ _ hd (O.le_refl (K.add (K.mul (pw K a j) (pw K b k)) (K.mul (pw K a k) (pw K b j)))))
  | inr hba =>
    have hd := O.mul_nonneg _ _ (sub_nn K O (pw_mono K O a b hb hba j)) (sub_nn K O (pw_mono K O a b hb hba k))
    exact congr_le K O (by lib_ring) (by lib_ring)
      (O.add_le_add _ _ _ _ hd (O.le_refl (K.add (K.mul (pw K a j) (pw K b k)) (K.mul (pw K a k) (pw K b j)))))

theorem cheb_row (a : R) (ha : O.le K.zero a) (j k : Nat) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) →
    O.le (K.add (K.mul (pw K a j) (psum K l k)) (K.mul (pw K a k) (psum K l j)))
      (K.add (psum K l (j + k)) (K.mul (castN K l.length) (pw K a (j + k))))
  | [], _ => by
    show O.le (K.add (K.mul (pw K a j) K.zero) (K.mul (pw K a k) K.zero))
      (K.add K.zero (K.mul K.zero (pw K a (j + k))))
    exact congr_le K O (by lib_ring) (by lib_ring) (O.le_refl K.zero)
  | b :: l, hx => by
    have h1 := cheb_pt K O a b ha (hx b (List.Mem.head l)) j k
    have h2 := cheb_row a ha j k l (fun x hm => hx x (List.Mem.tail b hm))
    show O.le (K.add (K.mul (pw K a j) (K.add (pw K b k) (psum K l k))) (K.mul (pw K a k) (K.add (pw K b j) (psum K l j))))
      (K.add (K.add (pw K b (j + k)) (psum K l (j + k))) (K.mul (K.add K.one (castN K l.length)) (pw K a (j + k))))
    exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ h1 h2)

theorem psum_cheb (j k : Nat) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) →
    O.le (K.mul (psum K l j) (psum K l k)) (K.mul (castN K l.length) (psum K l (j + k)))
  | [], _ => by
    show O.le (K.mul K.zero K.zero) (K.mul K.zero K.zero)
    exact O.le_refl _
  | a :: l, hx => by
    have ha := hx a (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail a hm)
    have h1 := psum_cheb j k l hl
    have h2 := cheb_row K O a ha j k l hl
    show O.le (K.mul (K.add (pw K a j) (psum K l j)) (K.add (pw K a k) (psum K l k)))
      (K.mul (K.add K.one (castN K l.length)) (K.add (pw K a (j + k)) (psum K l (j + k))))
    have h3 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 h2) (O.le_refl (pw K a (j + k)))
    rw [pw_add_ K a j k] at h3 ⊢
    exact congr_le K O (by lib_ring) (by lib_ring) h3

end LibPsumCheb

#print axioms LibPsumCheb.pw_add_
#print axioms LibPsumCheb.cheb_pt
#print axioms LibPsumCheb.cheb_row
#print axioms LibPsumCheb.psum_cheb

#print axioms LibPsumCheb.sub_nn
