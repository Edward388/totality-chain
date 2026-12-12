/-
  lib/PsumLSM.lean — T46 shared library: log-supermodularity of power sums in the exponent.

    lsm_pt     a, b ≥ 0:  a^(i+j) b^(i+k) + a^(i+k) b^(i+j) ≤ a^i b^(i+j+k) + a^(i+j+k) b^i
    lsm_row    the same summed over b in a list
    psum_lsm   x_i ≥ 0:  p_(i+j) · p_(i+k) ≤ p_i · p_(i+j+k)
               (i = 0 is Chebyshev's sum inequality, j = k gives log-convexity p_(i+j)² ≤ p_i p_(i+2j))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumCheb

namespace LibPsumLSM
open DetChain LibRing LibNewton YMChain LibPascalLC LibChebPow LibPsumCheb

variable {R : Type} (K : CRing R) (O : ORing K)

theorem lsm_pt (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) (i j k : Nat) :
    O.le (K.add (K.mul (pw K a (i + j)) (pw K b (i + k))) (K.mul (pw K a (i + k)) (pw K b (i + j))))
      (K.add (K.mul (pw K a i) (pw K b (i + j + k))) (K.mul (pw K a (i + j + k)) (pw K b i))) := by
  rw [pw_add_ K a (i + j) k, pw_add_ K b (i + j) k, pw_add_ K a i j, pw_add_ K b i j,
    pw_add_ K a i k, pw_add_ K b i k]
  have hi := O.mul_nonneg _ _ (pw_nonneg K O a ha i) (pw_nonneg K O b hb i)
  cases O.le_total a b with
  | inl hab =>
    have hd := O.mul_nonneg _ _ hi
      (O.mul_nonneg _ _ (LibChebPow.sub_nn K O (pw_mono K O b a ha hab j)) (LibChebPow.sub_nn K O (pw_mono K O b a ha hab k)))
    exact congr_le K O (by lib_ring) (by lib_ring)
      (O.add_le_add _ _ _ _ hd (O.le_refl (K.add (K.mul (K.mul (pw K a i) (pw K a j)) (K.mul (pw K b i) (pw K b k)))
        (K.mul (K.mul (pw K a i) (pw K a k)) (K.mul (pw K b i) (pw K b j))))))
  | inr hba =>
    have hd := O.mul_nonneg _ _ hi
      (O.mul_nonneg _ _ (LibChebPow.sub_nn K O (pw_mono K O a b hb hba j)) (LibChebPow.sub_nn K O (pw_mono K O a b hb hba k)))
    exact congr_le K O (by lib_ring) (by lib_ring)
      (O.add_le_add _ _ _ _ hd (O.le_refl (K.add (K.mul (K.mul (pw K a i) (pw K a j)) (K.mul (pw K b i) (pw K b k)))
        (K.mul (K.mul (pw K a i) (pw K a k)) (K.mul (pw K b i) (pw K b j))))))

theorem lsm_row (a : R) (ha : O.le K.zero a) (i j k : Nat) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) →
    O.le (K.add (K.mul (pw K a (i + j)) (psum K l (i + k))) (K.mul (pw K a (i + k)) (psum K l (i + j))))
      (K.add (K.mul (pw K a i) (psum K l (i + j + k))) (K.mul (pw K a (i + j + k)) (psum K l i)))
  | [], _ => by
    show O.le (K.add (K.mul (pw K a (i + j)) K.zero) (K.mul (pw K a (i + k)) K.zero))
      (K.add (K.mul (pw K a i) K.zero) (K.mul (pw K a (i + j + k)) K.zero))
    exact congr_le K O (by lib_ring) (by lib_ring) (O.le_refl K.zero)
  | b :: l, hx => by
    have h1 := lsm_pt K O a b ha (hx b (List.Mem.head l)) i j k
    have h2 := lsm_row a ha i j k l (fun x hm => hx x (List.Mem.tail b hm))
    show O.le (K.add (K.mul (pw K a (i + j)) (K.add (pw K b (i + k)) (psum K l (i + k))))
        (K.mul (pw K a (i + k)) (K.add (pw K b (i + j)) (psum K l (i + j)))))
      (K.add (K.mul (pw K a i) (K.add (pw K b (i + j + k)) (psum K l (i + j + k))))
        (K.mul (pw K a (i + j + k)) (K.add (pw K b i) (psum K l i))))
    exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ h1 h2)

theorem psum_lsm (i j k : Nat) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) →
    O.le (K.mul (psum K l (i + j)) (psum K l (i + k))) (K.mul (psum K l i) (psum K l (i + j + k)))
  | [], _ => by
    show O.le (K.mul K.zero K.zero) (K.mul K.zero K.zero)
    exact O.le_refl _
  | a :: l, hx => by
    have ha := hx a (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail a hm)
    have h3 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (psum_lsm i j k l hl) (lsm_row K O a ha i j k l hl))
      (O.le_refl (K.mul (pw K a (i + j)) (pw K a (i + k))))
    show O.le (K.mul (K.add (pw K a (i + j)) (psum K l (i + j))) (K.add (pw K a (i + k)) (psum K l (i + k))))
      (K.mul (K.add (pw K a i) (psum K l i)) (K.add (pw K a (i + j + k)) (psum K l (i + j + k))))
    rw [pw_add_ K a (i + j) k, pw_add_ K a i j, pw_add_ K a i k] at h3 ⊢
    exact congr_le K O (by lib_ring) (by lib_ring) h3

end LibPsumLSM

#print axioms LibPsumLSM.lsm_pt
#print axioms LibPsumLSM.lsm_row
#print axioms LibPsumLSM.psum_lsm
