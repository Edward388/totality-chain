/-
  lib/PsumBasic.lean — T46 shared library: power sums of concatenations, nonnegativity and monotonicity.

    psum_app     p_k(l₁ ++ l₂) = p_k(l₁) + p_k(l₂)
    psum_nn      x_i ≥ 0 ⇒ p_k ≥ 0
    psum_mono    0 ≤ x_i ≤ y_i (LeL) ⇒ p_k(x) ≤ p_k(y)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymMono
import lib.ChebPow

namespace LibPsumBasic
open DetChain LibRing LibNewton YMChain LibPascalLC LibSymMono LibEsymTP2 LibChebPow

variable {R : Type} (K : CRing R) (O : ORing K)

theorem psum_app (l2 : List R) (k : Nat) : ∀ l1 : List R, psum K (l1 ++ l2) k = K.add (psum K l1 k) (psum K l2 k)
  | [] => by show psum K l2 k = K.add K.zero _; lib_ring
  | a :: l1 => by
    show K.add (pw K a k) (psum K (l1 ++ l2) k) = K.add (K.add (pw K a k) (psum K l1 k)) (psum K l2 k)
    rw [psum_app l2 k l1]; lib_ring

theorem psum_nn (k : Nat) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) → O.le K.zero (psum K l k)
  | [], _ => O.le_refl _
  | a :: l, hx => nn_add K O (pw_nonneg K O a (hx a (List.Mem.head l)) k) (psum_nn k l (fun x hm => hx x (List.Mem.tail a hm)))

theorem psum_mono (k : Nat) : ∀ (x y : List R), LeL K O x y → O.le (psum K x k) (psum K y k)
  | [], [], _ => O.le_refl _
  | a :: x, b :: y, ⟨h0, hab, hr⟩ => O.add_le_add _ _ _ _ (pw_mono K O b a h0 hab k) (psum_mono k x y hr)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

end LibPsumBasic

#print axioms LibPsumBasic.psum_app
#print axioms LibPsumBasic.psum_mono

#print axioms LibPsumBasic.psum_nn
