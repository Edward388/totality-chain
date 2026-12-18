/-
  hodge/UpLoAbs.lean — HODGE goal HC-T1c-f2c (xv) (absolute-value tools for the upper/lower pairs): the pair bound
  Bnd of hodge/PpLip and absolute values.
    bnd_abs       Bnd |x| x
    abs_of_bnd    Bnd D x gives |x| <= D (as a nonnegative difference)
    bnd_pos       Bnd D x gives D >= 0
    bnd_mul       Bnd D x, Bnd D' y give Bnd (D D') (x y)
    bnd_div8      Bnd B (s x) with s >= 1/8 (8 s - 1 >= 0, s >= 0) gives Bnd (8 B) x
    bnd_mono      a larger bound
  Lean 4 core plus hodge/PpLip, hodge/LoClamp. Proofs by hand.
-/
import hodge.PpLip
import hodge.LoClamp
import lib.RatField

namespace UpLoAbs
open Open.HodgeF LibRat Open.RQ LibRing PpLip LoClamp

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "E8" => A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))

theorem bnd_abs (x : Q) : Bnd (absQ x) x := ⟨(abs_ge x).1, (abs_ge x).2⟩

theorem abs_of_bnd (D x : Q) (h : Bnd D x) : ratPos.nn (A D (N (absQ x))) := by
  cases abs_cases x with
  | inl hx => rw [hx.1]; exact h.1
  | inr hx => rw [hx.1]; exact nn_eq (by lib_ring : A D (N (N x)) = A D x) h.2

theorem two_ne' : A ratR.one ratR.one ≠ zeroQ := fun h => by
  have h2 := congrArg Q.num h
  have e1 : (A ratR.one ratR.one).num = 2 := rfl
  have e0 : (zeroQ).num = 0 := rfl
  rw [e1, e0] at h2
  exact Int.noConfusion h2 (fun h3 => Nat.noConfusion h3)

theorem two_nn : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ ex_one_nn ex_one_nn

theorem bnd_pos (D x : Q) (h : Bnd D x) : ratPos.nn D :=
  cancel_pos _ _ two_nn two_ne'
    (nn_eq (by lib_ring : M (A ratR.one ratR.one) D = A (A D (N x)) (A D x)) (ratPos.nn_add _ _ h.1 h.2))

theorem bnd_mono (D D' x : Q) (h : Bnd D x) (hD : ratPos.nn (A D' (N D))) : Bnd D' x :=
  ⟨nn_eq (by lib_ring : A D' (N x) = A (A D' (N D)) (A D (N x))) (ratPos.nn_add _ _ hD h.1),
   nn_eq (by lib_ring : A D' x = A (A D' (N D)) (A D x)) (ratPos.nn_add _ _ hD h.2)⟩

theorem bnd_mul (D D' x y : Q) (h : Bnd D x) (h' : Bnd D' y) : Bnd (M D D') (M x y) :=
  ⟨cancel_pos _ _ two_nn two_ne'
    (nn_eq (by lib_ring : M (A ratR.one ratR.one) (A (M D D') (N (M x y)))
        = A (M (A D (N x)) (A D' y)) (M (A D x) (A D' (N y))))
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h.1 h'.2) (ratPos.nn_mul _ _ h.2 h'.1))),
   cancel_pos _ _ two_nn two_ne'
    (nn_eq (by lib_ring : M (A ratR.one ratR.one) (A (M D D') (M x y))
        = A (M (A D (N x)) (A D' (N y))) (M (A D x) (A D' y)))
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h.1 h'.1) (ratPos.nn_mul _ _ h.2 h'.2)))⟩

theorem bnd_div8 (B s x : Q) (hs : ratPos.nn (A (M E8 s) (N ratR.one))) (h : Bnd B (M s x)) : Bnd (M E8 B) x := by
  have hB := bnd_pos B _ h
  have h8 : ratPos.nn E8 := ratPos.nn_add _ _ (ratPos.nn_add _ _ two_nn two_nn) (ratPos.nn_add _ _ two_nn two_nn)
  cases abs_cases x with
  | inl hx =>
    exact ⟨nn_eq (by lib_ring : A (M E8 B) (N x) = A (M E8 (A B (N (M s x)))) (M x (A (M E8 s) (N ratR.one))))
        (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h8 h.1) (ratPos.nn_mul _ _ hx.2 hs)),
      ratPos.nn_add _ _ (ratPos.nn_mul _ _ h8 hB) hx.2⟩
  | inr hx =>
    exact ⟨nn_eq (by lib_ring : A (M E8 B) (N x) = A (M E8 B) (N x)) (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h8 hB) hx.2),
      nn_eq (by lib_ring : A (M E8 B) x = A (M E8 (A B (M s x))) (M (N x) (A (M E8 s) (N ratR.one))))
        (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h8 h.2) (ratPos.nn_mul _ _ hx.2 hs))⟩

end UpLoAbs

#print axioms UpLoAbs.bnd_abs
#print axioms UpLoAbs.abs_of_bnd
#print axioms UpLoAbs.two_ne'
#print axioms UpLoAbs.two_nn
#print axioms UpLoAbs.bnd_pos
#print axioms UpLoAbs.bnd_mono
#print axioms UpLoAbs.bnd_mul
#print axioms UpLoAbs.bnd_div8
