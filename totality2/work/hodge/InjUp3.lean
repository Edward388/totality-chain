/-
  hodge/InjUp3.lean — HODGE goal HC-T1c-f1e (uniform injectivity, upper/upper case): a square bound gives the
  pair bound of hodge/PpLip (d^2 <= D^2, D >= 0 ⇒ |d| <= D, by an exact case split, no square roots), so the
  bound |q' − q|^2 <= 2 f^2 of hodge/InjUp2 gives |q1 − q1'| <= 2f and |q2 − q2'| <= 2f, and the points of |K|
  over two upper simplices are 8f-close in every coordinate:
    AngleLeN [1, q] [1, q'] f, q, q' in the diamond  ⇒  CloseL (Fv q) (Fv q') (8f).
    half_pos_side, bnd_of_sq    the square-to-pair step
    up_bnd                      the two coordinate bounds
    up_fv                       the statement
  Lean 4 core plus hodge/InjUp2, hodge/PpLip. Proofs by hand.
-/
import hodge.InjUp2
import hodge.PpLip

namespace InjUp3
open Open.HodgeF LibRat Open.RQ P1OctBox QBle LibRing PpLip KPtUp

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- One side: d^2 <= D^2 and D >= 0 give D − d >= 0. -/
theorem half_pos_side (d D : Q) (hD : ratPos.nn D) (h : ratPos.nn (A (M D D) (N (M d d)))) :
    ratPos.nn (A D (N d)) := by
  cases BleOf.ble_cases d D with
  | inl hb => exact hb.2
  | inr hb =>
    -- d − D >= 0; then (d − D)(D + d) is both >= 0 and <= 0
    have hs : ratPos.nn (A D d) :=
      nn_eq (by lib_ring : A D d = A (A d (N D)) (A D D)) (ratPos.nn_add _ _ hb.2 (ratPos.nn_add _ _ hD hD))
    have hp : ratPos.nn (M (A d (N D)) (A D d)) := ratPos.nn_mul _ _ hb.2 hs
    have hn : ratPos.nn (N (M (A d (N D)) (A D d))) :=
      nn_eq (by lib_ring : N (M (A d (N D)) (A D d)) = A (M D D) (N (M d d))) h
    have hz : M (A d (N D)) (A D d) = ratR.zero := rat_antisymm _ hp hn
    cases rat_noZD _ _ hz with
    | inl h0 =>
      exact nn_eq (by lib_ring : A D (N d) = N (A d (N D))) (by rw [h0]; exact nn_eq (by lib_ring : N ratR.zero = ratR.zero) nn_z)
    | inr h0 =>
      exact nn_eq (by lib_ring : A D (N d) = A (A D D) (N (A D d))) (by
        rw [h0]
        exact nn_eq (by lib_ring : A (A D D) (N ratR.zero) = A D D) (ratPos.nn_add _ _ hD hD))

/-- **A square bound gives the pair bound.** -/
theorem bnd_of_sq (d D : Q) (hD : ratPos.nn D) (h : ratPos.nn (A (M D D) (N (M d d)))) : Bnd D d :=
  And.intro (half_pos_side d D hD h)
    (nn_eq (by lib_ring : A D d = A D (N (N d)))
      (half_pos_side (N d) D hD (nn_eq (by lib_ring : A (M D D) (N (M (N d) (N d))) = A (M D D) (N (M d d))) h)))

/-- **The two coordinate bounds |q_i − q_i'| <= 2f.** -/
theorem up_bnd (q q' : GQ) (f : Q) (hf : ratPos.nn f)
    (h : ratPos.nn (A (M (A T2 T2) (M f f)) (N (M T2 (gnorm2 (gsub q' q)))))) :
    Bnd (A f f) (A q.1 (N q'.1)) ∧ Bnd (A f f) (A q.2 (N q'.2)) := by
  have h' : ratPos.nn (A (M (A T2 T2) (M f f)) (N (M T2 (A (M (A q'.1 (N q.1)) (A q'.1 (N q.1)))
      (M (A q'.2 (N q.2)) (A q'.2 (N q.2))))))) := h
  have h2f : ratPos.nn (A f f) := ratPos.nn_add _ _ hf hf
  have s1 : ratPos.nn (M (A q'.1 (N q.1)) (A q'.1 (N q.1))) := ratPos.nn_sq _
  have s2 : ratPos.nn (M (A q'.2 (N q.2)) (A q'.2 (N q.2))) := ratPos.nn_sq _
  exact And.intro
    (bnd_of_sq _ _ h2f (nn_eq (by lib_ring : A (M (A f f) (A f f)) (N (M (A q.1 (N q'.1)) (A q.1 (N q'.1))))
        = A (A (A (M (A T2 T2) (M f f)) (N (M T2 (A (M (A q'.1 (N q.1)) (A q'.1 (N q.1)))
            (M (A q'.2 (N q.2)) (A q'.2 (N q.2))))))) (M (A q'.1 (N q.1)) (A q'.1 (N q.1))))
          (A (M (A q'.2 (N q.2)) (A q'.2 (N q.2))) (M (A q'.2 (N q.2)) (A q'.2 (N q.2)))))
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ h' s1) (ratPos.nn_add _ _ s2 s2))))
    (bnd_of_sq _ _ h2f (nn_eq (by lib_ring : A (M (A f f) (A f f)) (N (M (A q.2 (N q'.2)) (A q.2 (N q'.2))))
        = A (A (A (M (A T2 T2) (M f f)) (N (M T2 (A (M (A q'.1 (N q.1)) (A q'.1 (N q.1)))
            (M (A q'.2 (N q.2)) (A q'.2 (N q.2))))))) (M (A q'.2 (N q.2)) (A q'.2 (N q.2))))
          (A (M (A q'.1 (N q.1)) (A q'.1 (N q.1))) (M (A q'.1 (N q.1)) (A q'.1 (N q.1)))))
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ h' s2) (ratPos.nn_add _ _ s1 s1))))

/-- **Upper/upper: close lines give 8f-close points of |K|.** -/
theorem up_fv (q q' : GQ) (f : Q) (hf : ratPos.nn f)
    (hq : ratPos.nn (A ratR.one (N (A (absQ q.1) (absQ q.2)))))
    (hq' : ratPos.nn (A ratR.one (N (A (absQ q'.1) (absQ q'.2)))))
    (h : AngleLeN [(oneQ, zeroQ), q] [(oneQ, zeroQ), q'] f) :
    CloseL (Fv q) (Fv q') (A (A (A f f) (A f f)) (A (A f f) (A f f))) := by
  have b := up_bnd q q' f hf (InjUp2.up_close2 q q' f hq hq' h)
  exact fv_close q q' (A f f) (ratPos.nn_add _ _ hf hf) b.1 b.2

end InjUp3

#print axioms InjUp3.half_pos_side
#print axioms InjUp3.bnd_of_sq
#print axioms InjUp3.up_bnd
#print axioms InjUp3.up_fv
