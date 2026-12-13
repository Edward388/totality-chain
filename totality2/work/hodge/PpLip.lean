/-
  hodge/PpLip.lean — HODGE goal HC-T1c-f1d (uniform injectivity, upper simplices, Lipschitz step): the positive
  part pp of hodge/KPtUp is 1-Lipschitz, |x+ − y+| <= |x − y|, and therefore the point map Fv of hodge/KPtUp
  moves by at most 4D in every coordinate when both coordinates of q move by at most D:
    |q1 − q1'| <= D, |q2 − q2'| <= D   ⇒   CloseL (Fv q) (Fv q') (4D).
  Bounds are kept as the pair Bnd D d := (D − d >= 0 and D + d >= 0), i.e. |d| <= D, without square roots.
    Bnd, nn_eq, pp_t, pp_f      helpers
    pp_lip                      the Lipschitz bound
    bnd_add, bnd_neg, bnd_w, bnd_zero, abs_le
    fv_close                    the statement
  Lean 4 core plus hodge/KPtUp, hodge/QLe, hodge/LoClamp. Proofs by hand.
-/
import hodge.KPtUp
import hodge.QLe
import hodge.LoClamp

namespace PpLip
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox QBle LibRing KPtUp

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- |d| <= D, as two nonnegativity facts. -/
def Bnd (D d : Q) : Prop := ratPos.nn (A D (N d)) ∧ ratPos.nn (A D d)

theorem nn_eq {a b : Q} (e : a = b) (h : ratPos.nn b) : ratPos.nn a := by
  rw [e]
  exact h

theorem pp_t (x : Q) (hb : bleQ zeroQ x = true) : pp x = x := by
  show ppB (bleQ zeroQ x) x = x
  rw [hb]
  rfl

theorem pp_f (x : Q) (hb : bleQ zeroQ x = false) : pp x = ratR.zero := by
  show ppB (bleQ zeroQ x) x = ratR.zero
  rw [hb]
  rfl

theorem nn_of_ble (x : Q) (h : ratPos.nn (A x (N zeroQ))) : ratPos.nn x := by
  have t : ratPos.nn (A x (N ratR.zero)) := h
  have e : A x (N ratR.zero) = x := by lib_ring
  rw [e] at t
  exact t

theorem nn_of_ble' (x : Q) (h : ratPos.nn (A zeroQ (N x))) : ratPos.nn (N x) := by
  have t : ratPos.nn (A ratR.zero (N x)) := h
  have e : A ratR.zero (N x) = N x := by lib_ring
  rw [e] at t
  exact t

/-- **The positive part is 1-Lipschitz.** -/
theorem pp_lip (x y D : Q) (hD : ratPos.nn D) (h : Bnd D (A x (N y))) : Bnd D (A (pp x) (N (pp y))) := by
  cases BleOf.ble_cases zeroQ x with
  | inl hx =>
    have px := pp_t x hx.1
    have nx := nn_of_ble x hx.2
    cases BleOf.ble_cases zeroQ y with
    | inl hy =>
      rw [px, pp_t y hy.1]
      exact h
    | inr hy =>
      rw [px, pp_f y hy.1]
      have ny := nn_of_ble' y hy.2
      exact And.intro
        (nn_eq (by lib_ring : A D (N (A x (N ratR.zero))) = A (A D (N (A x (N y)))) (N y)) (ratPos.nn_add _ _ h.1 ny))
        (nn_eq (by lib_ring : A D (A x (N ratR.zero)) = A D x) (ratPos.nn_add _ _ hD nx))
  | inr hx =>
    have px := pp_f x hx.1
    have nx := nn_of_ble' x hx.2
    cases BleOf.ble_cases zeroQ y with
    | inl hy =>
      rw [px, pp_t y hy.1]
      have ny := nn_of_ble y hy.2
      exact And.intro
        (nn_eq (by lib_ring : A D (N (A ratR.zero (N y))) = A D y) (ratPos.nn_add _ _ hD ny))
        (nn_eq (by lib_ring : A D (A ratR.zero (N y)) = A (A D (A x (N y))) (N x)) (ratPos.nn_add _ _ h.2 nx))
    | inr hy =>
      rw [px, pp_f y hy.1]
      exact And.intro
        (nn_eq (by lib_ring : A D (N (A ratR.zero (N ratR.zero))) = D) hD)
        (nn_eq (by lib_ring : A D (A ratR.zero (N ratR.zero)) = D) hD)

theorem bnd_add (D D' d d' : Q) (h : Bnd D d) (h' : Bnd D' d') : Bnd (A D D') (A d d') :=
  And.intro
    (nn_eq (by lib_ring : A (A D D') (N (A d d')) = A (A D (N d)) (A D' (N d'))) (ratPos.nn_add _ _ h.1 h'.1))
    (nn_eq (by lib_ring : A (A D D') (A d d') = A (A D d) (A D' d')) (ratPos.nn_add _ _ h.2 h'.2))

theorem bnd_neg (D d d' : Q) (e : d' = N d) (h : Bnd D d) : Bnd D d' := by
  rw [e]
  exact And.intro
    (nn_eq (by lib_ring : A D (N (N d)) = A D d) h.2)
    (nn_eq (by lib_ring : A D (N d) = A D (N d)) h.1)

/-- Widen a bound from D to 4D. -/
theorem bnd_w (D d : Q) (hD : ratPos.nn D) (h : Bnd D d) : Bnd (A (A D D) (A D D)) d :=
  And.intro
    (nn_eq (by lib_ring : A (A (A D D) (A D D)) (N d) = A (A D (N d)) (A (A D D) D))
      (ratPos.nn_add _ _ h.1 (ratPos.nn_add _ _ (ratPos.nn_add _ _ hD hD) hD)))
    (nn_eq (by lib_ring : A (A (A D D) (A D D)) d = A (A D d) (A (A D D) D))
      (ratPos.nn_add _ _ h.2 (ratPos.nn_add _ _ (ratPos.nn_add _ _ hD hD) hD)))

theorem bnd_zero (D : Q) (hD : ratPos.nn D) : Bnd D (A ratR.zero (N ratR.zero)) :=
  And.intro
    (nn_eq (by lib_ring : A D (N (A ratR.zero (N ratR.zero))) = D) hD)
    (nn_eq (by lib_ring : A D (A ratR.zero (N ratR.zero)) = D) hD)

/-- **A pair bound gives the absolute-value bound.** -/
theorem abs_le (d e : Q) (h : Bnd e d) : leQ (absQ d) e := by
  cases LoClamp.abs_cases d with
  | inl hd =>
    rw [hd.1]
    exact QLe.le_of_nn_sub h.1
  | inr hd =>
    rw [hd.1]
    exact QLe.le_of_nn_sub (nn_eq (by lib_ring : A e (N (N d)) = A e d) h.2)

theorem six_absurd (i : Nat) (h : i + 6 < 6) : False :=
  Nat.lt_irrefl 6 (Nat.lt_of_le_of_lt (Nat.le_add_left 6 i) h)

/-- **Close chart values give close points of |K| (upper simplices).** -/
theorem fv_close (q q' : GQ) (D : Q) (hD : ratPos.nn D)
    (h1 : Bnd D (A q.1 (N q'.1))) (h2 : Bnd D (A q.2 (N q'.2))) :
    CloseL (Fv q) (Fv q') (A (A D D) (A D D)) := by
  have b1 := pp_lip q.1 q'.1 D hD h1
  have b2 := pp_lip q.2 q'.2 D hD h2
  have b3 := pp_lip (N q.1) (N q'.1) D hD
    (bnd_neg D _ _ (by lib_ring : A (N q.1) (N (N q'.1)) = N (A q.1 (N q'.1))) h1)
  have b4 := pp_lip (N q.2) (N q'.2) D hD
    (bnd_neg D _ _ (by lib_ring : A (N q.2) (N (N q'.2)) = N (A q.2 (N q'.2))) h2)
  have b5 : Bnd (A (A D D) (A D D))
      (A (A ratR.one (N (A (A (pp q.1) (pp (N q.1))) (A (pp q.2) (pp (N q.2))))))
         (N (A ratR.one (N (A (A (pp q'.1) (pp (N q'.1))) (A (pp q'.2) (pp (N q'.2)))))))) :=
    bnd_neg _ _ _ (by lib_ring)
      (bnd_add _ _ _ _ (bnd_add _ _ _ _ b1 b3) (bnd_add _ _ _ _ b2 b4))
  intro i hi
  match i, hi with
  | 0, _ => exact abs_le _ _ (bnd_w D _ hD b1)
  | 1, _ => exact abs_le _ _ (bnd_w D _ hD b2)
  | 2, _ => exact abs_le _ _ (bnd_w D _ hD b3)
  | 3, _ => exact abs_le _ _ (bnd_w D _ hD b4)
  | 4, _ => exact abs_le _ _ b5
  | 5, _ => exact abs_le _ _ (bnd_zero _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ hD hD) (ratPos.nn_add _ _ hD hD)))
  | i + 6, hi => exact (six_absurd i hi).elim

end PpLip

#print axioms PpLip.Bnd
#print axioms PpLip.nn_eq
#print axioms PpLip.pp_t
#print axioms PpLip.pp_f
#print axioms PpLip.nn_of_ble
#print axioms PpLip.nn_of_ble'
#print axioms PpLip.pp_lip
#print axioms PpLip.bnd_add
#print axioms PpLip.bnd_neg
#print axioms PpLip.bnd_w
#print axioms PpLip.bnd_zero
#print axioms PpLip.abs_le
#print axioms PpLip.six_absurd
#print axioms PpLip.fv_close
