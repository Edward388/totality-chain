/-
  hodge/GridVec.lean — HODGE goal HC-T3c-3g2b (rounding a point of the simplex to the grid): with s = 1/(K + 1),
  every t in the simplex has grid indices js (j <= K + 1) such that the grid point r = (j s)_i satisfies
      CloseL t r s   and   InSimplex d r,
  coordinatewise from hodge/GridRound.round_down (rounding down keeps the coordinates nonnegative and the sum <= 1).
    RoundRel                          the coordinatewise rounding relation
    round_vec                         grid indices exist
    gridPt, rel_len, len_grid         the grid point and lengths
    close_grid, nn_grid, sum_le       closeness, nonnegativity, the sum
    in_simplex_grid                   the rounded point is in the simplex
  Lean 4 core plus hodge/GridRound, hodge/PpLip, hodge/QLe. Proofs by hand.
-/
import hodge.GridRound
import hodge.PpLip
import hodge.QLe

namespace GridVec
open Open.HodgeF LibRat Open.RQ LibRing GridRound

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- r_i = j_i s rounds t_i down by at most s. -/
def RoundRel (s : Q) : List Q → List Nat → Prop
  | [], [] => True
  | x :: t, j :: js => (ratPos.nn (A x (N (M (castN ratR j) s))) ∧ ratPos.nn (A (M (castN ratR (j + 1)) s) (N x))) ∧
      RoundRel s t js
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- **Grid indices exist.** -/
theorem round_vec (K : Nat) : ∀ t : List Q, (∀ x, x ∈ t → ratPos.nn x ∧ ratPos.nn (A ratR.one (N x))) →
    ∃ js : List Nat, RoundRel (invQ (castN ratR (K + 1))) t js ∧ ∀ j, j ∈ js → j ≤ K + 1
  | [], _ => ⟨[], trivial, fun _ h => nomatch h⟩
  | x :: t, h => by
    obtain ⟨j, hj, h1, h2⟩ := round_down K x (h x (List.Mem.head _)).1 (h x (List.Mem.head _)).2
    obtain ⟨js, hr, hb⟩ := round_vec K t (fun y hy => h y (List.Mem.tail _ hy))
    refine ⟨j :: js, ⟨⟨h1, h2⟩, hr⟩, fun i hi => ?_⟩
    cases hi with
    | head => exact hj
    | tail _ h' => exact hb i h'

/-- The grid point. -/
def gridPt (s : Q) (js : List Nat) : List Q := js.map (fun j => M (castN ratR j) s)

theorem rel_len (s : Q) : ∀ (t : List Q) (js : List Nat), RoundRel s t js → js.length = t.length
  | [], [], _ => rfl
  | _ :: t, _ :: js, h => congrArg Nat.succ (rel_len s t js h.2)
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

theorem len_grid (s : Q) : ∀ js : List Nat, (gridPt s js).length = js.length
  | [] => rfl
  | _ :: js => congrArg Nat.succ (len_grid s js)

/-- **The grid point is s-close to t.** -/
theorem close_grid (s : Q) (hs : ratPos.nn s) : ∀ (t : List Q) (js : List Nat), RoundRel s t js →
    ∀ i, i < t.length → leQ (absQ (subQ (nthD t i zeroQ) (nthD (gridPt s js) i zeroQ))) s
  | [], [], _, _, hi => nomatch hi
  | x :: _, j :: _, h, 0, _ =>
    PpLip.abs_le _ _ ⟨PpLip.nn_eq (show A s (N (A x (N (M (castN ratR j) s)))) = A (M (castN ratR (j + 1)) s) (N x) by
        show _ = A (M (A ratR.one (castN ratR j)) s) (N x)
        lib_ring) h.1.2,
      PpLip.nn_eq (show A s (A x (N (M (castN ratR j) s))) = A s (A x (N (M (castN ratR j) s))) from rfl)
        (ratPos.nn_add _ _ hs h.1.1)⟩
  | _ :: t, _ :: js, h, i + 1, hi => close_grid s hs t js h.2 i (Nat.lt_of_succ_lt_succ hi)
  | [], _ :: _, h, _, _ => nomatch h
  | _ :: _, [], h, _, _ => nomatch h

/-- **The grid point has nonnegative coordinates.** -/
theorem nn_grid (s : Q) (hs : ratPos.nn s) : ∀ (js : List Nat) (x : Q), x ∈ gridPt s js → NNQ x
  | [], _, h => nomatch h
  | j :: js, x, h => by
    cases h with
    | head =>
      apply QLe.le_of_nn_sub
      exact PpLip.nn_eq (show A (M (castN ratR j) s) (N ratR.zero) = M (castN ratR j) s by lib_ring)
        (ratPos.nn_mul _ _ (RatModel.nn_cast ratR RatModel.ratCone j) hs)
    | tail _ h' => exact nn_grid s hs js x h'

theorem fold_le (s : Q) : ∀ (t : List Q) (js : List Nat) (a b : Q), RoundRel s t js → ratPos.nn (A b (N a)) →
    ratPos.nn (A (t.foldl addQ b) (N ((gridPt s js).foldl addQ a)))
  | [], [], _, _, _, h => h
  | x :: t, j :: js, a, b, h, hab =>
    fold_le s t js (A a (M (castN ratR j) s)) (A b x) h.2
      (PpLip.nn_eq (show A (A b x) (N (A a (M (castN ratR j) s))) = A (A b (N a)) (A x (N (M (castN ratR j) s))) by lib_ring)
        (ratPos.nn_add _ _ hab h.1.1))
  | [], _ :: _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, h, _ => nomatch h

/-- **The sum of the grid point is at most the sum of t.** -/
theorem sum_le (s : Q) (t : List Q) (js : List Nat) (h : RoundRel s t js) :
    ratPos.nn (A (sumQL t) (N (sumQL (gridPt s js)))) :=
  fold_le s t js zeroQ zeroQ h (PpLip.nn_eq (show A zeroQ (N zeroQ) = ratR.zero by lib_ring) ratPos.nn_zero)

/-- **The rounded point is in the simplex.** -/
theorem in_simplex_grid (d : Nat) (s : Q) (hs : ratPos.nn s) (t : List Q) (js : List Nat) (ht : InSimplex d t)
    (h : RoundRel s t js) : InSimplex d (gridPt s js) :=
  ⟨(len_grid s js).trans ((rel_len s t js h).trans ht.1), nn_grid s hs js,
   QLe.le_of_nn_sub (PpLip.nn_eq (show A oneQ (N (sumQL (gridPt s js)))
       = A (A oneQ (N (sumQL t))) (A (sumQL t) (N (sumQL (gridPt s js)))) by lib_ring)
     (ratPos.nn_add _ _ (QLe.nn_sub_of_le ht.2.2) (sum_le s t js h)))⟩

end GridVec

#print axioms GridVec.RoundRel
#print axioms GridVec.round_vec
#print axioms GridVec.gridPt
#print axioms GridVec.rel_len
#print axioms GridVec.len_grid
#print axioms GridVec.close_grid
#print axioms GridVec.nn_grid
#print axioms GridVec.fold_le
#print axioms GridVec.sum_le
#print axioms GridVec.in_simplex_grid
