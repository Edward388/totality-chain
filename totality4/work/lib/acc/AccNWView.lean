/-
  lib/acc/AccNWView.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: what the explicit generator
  reads on a layout seed lay y z (AccNWRecount). On its own design set it reads exactly the input y; on the set of
  another coefficient list pj it reads the refilled view of the agreement values (AccNWSeed.fill_eq).
    mpN_congr, rng_lt                  map congruence on members; members of rng q are < q
    pos_lt                             x < q, e < q ⇒ x·q + e < q·q
    pick_lay                           pick (lay y z) (setP pj) = the seed values at the points of S_pj
    succ_sub_succ', add_sub_self       (a+1)−(b+1) = a−b, k + r − r = k (by recursion)
    mp_bt_rngA, mp_bt_rng, pick_lay_self   pick (lay y z) (setP pi) = y  (|y| = q)
    pick_lay_other                     pick (lay y z) (setP pj) = fillQ … (valsN (asgB y) (agrQ pi pj (rng q)))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWAdv

namespace LibAccNWView
open LibMod LibAccPrgHybStr LibAccPrgLink LibAccNWGen LibAccNWSeed LibAccNWRecount LibAccAFTable LibAccEwAF2

theorem mpN_congr {A B : Type} (g h : A → B) : ∀ l : List A, (∀ x, x ∈ l → g x = h x) → mpN g l = mpN h l
  | [], _ => rfl
  | a :: l, hx => by
    show g a :: mpN g l = h a :: mpN h l
    rw [hx a (List.Mem.head _), mpN_congr g h l (fun x hm => hx x (List.Mem.tail _ hm))]

theorem rngA_lt (q : Nat) : ∀ n, n ≤ q → ∀ x, x ∈ rngA q n → x < q
  | 0, _, _, h => nomatch h
  | n + 1, hn, x, h => by
    cases h with
    | head => exact Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos n) hn) (Nat.succ_pos n)
    | tail _ h' => exact rngA_lt q n (Nat.le_of_succ_le hn) x h'

theorem rng_lt (q x : Nat) (h : x ∈ rng q) : x < q := rngA_lt q q (Nat.le_refl q) x h

variable (n : Nat)

theorem pos_lt (x e : Nat) (hx : x < n + 1) (he : e < n + 1) : x * (n + 1) + e < (n + 1) * (n + 1) := by
  have h1 : x * (n + 1) + e < x * (n + 1) + (n + 1) := Nat.add_lt_add_left he _
  have h2 : x * (n + 1) + (n + 1) = (x + 1) * (n + 1) := (Nat.succ_mul x (n + 1)).symm
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right (n + 1) hx)

theorem pick_lay (pi pj : List Nat) (y z : List Bool) :
    pick (lay n pi y z) (setP (n + 1) pj) =
      mpN (fun x => seedF n pi y (fun t => bt t z) (x * (n + 1) + evq (n + 1) pj x)) (rng (n + 1)) := by
  show mpN (fun t => bt t (lay n pi y z)) (mpN (fun x => x * (n + 1) + evq (n + 1) pj x) (rng (n + 1))) = _
  have e : ∀ l : List Nat, mpN (fun t => bt t (lay n pi y z)) (mpN (fun x => x * (n + 1) + evq (n + 1) pj x) l) =
      mpN (fun x => bt (x * (n + 1) + evq (n + 1) pj x) (lay n pi y z)) l := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (_ :: ·) ih
  rw [e]
  refine mpN_congr _ _ _ (fun x hx => ?_)
  show bt (x * (n + 1) + evq (n + 1) pj x) (genF _ 0 _) = _
  rw [bt_gen _ _ 0 _ (pos_lt n x _ (rng_lt _ x hx) (evq_lt n pj x)), Nat.zero_add]

theorem pick_lay_other (pi pj : List Nat) (y z : List Bool) :
    pick (lay n pi y z) (setP (n + 1) pj) =
      fillQ n pi pj (fun t => bt t z) (rng (n + 1)) (valsN (asgB y) (agrQ n pi pj (rng (n + 1)))) := by
  rw [pick_lay, fill_eq]

theorem succ_sub_succ' (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih => exact congrArg Nat.pred (ih a)

theorem add_sub_self (k : Nat) : ∀ r : Nat, k + r - r = k
  | 0 => rfl
  | r + 1 => (succ_sub_succ' (k + r) r).trans (add_sub_self k r)

theorem mp_bt_rngA (y : List Bool) : ∀ (r k : Nat), y.length = k + r → mpN (fun x => bt x y) (rngA (k + r) r) = dp k y
  | 0, k, hy => by
    have h : y.length = k := hy
    show [] = dp k y
    rw [← h, dp_full]
  | r + 1, k, hy => by
    show bt (k + (r + 1) - (r + 1)) y :: mpN (fun x => bt x y) (rngA (k + (r + 1)) r) = dp k y
    have e2 : k + (r + 1) = (k + 1) + r := by lib_nat
    rw [add_sub_self k (r + 1), e2, mp_bt_rngA y r (k + 1) (hy.trans e2)]
    exact (dp_cons k y (by rw [hy]; exact Nat.lt_add_of_pos_right (Nat.succ_pos r))).symm

theorem mp_bt_rng (y : List Bool) (hy : y.length = n + 1) : mpN (fun x => bt x y) (rng (n + 1)) = y := by
  have h := mp_bt_rngA y (n + 1) 0 (hy.trans (Nat.zero_add _).symm)
  rw [Nat.zero_add] at h
  exact h

/-- **On its own design set the generator reads the input.** -/
theorem pick_lay_self (pi : List Nat) (y z : List Bool) (hy : y.length = n + 1) :
    pick (lay n pi y z) (setP (n + 1) pi) = y := by
  rw [pick_lay]
  refine Eq.trans (mpN_congr _ (fun x => bt x y) _ (fun x _ => ?_)) (mp_bt_rng n y hy)
  rw [seed_at]
  cases hd : Nat.decEq (evq (n + 1) pi x) (evq (n + 1) pi x) with
  | isTrue _ => rfl
  | isFalse ne => exact absurd rfl ne

end LibAccNWView

#print axioms LibAccNWView.mpN_congr
#print axioms LibAccNWView.rngA_lt
#print axioms LibAccNWView.rng_lt
#print axioms LibAccNWView.pos_lt
#print axioms LibAccNWView.pick_lay
#print axioms LibAccNWView.pick_lay_other
#print axioms LibAccNWView.succ_sub_succ'
#print axioms LibAccNWView.add_sub_self
#print axioms LibAccNWView.mp_bt_rngA
#print axioms LibAccNWView.mp_bt_rng
#print axioms LibAccNWView.pick_lay_self
