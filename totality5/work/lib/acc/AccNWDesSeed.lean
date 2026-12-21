/-
  lib/acc/AccNWDesSeed.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha2): seed layout for
  the Nisan–Wigderson generator over an ARBITRARY design (a set S is a list of seed positions without repetition,
  all below the seed length r). The layout writes y on S and keeps the background elsewhere; on S it reads back y,
  on another set S' it reads the background except at the common positions, where it reads the input values listed
  by agrD (so only |S ∩ S'| input bits); shifting by the input word recounts the seeds as (input, background).
    idxOf, idx_lt, idx_spec, idx_self      position of a seed index in S
    seedD, layD, ntN, bt_mpN'              the layout
    pick_self_des                          pick (layD S y z) S = y
    agrD, fillD, fill_des                  the other sets read only the common positions
    shift_des, recount_des                 Σ_z #{y : F (layD S y z)} = 2^|S| · #{z : F z}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWHit

namespace LibAccNWDesSeed
open LibMod LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwShift LibAccEwUnion LibAccEwProb LibAccEwAF2
open LibAccPrgHybStr LibAccPrgLink LibAccAFTable LibAccNWGen LibAccNWSeed LibAccNWRecount LibAccNWView LibAccNWPolys

/-- index of t in S (first occurrence). -/
def idxOf (t : Nat) : List Nat → Option Nat
  | [] => none
  | s :: S => match Nat.decEq s t with
    | isTrue _ => some 0
    | isFalse _ => match idxOf t S with
      | some x => some (x + 1)
      | none => none

def ntN : List Nat → Nat → Nat
  | [], _ => 0
  | s :: _, 0 => s
  | _ :: S, x + 1 => ntN S x

theorem idx_cons_ne (t s : Nat) (S : List Nat) (h : s ≠ t) :
    idxOf t (s :: S) = (match idxOf t S with | some x => some (x + 1) | none => none) := by
  show (match Nat.decEq s t with
    | isTrue _ => some 0
    | isFalse _ => match idxOf t S with
      | some x => some (x + 1)
      | none => none) = _
  cases hd : Nat.decEq s t with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl

theorem idx_head (s : Nat) (S : List Nat) : idxOf s (s :: S) = some 0 := by
  unfold idxOf
  cases hd : Nat.decEq s s with
  | isTrue _ => rfl
  | isFalse ne => exact absurd rfl ne

theorem idx_spec (t : Nat) : ∀ (S : List Nat) (x : Nat), idxOf t S = some x → x < S.length ∧ ntN S x = t
  | [], _, h => nomatch h
  | s :: S, x, h => by
    cases Nat.decEq s t with
    | isTrue e =>
      cases e
      rw [idx_head] at h
      cases Option.some.inj h
      exact ⟨Nat.succ_pos _, rfl⟩
    | isFalse ne =>
      rw [idx_cons_ne t s S ne] at h
      cases hi : idxOf t S with
      | none => rw [hi] at h; exact nomatch h
      | some x' =>
        rw [hi] at h
        have h2 : some (x' + 1) = some x := h
        cases Option.some.inj h2
        have ih := idx_spec t S x' hi
        exact ⟨Nat.succ_lt_succ ih.1, ih.2⟩

theorem bt_mpN' (g : Nat → Bool) : ∀ (S : List Nat) (x : Nat), x < S.length → bt x (mpN g S) = g (ntN S x)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: S, x + 1, h => bt_mpN' g S x (Nat.lt_of_succ_lt_succ h)

/-- the seed: y on S, the background w elsewhere. -/
def seedD (S : List Nat) (y : List Bool) (w : Nat → Bool) (t : Nat) : Bool :=
  match idxOf t S with
  | some x => bt x y
  | none => w t

def layD (r : Nat) (S : List Nat) (y z : List Bool) : List Bool := genF (seedD S y (fun t => bt t z)) 0 r

theorem seed_cons (s : Nat) (S : List Nat) (b : Bool) (y : List Bool) (w : Nat → Bool) (t : Nat) (h : s ≠ t) :
    seedD (s :: S) (b :: y) w t = seedD S y w t := by
  unfold seedD
  rw [idx_cons_ne t s S h]
  cases idxOf t S with
  | some _ => rfl
  | none => rfl

theorem mp_seed_self (w : Nat → Bool) : ∀ (S : List Nat) (y : List Bool), Nd S → y.length = S.length →
    mpN (seedD S y w) S = y
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => Nat.noConfusion h
  | _ :: _, [], _, h => Nat.noConfusion h
  | s :: S, b :: y, hS, hy => by
    show seedD (s :: S) (b :: y) w s :: mpN (seedD (s :: S) (b :: y) w) S = b :: y
    have h0 : seedD (s :: S) (b :: y) w s = b := by unfold seedD; rw [idx_head]; rfl
    rw [h0, mpN_congr _ (seedD S y w) S (fun t ht => seed_cons s S b y w t (fun e => hS.1 t ht e.symm)),
      mp_seed_self w S y hS.2 (Nat.succ.inj hy)]

theorem pick_lay_des (r : Nat) (S S' : List Nat) (y z : List Bool) (hr : ∀ t, t ∈ S' → t < r) :
    pick (layD r S y z) S' = mpN (seedD S y (fun t => bt t z)) S' := by
  show mpN (fun t => bt t (genF _ 0 r)) S' = _
  refine mpN_congr _ _ S' (fun t ht => ?_)
  rw [bt_gen _ r 0 t (hr t ht), Nat.zero_add]

/-- **On its own set the layout reads back the input.** -/
theorem pick_self_des (r : Nat) (S : List Nat) (y z : List Bool) (hr : ∀ t, t ∈ S → t < r) (hS : Nd S)
    (hy : y.length = S.length) : pick (layD r S y z) S = y := by
  rw [pick_lay_des r S S y z hr, mp_seed_self _ S y hS hy]

/-- input positions read by S' (the common positions, as indices into S). -/
def agrD (S : List Nat) : List Nat → List Nat
  | [] => []
  | t :: S' => match idxOf t S with
    | some x => x :: agrD S S'
    | none => agrD S S'

/-- refill the view of S' from the values at the common positions. -/
def fillD (S : List Nat) (w : Nat → Bool) : List Nat → List Bool → List Bool
  | [], _ => []
  | t :: S', vals => match idxOf t S with
    | some _ => LibAccPrgTable.hd' vals :: fillD S w S' (vals.drop 1)
    | none => w t :: fillD S w S' vals

theorem seed_some (S : List Nat) (y : List Bool) (w : Nat → Bool) (t x : Nat) (h : idxOf t S = some x) :
    seedD S y w t = bt x y := by unfold seedD; rw [h]

theorem seed_none (S : List Nat) (y : List Bool) (w : Nat → Bool) (t : Nat) (h : idxOf t S = none) :
    seedD S y w t = w t := by unfold seedD; rw [h]

theorem agr_some (S S' : List Nat) (t x : Nat) (h : idxOf t S = some x) : agrD S (t :: S') = x :: agrD S S' := by
  show (match idxOf t S with | some x => x :: agrD S S' | none => agrD S S') = _
  rw [h]

theorem agr_none (S S' : List Nat) (t : Nat) (h : idxOf t S = none) : agrD S (t :: S') = agrD S S' := by
  show (match idxOf t S with | some x => x :: agrD S S' | none => agrD S S') = _
  rw [h]

theorem fill_some (S S' : List Nat) (w : Nat → Bool) (vals : List Bool) (t x : Nat) (h : idxOf t S = some x) :
    fillD S w (t :: S') vals = LibAccPrgTable.hd' vals :: fillD S w S' (vals.drop 1) := by
  show (match idxOf t S with
    | some _ => LibAccPrgTable.hd' vals :: fillD S w S' (vals.drop 1)
    | none => w t :: fillD S w S' vals) = _
  rw [h]

theorem fill_none (S S' : List Nat) (w : Nat → Bool) (vals : List Bool) (t : Nat) (h : idxOf t S = none) :
    fillD S w (t :: S') vals = w t :: fillD S w S' vals := by
  show (match idxOf t S with
    | some _ => LibAccPrgTable.hd' vals :: fillD S w S' (vals.drop 1)
    | none => w t :: fillD S w S' vals) = _
  rw [h]

theorem fill_des (S : List Nat) (y : List Bool) (w : Nat → Bool) : ∀ S' : List Nat,
    fillD S w S' (valsN (asgB y) (agrD S S')) = mpN (seedD S y w) S'
  | [] => rfl
  | t :: S' => by
    cases hi : idxOf t S with
    | some x =>
      rw [agr_some S S' t x hi, fill_some S S' w _ t x hi]
      show asgB y x :: fillD S w S' (valsN (asgB y) (agrD S S')) = seedD S y w t :: mpN (seedD S y w) S'
      have hx : asgB y x = bt x y := projB_bt x y
      rw [seed_some S y w t x hi, fill_des S y w S', hx]
    | none =>
      rw [agr_none S S' t hi, fill_none S S' w _ t hi]
      show w t :: fillD S w S' (valsN (asgB y) (agrD S S')) = seedD S y w t :: mpN (seedD S y w) S'
      rw [seed_none S y w t hi, fill_des S y w S']

theorem pick_other_des (r : Nat) (S S' : List Nat) (y z : List Bool) (hr : ∀ t, t ∈ S' → t < r) :
    pick (layD r S y z) S' = fillD S (fun t => bt t z) S' (valsN (asgB y) (agrD S S')) := by
  rw [pick_lay_des r S S' y z hr, fill_des]

/-- the input word placed on S over zeros, and the background read on S. -/
def eYD (r : Nat) (S : List Nat) (y : List Bool) : List Bool := genF (seedD S y (fun _ => false)) 0 r
def zSD (S : List Nat) (z : List Bool) : List Bool := mpN (fun t => bt t z) S

theorem len_zSD (S : List Nat) (z : List Bool) : (zSD S z).length = S.length := len_mpN _ S

/-- **Shifting by the input word is the layout with a shifted input.** -/
theorem shift_des (r : Nat) (S : List Nat) (y z : List Bool) (hy : y.length = S.length) (hz : z.length = r) :
    xorW (eYD r S y) z = layD r S (xorW y (zSD S z)) z := by
  have hE : (eYD r S y).length = z.length := (len_gen _ _ 0).trans hz.symm
  refine list_ext _ _ ?_ (fun t ht => ?_)
  · rw [len_xorW _ _ hE, hz]; exact (len_gen _ _ 0).symm
  · rw [len_xorW _ _ hE, hz] at ht
    rw [bt_xor _ _ t hE]
    show xor (bt t (genF _ 0 _)) (bt t z) = bt t (genF _ 0 _)
    rw [bt_gen _ _ 0 t ht, bt_gen _ _ 0 t ht, Nat.zero_add]
    unfold seedD
    cases hi : idxOf t S with
    | some x =>
      show xor (bt x y) (bt t z) = bt x (xorW y (zSD S z))
      have hs := idx_spec t S x hi
      rw [bt_xor y _ x (hy.trans (len_zSD S z).symm)]
      show _ = xor _ (bt x (mpN (fun t => bt t z) S))
      rw [bt_mpN' _ S x hs.1, hs.2]
    | none => show xor false (bt t z) = bt t z; exact xor_false _

/-- **The recount over an arbitrary design set.** -/
theorem recount_des (r : Nat) (S : List Nat) (F : List Bool → Bool) :
    sumS (fun z => cntT (fun y => F (layD r S y z)) (cube S.length)) (cube r) = 2 ^ S.length * cntT F (cube r) := by
  have e1 : sumS (fun y => cntT (fun z => F (xorW (eYD r S y) z)) (cube r)) (cube S.length) =
      2 ^ S.length * cntT F (cube r) := by
    rw [← sum_const_cube]
    exact sum_congr_len S.length _ _ (fun y _ => cnt_shift _ (eYD r S y) F (len_gen _ _ 0)) _ (LibAccEwAvg.all_cube _)
  rw [← e1]
  have e2 : sumS (fun y => cntT (fun z => F (xorW (eYD r S y) z)) (cube r)) (cube S.length) =
      sumS (fun y => sumS (fun z => bv (F (layD r S (xorW y (zSD S z)) z))) (cube r)) (cube S.length) := by
    refine sum_congr_len S.length _ _ (fun y hy => ?_) _ (LibAccEwAvg.all_cube _)
    rw [cnt_bridge]
    exact sum_congr_len _ _ _ (fun z hz => by rw [shift_des r S y z hy hz]) _ (LibAccEwAvg.all_cube _)
  rw [e2, swap_sum]
  refine sum_congr_len _ _ _ (fun z _ => ?_) _ (LibAccEwAvg.all_cube _)
  rw [← cnt_shift S.length (zSD S z) (fun y => F (layD r S y z)) (len_zSD S z), cnt_bridge]
  refine sum_congr_len S.length _ _ (fun y _ => ?_) _ (LibAccEwAvg.all_cube _)
  show bv (F (layD r S (xorW (zSD S z) y) z)) = bv (F (layD r S (xorW y (zSD S z)) z))
  rw [xor_comm]

end LibAccNWDesSeed

#print axioms LibAccNWDesSeed.idx_cons_ne
#print axioms LibAccNWDesSeed.idx_head
#print axioms LibAccNWDesSeed.idx_spec
#print axioms LibAccNWDesSeed.bt_mpN'
#print axioms LibAccNWDesSeed.seed_cons
#print axioms LibAccNWDesSeed.mp_seed_self
#print axioms LibAccNWDesSeed.pick_lay_des
#print axioms LibAccNWDesSeed.pick_self_des
#print axioms LibAccNWDesSeed.seed_some
#print axioms LibAccNWDesSeed.seed_none
#print axioms LibAccNWDesSeed.agr_some
#print axioms LibAccNWDesSeed.agr_none
#print axioms LibAccNWDesSeed.fill_some
#print axioms LibAccNWDesSeed.fill_none
#print axioms LibAccNWDesSeed.fill_des
#print axioms LibAccNWDesSeed.pick_other_des
#print axioms LibAccNWDesSeed.len_zSD
#print axioms LibAccNWDesSeed.shift_des
#print axioms LibAccNWDesSeed.recount_des
