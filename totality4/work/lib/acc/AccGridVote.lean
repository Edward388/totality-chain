/-
  lib/acc/AccGridVote.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3 (A), the grid):
  two votes at a point agree when the row and column tests of their grid pass. Points are moved with aff
  (x + c h); for lists of equal length aff composes (aff_aff), commutes in two directions (aff_comm) and is the
  identity for c = 0 (aff_zero_c). The vote of (h, t0) at y is the interpolation at t0 of f on the line through y in
  direction h with base y − t0 h (vote). On the grid z_ij = y + (t_i − t0) h1 + (t_j − s0) h2 the row tests (base
  y + (t_i − t0) h1 − s0 h2, direction h2, parameter s0) and the column tests (base y + (t_j − s0) h2 − t0 h1,
  direction h1, parameter t0) all passing give vote (h1, t0) = vote (h2, s0) (grid_vote, by grid_swap).
    testOK, testOK_eq, vote, aff_aff, aff_zero_c, aff_comm, aff_eqc, vote_eq, row_val, col_val, grid_vote
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGridSwap

namespace LibAccGridVote
open DetChain LibRing LibPoly LibKumTower LibAccMultiLine LibAccAxisPoly LibAccAffBij LibAccIdTest LibAccGridSwap

variable {R : Type} (F : FFData R)

theorem aff_aff (a c : R) : ∀ w h : List R, w.length = h.length → aff F (aff F w a h) c h = aff F w (F.K.add a c) h
  | [], [], _ => rfl
  | [], _ :: _, e => nomatch e
  | _ :: _, [], e => nomatch e
  | w0 :: w, h0 :: h, e => by
    show F.K.add (F.K.add w0 (F.K.mul a h0)) (F.K.mul c h0) :: aff F (aff F w a h) c h =
      F.K.add w0 (F.K.mul (F.K.add a c) h0) :: aff F w (F.K.add a c) h
    rw [aff_aff a c w h (Nat.succ.inj e)]
    have q : F.K.add (F.K.add w0 (F.K.mul a h0)) (F.K.mul c h0) = F.K.add w0 (F.K.mul (F.K.add a c) h0) := by lib_ring
    rw [q]

theorem aff_zero_c : ∀ w h : List R, w.length = h.length → aff F w F.K.zero h = w
  | [], [], _ => rfl
  | [], _ :: _, e => nomatch e
  | _ :: _, [], e => nomatch e
  | w0 :: w, h0 :: h, e => by
    show F.K.add w0 (F.K.mul F.K.zero h0) :: aff F w F.K.zero h = w0 :: w
    rw [aff_zero_c w h (Nat.succ.inj e)]
    have q : F.K.add w0 (F.K.mul F.K.zero h0) = w0 := by lib_ring
    rw [q]

theorem aff_comm (a c : R) : ∀ w h1 h2 : List R, w.length = h1.length → w.length = h2.length →
    aff F (aff F w a h1) c h2 = aff F (aff F w c h2) a h1
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, e, _ => nomatch e
  | [], [], _ :: _, _, e => nomatch e
  | _ :: _, [], _, e, _ => nomatch e
  | _ :: _, _ :: _, [], _, e => nomatch e
  | w0 :: w, x0 :: h1, y0 :: h2, e1, e2 => by
    show F.K.add (F.K.add w0 (F.K.mul a x0)) (F.K.mul c y0) :: aff F (aff F w a h1) c h2 =
      F.K.add (F.K.add w0 (F.K.mul c y0)) (F.K.mul a x0) :: aff F (aff F w c h2) a h1
    rw [aff_comm a c w h1 h2 (Nat.succ.inj e1) (Nat.succ.inj e2)]
    have q : F.K.add (F.K.add w0 (F.K.mul a x0)) (F.K.mul c y0) = F.K.add (F.K.add w0 (F.K.mul c y0)) (F.K.mul a x0) := by
      lib_ring
    rw [q]

theorem aff_eqc (w h : List R) (a a' : R) (e : a = a') : aff F w a h = aff F w a' h := by rw [e]

/-- The interpolation test at base b, direction h, parameter s. -/
def testOK (ts : List R) (f : List R → R) (b h : List R) (s : R) : Bool :=
  match F.dec (f (aff F b s h)) (corrV F ts (fun u => f (aff F b u h)) s ts) with
  | isTrue _ => true
  | isFalse _ => false

theorem testOK_eq (ts : List R) (f : List R → R) (b h : List R) (s : R) (hok : testOK F ts f b h s = true) :
    f (aff F b s h) = corrV F ts (fun u => f (aff F b u h)) s ts := by
  revert hok
  unfold testOK
  cases F.dec (f (aff F b s h)) (corrV F ts (fun u => f (aff F b u h)) s ts) with
  | isTrue e => intro _; exact e
  | isFalse _ => intro h; exact nomatch h

/-- The vote of (h, t0) at y. -/
def vote (ts : List R) (f : List R → R) (y h : List R) (t0 : R) : R :=
  corrV F ts (fun u => f (aff F (aff F y (F.K.neg t0) h) u h)) t0 ts

theorem vote_eq (ts : List R) (f : List R → R) (y h : List R) (t0 : R) (hl : y.length = h.length) :
    vote F ts f y h t0 = lsum F.K ts (fun ti => F.K.mul (ev F.K (lagB F ts ti) t0) (f (aff F y (sub F.K ti t0) h))) := by
  unfold vote
  rw [corrV_lsum]
  exact lsum_congr F.K _ _ ts (fun ti _ => by
    rw [aff_aff F _ _ y h hl, aff_eqc F y h (F.K.add (F.K.neg t0) ti) (sub F.K ti t0) (by unfold sub; lib_ring)])

/-- Row test i: the row value is the s0-combination of its grid row. -/
theorem row_val (ts : List R) (f : List R → R) (y h1 h2 : List R) (t0 s0 ti : R)
    (l1 : y.length = h1.length) (l2 : y.length = h2.length)
    (hok : testOK F ts f (aff F (aff F y (sub F.K ti t0) h1) (F.K.neg s0) h2) h2 s0 = true) :
    f (aff F y (sub F.K ti t0) h1) = lsum F.K ts (fun tj => F.K.mul (ev F.K (lagB F ts tj) s0)
      (f (aff F (aff F y (sub F.K ti t0) h1) (sub F.K tj s0) h2))) := by
  have lw : (aff F y (sub F.K ti t0) h1).length = h2.length := by rw [len_aff, ← l1, l2]
  have h := testOK_eq F ts f _ h2 s0 hok
  rw [aff_aff F _ _ _ h2 lw, aff_eqc F _ h2 (F.K.add (F.K.neg s0) s0) F.K.zero (by lib_ring), aff_zero_c F _ h2 lw,
    corrV_lsum] at h
  rw [h]
  exact lsum_congr F.K _ _ ts (fun tj _ => by
    rw [aff_aff F _ _ _ h2 lw, aff_eqc F _ h2 (F.K.add (F.K.neg s0) tj) (sub F.K tj s0) (by unfold sub; lib_ring)])

/-- **Grid: passing row and column tests make two votes agree.** -/
theorem grid_vote (ts : List R) (f : List R → R) (y h1 h2 : List R) (t0 s0 : R)
    (l1 : y.length = h1.length) (l2 : y.length = h2.length)
    (hr : ∀ ti, ti ∈ ts → testOK F ts f (aff F (aff F y (sub F.K ti t0) h1) (F.K.neg s0) h2) h2 s0 = true)
    (hc : ∀ tj, tj ∈ ts → testOK F ts f (aff F (aff F y (sub F.K tj s0) h2) (F.K.neg t0) h1) h1 t0 = true) :
    vote F ts f y h1 t0 = vote F ts f y h2 s0 := by
  rw [vote_eq F ts f y h1 t0 l1, vote_eq F ts f y h2 s0 l2]
  refine grid_swap F.K ts (fun ti => ev F.K (lagB F ts ti) t0) (fun tj => ev F.K (lagB F ts tj) s0)
    (fun ti => f (aff F y (sub F.K ti t0) h1)) (fun tj => f (aff F y (sub F.K tj s0) h2))
    (fun ti tj => f (aff F (aff F y (sub F.K ti t0) h1) (sub F.K tj s0) h2))
    (fun ti hi => row_val F ts f y h1 h2 t0 s0 ti l1 l2 (hr ti hi)) (fun tj hj => ?_)
  have h := row_val F ts f y h2 h1 s0 t0 tj l2 l1 (hc tj hj)
  rw [h]
  exact lsum_congr F.K _ _ ts (fun ti _ => by rw [aff_comm F _ _ y h2 h1 l2 l1])

end LibAccGridVote

#print axioms LibAccGridVote.aff_aff
#print axioms LibAccGridVote.aff_zero_c
#print axioms LibAccGridVote.aff_comm
#print axioms LibAccGridVote.aff_eqc
#print axioms LibAccGridVote.testOK_eq
#print axioms LibAccGridVote.vote_eq
#print axioms LibAccGridVote.row_val
#print axioms LibAccGridVote.grid_vote
