/-
  T330 piece 740. found/Pnp740 -- the skeleton of the block graph as data (route (a)-2, step (v'):
  the guessed heights that fix the predecessors).

  A skeleton entry is a list of pairs (beta, tl) for the registers r < k: the bottom of the window
  of register r at the start of the block and the length of the window. skT gives the true entry of
  block w (beta_w and |top b u_w|), as a list so that skeletons are compared without function
  extensionality. touchH reads "block m touched segment s" off a skeleton; on the true skeleton it
  is touchS (touchH_true). lastB depends only on its predicate below j (lastB_congr), so the last
  toucher computed from a skeleton depends only on the skeleton before w (lastH_loc).
    * nthP, skL, skT, touchH; nthP_skL, touchH_true, lastB_congr, lastH_loc, lastH_true.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp714

namespace Found.Pnp740

open Found.Pnp20 (Ins Cfg)
open Found.Pnp671 (top)
open Found.Pnp692 (lastB)
open Found.Pnp701 (St)
open Found.Pnp702 (touchS)
open Found.Pnp714 (beta)

def nthP : List (Prod Nat Nat) -> Nat -> Prod Nat Nat
  | [], _ => (0, 0)
  | x :: _, 0 => x
  | _ :: l, i + 1 => nthP l i

def skL (f : Nat -> Prod Nat Nat) : Nat -> List (Prod Nat Nat)
  | 0 => []
  | k + 1 => skL f k ++ [f k]

theorem nthP_app_l : forall (A B : List (Prod Nat Nat)) (i : Nat), i < A.length -> nthP (A ++ B) i = nthP A i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, i + 1, h => nthP_app_l A B i (Nat.lt_of_succ_lt_succ h)

theorem nthP_app_r : forall (A : List (Prod Nat Nat)) (x : Prod Nat Nat), nthP (A ++ [x]) A.length = x
  | [], _ => rfl
  | _ :: A, x => nthP_app_r A x

theorem skL_len (f : Nat -> Prod Nat Nat) : forall k, (skL f k).length = k
  | 0 => rfl
  | k + 1 => by
    show (skL f k ++ [f k]).length = k + 1
    rw [Found.Pnp668.len_app, skL_len f k]
    rfl

theorem nthP_skL (f : Nat -> Prod Nat Nat) : forall k r, r < k -> nthP (skL f k) r = f r
  | 0, r, h => absurd h (Nat.not_lt_zero r)
  | k + 1, r, h => by
    show nthP (skL f k ++ [f k]) r = f r
    cases Nat.lt_or_ge r k with
    | inl hl => rw [nthP_app_l _ _ r (by rw [skL_len]; exact hl)]; exact nthP_skL f k r hl
    | inr hg =>
      have e : r = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      have q := nthP_app_r (skL f k) (f k)
      rw [skL_len] at q
      rw [e, q]

/-- The true skeleton entry of block w. -/
def skT (p : List Ins) (b : Nat) (c : Cfg) (k w : Nat) : List (Prod Nat Nat) :=
  skL (fun r => (beta p b c r w, (top b ((St p b c w).regs r)).length)) k

/-- Block m touched segment s of register r, read off a skeleton. -/
def touchH (b : Nat) (H : Nat -> List (Prod Nat Nat)) (r s m : Nat) : Bool :=
  !(Nat.ble (s * b + b) (nthP (H m) r).1)

theorem touchH_true (p : List Ins) (b : Nat) (c : Cfg) (k r s m : Nat) (hr : r < k) :
    touchH b (skT p b c k) r s m = touchS p b c r s m := by
  show (!(Nat.ble (s * b + b) (nthP (skT p b c k m) r).1)) = _
  rw [show skT p b c k m = skL _ k from rfl, nthP_skL _ k r hr]
  rfl

theorem lastB_congr (p q : Nat -> Bool) : forall j, (forall i, i < j -> p i = q i) -> lastB p j = lastB q j
  | 0, _ => rfl
  | j + 1, h => by
    show (match p j with | true => some j | false => lastB p j) = (match q j with | true => some j | false => lastB q j)
    rw [h j (Nat.lt_succ_self j), lastB_congr p q j (fun i hi => h i (Nat.lt_succ_of_lt hi))]

/-- The last toucher read off a skeleton depends only on the skeleton before w. -/
theorem lastH_loc (b : Nat) (H H' : Nat -> List (Prod Nat Nat)) (r s w : Nat)
    (h : forall m, m < w -> H m = H' m) : lastB (touchH b H r s) w = lastB (touchH b H' r s) w :=
  lastB_congr _ _ w (fun i hi => by
    show (!(Nat.ble (s * b + b) (nthP (H i) r).1)) = (!(Nat.ble (s * b + b) (nthP (H' i) r).1))
    rw [h i hi])

theorem lastH_true (p : List Ins) (b : Nat) (c : Cfg) (k r s w : Nat) (hr : r < k) :
    lastB (touchH b (skT p b c k) r s) w = lastB (touchS p b c r s) w :=
  lastB_congr _ _ w (fun i _ => touchH_true p b c k r s i hr)

end Found.Pnp740

#print axioms Found.Pnp740.nthP_app_l
#print axioms Found.Pnp740.nthP_app_r
#print axioms Found.Pnp740.skL_len
#print axioms Found.Pnp740.nthP_skL
#print axioms Found.Pnp740.touchH_true
#print axioms Found.Pnp740.lastB_congr
#print axioms Found.Pnp740.lastH_loc
#print axioms Found.Pnp740.lastH_true
