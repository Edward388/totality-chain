/-
  T330 piece 741. found/Pnp741 -- the predecessor lists of the guessed graph (route (a)-2, step (v'):
  the graph that the skeleton fixes, in a shape with fixed positions).

  For block j + 1 the list prH H (j + 1) is j followed, for each register r < k, by the last
  toucher (read off the skeleton H, Pnp740) of the two window segments segI beta and segI beta + 1
  of r, with j standing in when there is none; block 0 has no predecessors. Every entry is below the
  block (prH_lt), the list depends only on the skeleton up to the block (prH_loc), and entry
  1 + 2 r + i is the toucher of segment i of register r (nth_prH). Values are read by position:
  entry i of look g l is g applied to entry i of l (nth_look).
    * dflt, segT, prR, prH, nthN, nthA; dflt_lt, mem_app', prR_lt, prH_lt, prR_loc, prH_loc, nthN_app_l,
      nthN_app_r, two_r, bnd, prR_len, nth_prR, nth_prH, nth_look.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp740
import found.Pnp690

namespace Found.Pnp741

open Found.Pnp692 (lastB lastB_some)
open Found.Pnp707 (segI)
open Found.Pnp690 (look)
open Found.Pnp740 (nthP touchH lastH_loc)

def dflt : Option Nat -> Nat -> Nat
  | none, d => d
  | some w, _ => w

/-- The toucher of segment i (0 or 1) of the window of register r of block w, j standing in. -/
def segT (b : Nat) (H : Nat -> List (Prod Nat Nat)) (r i w j : Nat) : Nat :=
  dflt (lastB (touchH b H r (segI b (nthP (H w) r).1 + i)) w) j

def prR (b : Nat) (H : Nat -> List (Prod Nat Nat)) (w j : Nat) : Nat -> List Nat
  | 0 => []
  | r + 1 => prR b H w j r ++ [segT b H r 0 w j, segT b H r 1 w j]

def prH (b k : Nat) (H : Nat -> List (Prod Nat Nat)) : Nat -> List Nat
  | 0 => []
  | j + 1 => j :: prR b H (j + 1) j k

theorem dflt_lt (p : Nat -> Bool) (j : Nat) : dflt (lastB p (j + 1)) j < j + 1 := by
  cases h : lastB p (j + 1) with
  | none => exact Nat.lt_succ_self j
  | some w => exact (lastB_some p (j + 1) w h).1

theorem mem_app' {x : Nat} : forall (A B : List Nat), x ∈ A ++ B -> x ∈ A \/ x ∈ B
  | [], _, h => Or.inr h
  | _ :: A, B, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app' A B h' with
      | inl q => exact Or.inl (List.Mem.tail _ q)
      | inr q => exact Or.inr q

theorem prR_lt (b : Nat) (H : Nat -> List (Prod Nat Nat)) (j : Nat) : forall r x, x ∈ prR b H (j + 1) j r -> x < j + 1
  | 0, _, h => nomatch h
  | r + 1, x, h => by
    cases mem_app' _ _ h with
    | inl q => exact prR_lt b H j r x q
    | inr q =>
      cases q with
      | head => exact dflt_lt _ j
      | tail _ q2 =>
        cases q2 with
        | head => exact dflt_lt _ j
        | tail _ q3 => nomatch q3

theorem prH_lt (b k : Nat) (H : Nat -> List (Prod Nat Nat)) : forall w x, x ∈ prH b k H w -> x < w
  | 0, _, h => nomatch h
  | j + 1, x, h => by
    cases h with
    | head => exact Nat.lt_succ_self j
    | tail _ q => exact prR_lt b H j k x q

theorem prR_loc (b : Nat) (H H' : Nat -> List (Prod Nat Nat)) (w j : Nat) (h : forall m, m <= w -> H m = H' m) :
    forall r, prR b H w j r = prR b H' w j r
  | 0 => rfl
  | r + 1 => by
    show prR b H w j r ++ [segT b H r 0 w j, segT b H r 1 w j] = prR b H' w j r ++ [segT b H' r 0 w j, segT b H' r 1 w j]
    have hl : forall m, m < w -> H m = H' m := fun m hm => h m (Nat.le_of_lt hm)
    have e0 : segT b H r 0 w j = segT b H' r 0 w j := by
      show dflt (lastB (touchH b H r (segI b (nthP (H w) r).1 + 0)) w) j =
        dflt (lastB (touchH b H' r (segI b (nthP (H' w) r).1 + 0)) w) j
      rw [h w (Nat.le_refl w), lastH_loc b H H' r _ w hl]
    have e1 : segT b H r 1 w j = segT b H' r 1 w j := by
      show dflt (lastB (touchH b H r (segI b (nthP (H w) r).1 + 1)) w) j =
        dflt (lastB (touchH b H' r (segI b (nthP (H' w) r).1 + 1)) w) j
      rw [h w (Nat.le_refl w), lastH_loc b H H' r _ w hl]
    rw [prR_loc b H H' w j h r, e0, e1]

theorem prH_loc (b k : Nat) (H H' : Nat -> List (Prod Nat Nat)) : forall w, (forall m, m <= w -> H m = H' m) ->
    prH b k H w = prH b k H' w
  | 0, _ => rfl
  | j + 1, h => congrArg (List.cons j) (prR_loc b H H' (j + 1) j h k)

def nthN : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, i + 1 => nthN l i

def nthA {α : Type} (d : α) : List α -> Nat -> α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: l, i + 1 => nthA d l i

theorem nthN_app_l : forall (A B : List Nat) (i : Nat), i < A.length -> nthN (A ++ B) i = nthN A i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, i + 1, h => nthN_app_l A B i (Nat.lt_of_succ_lt_succ h)

theorem nthN_app_r : forall (A B : List Nat) (i : Nat), nthN (A ++ B) (A.length + i) = nthN B i
  | [], B, i => by show nthN B (0 + i) = nthN B i; rw [Nat.zero_add]
  | _ :: A, B, i => by
    show nthN (_ :: (A ++ B)) (A.length + 1 + i) = nthN B i
    rw [Nat.add_right_comm A.length 1 i]
    exact nthN_app_r A B i

theorem two_r (r : Nat) : r + r + 2 = r + 1 + (r + 1) := by
  show r + r + 2 = Nat.succ (r + 1 + r)
  rw [Nat.add_right_comm r 1 r]

theorem bnd (r k i : Nat) (hl : r < k) (hi : i < 2) : r + r + i < k + k := by
  have q : r + r + i < r + r + 2 := Nat.add_lt_add_left hi (r + r)
  rw [two_r] at q
  exact Nat.lt_of_lt_of_le q (Nat.add_le_add (Nat.succ_le_of_lt hl) (Nat.succ_le_of_lt hl))

theorem prR_len (b : Nat) (H : Nat -> List (Prod Nat Nat)) (w j : Nat) : forall r, (prR b H w j r).length = r + r
  | 0 => rfl
  | r + 1 => by
    show (prR b H w j r ++ [segT b H r 0 w j, segT b H r 1 w j]).length = r + 1 + (r + 1)
    rw [Found.Pnp668.len_app, prR_len b H w j r]
    exact two_r r

theorem nth_prR (b : Nat) (H : Nat -> List (Prod Nat Nat)) (w j : Nat) : forall k r i, r < k -> i < 2 ->
    nthN (prR b H w j k) (r + r + i) = segT b H r i w j
  | 0, r, _, h, _ => absurd h (Nat.not_lt_zero r)
  | k + 1, r, i, h, hi => by
    show nthN (prR b H w j k ++ [segT b H k 0 w j, segT b H k 1 w j]) (r + r + i) = segT b H r i w j
    cases Nat.lt_or_ge r k with
    | inl hl =>
      rw [nthN_app_l _ _ _ (by rw [prR_len]; exact bnd r k i hl hi)]
      exact nth_prR b H w j k r i hl hi
    | inr hg =>
      have e : r = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]
      have q := nthN_app_r (prR b H w j k) [segT b H k 0 w j, segT b H k 1 w j] i
      rw [prR_len] at q
      rw [q]
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i => exact absurd hi (fun hh => Nat.not_succ_le_zero i (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hh)))

theorem nth_prH (b k : Nat) (H : Nat -> List (Prod Nat Nat)) (j r i : Nat) (hr : r < k) (hi : i < 2) :
    nthN (prH b k H (j + 1)) (r + r + i + 1) = segT b H r i (j + 1) j :=
  nth_prR b H (j + 1) j k r i hr hi

theorem nth_look {α : Type} (d : α) (g : Nat -> α) : forall (l : List Nat) (i : Nat), i < l.length ->
    nthA d (look g l) i = g (nthN l i)
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nth_look d g l i (Nat.lt_of_succ_lt_succ h)

end Found.Pnp741

#print axioms Found.Pnp741.dflt_lt
#print axioms Found.Pnp741.mem_app'
#print axioms Found.Pnp741.prR_lt
#print axioms Found.Pnp741.prH_lt
#print axioms Found.Pnp741.prR_loc
#print axioms Found.Pnp741.prH_loc
#print axioms Found.Pnp741.nthN_app_l
#print axioms Found.Pnp741.nthN_app_r
#print axioms Found.Pnp741.two_r
#print axioms Found.Pnp741.bnd
#print axioms Found.Pnp741.prR_len
#print axioms Found.Pnp741.nth_prR
#print axioms Found.Pnp741.nth_prH
#print axioms Found.Pnp741.nth_look
