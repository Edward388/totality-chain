/-
  T330 piece 2315. found/Pnp2315 -- the 0-1 principle: Batcher's sort sorts every list (cell 3, (S1') (ii)).

  thr a sends x to 0 when x < a and to 1 otherwise; it is monotone. If every threshold image of a list o is a sorted
  0-1 list blk z w, then o is sorted (sorted_of_thr): a descent y < x in o would give the neighbours 1, 0 under thr x,
  which no blk z w has. For o = srtB k l, every threshold image is srtB k (map (thr a) l) (Pnp2312.srtB_mono), a
  sorted 0-1 list by Pnp2314.srtB_01. Hence srtB k l is sorted for every list of length 2^k (srtB_sorted).
    * leb, sortedB, thr, thr_mono, IsBlk, blk_tail, blk_no10, len_mapL, b01_thr, sorted_of_thr, srtB_sorted.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2312
import found.Pnp2314

namespace Found.Pnp2315

set_option autoImplicit false

open Found.Pnp2310 (ltb ltb_lt lt_ltb)
open Found.Pnp2311 (srtB)
open Found.Pnp2312 (Mono mapL ltb_false srtB_mono)
open Found.Pnp2313 (rep blk)
open Found.Pnp2314 (b01 srtB_01)

def leb (a b : Nat) : Bool := !(ltb b a)

def sortedB : List Nat -> Bool
  | [] => true
  | [_] => true
  | a :: b :: l => leb a b && sortedB (b :: l)

def thr (a x : Nat) : Nat := match ltb x a with | true => 0 | false => 1

theorem thr_mono (a : Nat) : Mono (thr a) := by
  intro x y hxy
  show (match ltb x a with | true => 0 | false => 1) <= (match ltb y a with | true => 0 | false => 1)
  cases hx : ltb x a with
  | true => exact Nat.zero_le _
  | false =>
    have hax : a <= x := ltb_false x a hx
    cases hy : ltb y a with
    | true => exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hax hxy) (ltb_lt y a hy)) (Nat.lt_irrefl a)
    | false => exact Nat.le_refl 1

def IsBlk (l : List Nat) : Prop := Exists fun z => Exists fun w => l = blk z w

theorem blk_tail (x : Nat) (t : List Nat) (h : IsBlk (x :: t)) : IsBlk t := by
  have ⟨z, w, e⟩ := h
  cases z with
  | succ z =>
    have e' : x :: t = 0 :: blk z w := e
    exact Exists.intro z (Exists.intro w (List.cons.inj e').2)
  | zero =>
    cases w with
    | zero => cases e
    | succ w =>
      have e' : x :: t = 1 :: blk 0 w := e
      exact Exists.intro 0 (Exists.intro w (List.cons.inj e').2)

theorem blk_no10 (t : List Nat) (h : IsBlk (1 :: 0 :: t)) : False := by
  have ⟨z, w, e⟩ := h
  cases z with
  | succ z =>
    have e' : 1 :: 0 :: t = 0 :: blk z w := e
    cases (List.cons.inj e').1
  | zero =>
    cases w with
    | zero => cases e
    | succ w =>
      cases w with
      | zero => cases e
      | succ w =>
        have e' : 1 :: 0 :: t = 1 :: 1 :: rep 1 w := e
        cases (List.cons.inj (List.cons.inj e').2).1

theorem len_mapL (f : Nat -> Nat) : forall l : List Nat, (mapL f l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_mapL f l)

theorem b01_thr (a : Nat) : forall l : List Nat, b01 (mapL (thr a) l) = true
  | [] => rfl
  | x :: l => by
    show b01 ((match ltb x a with | true => 0 | false => 1) :: mapL (thr a) l) = true
    cases ltb x a with
    | true => exact b01_thr a l
    | false => exact b01_thr a l

theorem sorted_of_thr : forall o : List Nat, (forall a, IsBlk (mapL (thr a) o)) -> sortedB o = true
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, h => by
    have ih := sorted_of_thr (y :: rest) (fun a => blk_tail _ _ (h a))
    show (leb x y && sortedB (y :: rest)) = true
    rw [ih]
    cases hyx : ltb y x with
    | false =>
      show (!(ltb y x) && true) = true
      rw [hyx]
      rfl
    | true =>
      have hb := h x
      have e1 : thr x x = 1 := by
        show (match ltb x x with | true => 0 | false => 1) = 1
        rw [ltb_false_self x]
      have e2 : thr x y = 0 := by
        show (match ltb y x with | true => 0 | false => 1) = 0
        rw [hyx]
      have hb' : IsBlk (thr x x :: thr x y :: mapL (thr x) rest) := hb
      rw [e1, e2] at hb'
      exact (blk_no10 _ hb').elim
where
  ltb_false_self (x : Nat) : ltb x x = false := by
    cases h : ltb x x with
    | false => rfl
    | true => exact absurd (ltb_lt x x h) (Nat.lt_irrefl x)

/-- Batcher's sort sorts every list of length 2^k. -/
theorem srtB_sorted (k : Nat) (l : List Nat) (hl : l.length = 2 ^ k) : sortedB (srtB k l) = true :=
  sorted_of_thr _ (fun a => by
    rw [<- srtB_mono (thr a) (thr_mono a) k l,
      srtB_01 k _ (b01_thr a l) ((len_mapL _ _).trans hl)]
    exact Exists.intro _ (Exists.intro _ rfl))

end Found.Pnp2315
#print axioms Found.Pnp2315.leb
#print axioms Found.Pnp2315.sortedB
#print axioms Found.Pnp2315.thr
#print axioms Found.Pnp2315.thr_mono
#print axioms Found.Pnp2315.IsBlk
#print axioms Found.Pnp2315.blk_tail
#print axioms Found.Pnp2315.blk_no10
#print axioms Found.Pnp2315.len_mapL
#print axioms Found.Pnp2315.b01_thr
#print axioms Found.Pnp2315.sorted_of_thr
#print axioms Found.Pnp2315.srtB_sorted
