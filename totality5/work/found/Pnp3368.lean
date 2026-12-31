/-
  T330 piece 3368. found/Pnp3368 -- H67 route (i), near-linear decider, step (c1): a round's choice as a scan of the table.
  The round keeps the least candidate (aminA of Pnp2636, the earlier one on ties) over the candidates cand y (f y) for
  the points y of allBits n in order. Here this choice is the first component of a left fold over the table bits
  map f (allBits n) whose state is (best, current point): scanP picks between the best and cand y b for the bit b of the
  table, then steps the point to nxB y = nthL (allBits |y|) (valF y + 1). The steps follow allBits n because the k-th
  point has length n and value k (len_nth, val_nth of Pnp2269), so allBits n is a chain of nxB (chain_all); a chain
  with a table of the same length gives the fold (amin_chain), and for allBits n with the table of f (amin_all).
  So a round reads each table bit once, in order, with a state of the size of one candidate and one point.
    * Chain, chain_of_nth, nxB, chain_all, pickA, zipC, scanP, amin_chain, zipC_map, amin_all.
  CIC dependence: none.
-/
import found.Pnp2269
import found.Pnp2636
import found.Pnp2549
import found.Pnp3088
namespace Found.Pnp3368
set_option autoImplicit false
open Found.Pnp8 (allBits)
open Found.Pnp2269 (nthL len_allB len_nth val_nth)
open Found.Pnp2260 (valF)

/-- consecutive entries are steps of nx. -/
def Chain {Y : Type} (nx : Y -> Y) : List Y -> Prop
  | [] => True
  | [_] => True
  | y :: y' :: l => nx y = y' /\ Chain nx (y' :: l)

theorem chain_of_nth (nx : List Bool -> List Bool) : forall l : List (List Bool),
    (forall k, k + 1 < l.length -> nx (nthL l k) = nthL l (k + 1)) -> Chain nx l
  | [], _ => True.intro
  | [_], _ => True.intro
  | _ :: y' :: l, h => And.intro (h 0 (Nat.succ_lt_succ (Nat.zero_lt_succ l.length)))
      (chain_of_nth nx (y' :: l) (fun k hk => h (k + 1) (Nat.succ_lt_succ hk)))

/-- the next point in the order of allBits. -/
def nxB (u : List Bool) : List Bool := nthL (allBits u.length) (valF u + 1)

theorem chain_all (n : Nat) : Chain nxB (allBits n) := by
  refine chain_of_nth nxB (allBits n) ?_
  intro k hk
  rw [len_allB] at hk
  have hk0 : k < 2 ^ n := Nat.lt_of_succ_lt hk
  show nthL (allBits (nthL (allBits n) k).length) (valF (nthL (allBits n) k) + 1) = nthL (allBits n) (k + 1)
  rw [len_nth n k hk0, val_nth n k hk0]

/-- keep the best, the earlier one on ties. -/
def pickA {X : Type} (A : X -> Nat) (a y : X) : X := cond (Nat.ble (A a) (A y)) a y

/-- the candidates of points and table bits. -/
def zipC {X Y : Type} (cand : Y -> Bool -> X) : List Y -> List Bool -> List X
  | [], _ => []
  | _ :: _, [] => []
  | y :: ys, b :: bs => cand y b :: zipC cand ys bs

/-- the scan of the table with the state (best, current point). -/
def scanP {X Y : Type} (pick : X -> X -> X) (cand : Y -> Bool -> X) (nx : Y -> Y) : X × Y -> List Bool -> X × Y
  | s, [] => s
  | s, b :: bs => scanP pick cand nx (pick s.1 (cand s.2 b), nx s.2) bs

/-- **the least candidate along a chain is the fold of the table.** -/
theorem amin_chain {X Y : Type} (A : X -> Nat) (cand : Y -> Bool -> X) (nx : Y -> Y) :
    forall (bs : List Bool) (a : X) (y : Y) (ys : List Y), Chain nx (y :: ys) -> bs.length = ys.length + 1 ->
      Found.Pnp2636.aminA A a (zipC cand (y :: ys) bs) = (scanP (pickA A) cand nx (a, y) bs).1
  | [], _, _, _, _, h => nomatch h
  | [_], _, _, [], _, _ => rfl
  | [_], _, _, _ :: _, _, h => nomatch Nat.succ.inj h
  | _ :: _ :: _, _, _, [], _, h => nomatch Nat.succ.inj h
  | b :: b' :: bs, a, y, y' :: ys, hc, h =>
    have e : nx y = y' := hc.1
    (amin_chain A cand nx (b' :: bs) (pickA A a (cand y b)) y' ys hc.2 (Nat.succ.inj h)).trans
      (congrArg (fun z => (scanP (pickA A) cand nx (pickA A a (cand y b), z) (b' :: bs)).1) e.symm)

theorem zipC_map {X Y : Type} (cand : Y -> Bool -> X) (f : Y -> Bool) :
    forall ys : List Y, zipC cand ys (ys.map f) = ys.map (fun y => cand y (f y))
  | [] => rfl
  | y :: ys => congrArg (List.cons (cand y (f y))) (zipC_map cand f ys)

/-- **a round over all points is one scan of the table of f.** -/
theorem amin_all {X : Type} (A : X -> Nat) (cand : List Bool -> Bool -> X) (f : List Bool -> Bool) (n : Nat) (a : X) :
    Found.Pnp2636.aminA A a ((allBits n).map (fun y => cand y (f y))) =
      (scanP (pickA A) cand nxB (a, nthL (allBits n) 0) ((allBits n).map f)).1 := by
  have hc := chain_all n
  have hl := len_allB n
  revert hc hl
  cases allBits n with
  | nil =>
    intro _ hl
    have h1 := Found.Pnp2549.one_le_pow2 n
    rw [<- hl] at h1
    exact absurd h1 (Nat.not_succ_le_zero 0)
  | cons y ys =>
    intro hc _
    rw [<- zipC_map cand f (y :: ys)]
    exact amin_chain A cand nxB ((y :: ys).map f) a y ys hc (Found.Pnp3088.map_len f (y :: ys))

end Found.Pnp3368

#print axioms Found.Pnp3368.chain_of_nth
#print axioms Found.Pnp3368.chain_all
#print axioms Found.Pnp3368.amin_chain
#print axioms Found.Pnp3368.zipC_map
#print axioms Found.Pnp3368.amin_all
