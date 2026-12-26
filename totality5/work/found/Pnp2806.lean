/-
  T330 piece 2806. found/Pnp2806 -- H67 path (i), piece K6f-22c: one seed list for every table.
  The list qbL of all pairs (q, b), q from pairsW pts t0 and b any bit list as long as the points of q, is passed to
  thr_word (Pnp2644) with the counted sets SxB (Pnp2803). This gives seed words g that are right on every (q, b)
  (seeds_all), under the count condition |qbL| 2^kk < (2^c)^hh. By Sx_B the same g is right on the pairs met for
  every table f (hg_all), so approx_rounds_of (Pnp2805) gives the round bound for all tables with one g
  (approx_roundsU).
    * qbL, mem_app_l, mem_app_r, mem_mapP, mem_qbL, len_SxB, d_SxB, seeds_all, hg_all, approx_roundsU.
  CIC dependence: none.
-/
import found.Pnp2805
namespace Found.Pnp2806
set_option autoImplicit false
open Found.Pnp8 (InL allBits)
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Owf1 (count beqL)
open Found.Owf8 (sumL)
open Found.Pnp2591 (wcnt)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2641 (Ec good_round)
open Found.Pnp2644 (hitZ thr_word)
open Found.Pnp2646 (cntB)
open Found.Pnp2654 (dumL counter_bounds)
open Found.Pnp2655 (DomW pairsW)
open Found.Pnp2656 (idxL)

open Found.Pnp2658 (Sx)
open Found.Pnp2803 (SxB)

abbrev QP := Prod (List (List Bool)) (List Bool)

/-- All pairs of a point pair with a value list for its points. -/
def qbL : List QP -> List (Prod QP (List Bool))
  | [] => []
  | q :: qs => (allBits (q.1 ++ [q.2]).length).map (fun b => (q, b)) ++ qbL qs

theorem mem_app_l {A : Type} (a : A) : forall (l m : List A), List.Mem a l -> List.Mem a (l ++ m)
  | _ :: _, _, .head _ => .head _
  | _ :: l, m, .tail _ h => .tail _ (mem_app_l a l m h)

theorem mem_app_r {A : Type} (a : A) : forall (l m : List A), List.Mem a m -> List.Mem a (l ++ m)
  | [], _, h => h
  | _ :: l, m, h => .tail _ (mem_app_r a l m h)

theorem mem_mapP {A B : Type} (F : A -> B) (a : A) : forall l : List A, List.Mem a l -> List.Mem (F a) (l.map F)
  | _ :: _, .head _ => .head _
  | _ :: l, .tail _ h => .tail _ (mem_mapP F a l h)

theorem mem_qbL (q : QP) (b : List Bool) (hb : b.length = (q.1 ++ [q.2]).length) : forall qs : List QP, List.Mem q qs ->
    List.Mem (q, b) (qbL qs)
  | _ :: _, .head _ => mem_app_l _ _ _ (mem_mapP (fun b => (q, b)) b _ (Found.Pnp2668.mem_allBits _ b hb))
  | _ :: qs, .tail _ h => mem_app_r _ _ _ (mem_qbL q b hb qs h)

theorem len_SxB (R : List (Prod (List NG) Nat)) (l w : Nat) (qb : Prod QP (List Bool)) :
    forall z, InL z (SxB R l w qb) -> z.length = l * w + 1 :=
  Found.Pnp2654.len_dum _ l w (Found.Pnp2656.len_idx w _ 0 R)

theorem d_SxB (R : List (Prod (List NG) Nat)) (l w : Nat) (hR : R.length ≤ pow2 w) (qb : Prod QP (List Bool)) :
    sumL (fun z => count (fun z' => beqL z' z) (SxB R l w qb)) (SxB R l w qb) = count (fun _ => true) (SxB R l w qb) := by
  show sumL (fun z => count (fun z' => beqL z' z) (Found.Pnp2654.dumL (Found.Pnp2656.idxL w (Found.Pnp2803.rightB (qb.1.1 ++ [qb.1.2]) qb.2) 0 R) l w))
    (Found.Pnp2654.dumL (Found.Pnp2656.idxL w (Found.Pnp2803.rightB (qb.1.1 ++ [qb.1.2]) qb.2) 0 R) l w) =
    count (fun _ => true) (Found.Pnp2654.dumL (Found.Pnp2656.idxL w (Found.Pnp2803.rightB (qb.1.1 ++ [qb.1.2]) qb.2) 0 R) l w)
  rw [Found.Pnp2654.d_dum _ l w (Found.Pnp2656.len_idx w _ 0 R), Found.Pnp2654.cnt_dum, Found.Pnp2656.d_idx w _ R hR]

/-- **Seed words right on every pair and every value list.** -/
theorem seeds_all (R : List (Prod (List NG) Nat)) (l w c M kk hh : Nat) (hc : 1 ≤ c) (hw : R.length ≤ pow2 w)
    (qs : List QP) (hkk : kk + 1 = hh + hh) (hNN : (qbL qs).length * 2 ^ kk < pow2 c ^ hh) :
    Exists fun g : Nat -> List (List Bool) => forall m, m < M -> (g m).length = kk /\
      (forall z, List.Mem z (g m) -> List.Mem z (allBits (m * (l * w + 1) + m))) /\
      forall qb, List.Mem qb (qbL qs) ->
        (pow2 m * pow2 c ≤ count (fun _ => true) (SxB R l w qb) -> Nat.ble hh (wcnt (hitZ m (l * w + 1) (SxB R l w qb)) (g m)) = true) /\
        (count (fun _ => true) (SxB R l w qb) * pow2 c ≤ pow2 m -> Nat.ble hh (wcnt (hitZ m (l * w + 1) (SxB R l w qb)) (g m)) = false) :=
  Found.Pnp2658.seeds_fn _ (fun m => Found.Pnp2644.thr_word (SxB R l w) m (l * w + 1) c hc (fun qb => len_SxB R l w qb)
    (fun qb => d_SxB R l w hw qb) (qbL qs) kk hh hkk hNN) [] M

/-- **The same seeds are right on the pairs met for every table.** -/
theorem hg_all (R : List (Prod (List NG) Nat)) (l w c M kk hh : Nat) (pts : List (List Bool)) (t0 : Nat)
    (g : Nat -> List (List Bool))
    (hg : forall m, m < M -> (g m).length = kk /\
      (forall z, List.Mem z (g m) -> List.Mem z (allBits (m * (l * w + 1) + m))) /\
      forall qb, List.Mem qb (qbL (pairsW pts t0)) ->
        (pow2 m * pow2 c ≤ count (fun _ => true) (SxB R l w qb) -> Nat.ble hh (wcnt (hitZ m (l * w + 1) (SxB R l w qb)) (g m)) = true) /\
        (count (fun _ => true) (SxB R l w qb) * pow2 c ≤ pow2 m -> Nat.ble hh (wcnt (hitZ m (l * w + 1) (SxB R l w qb)) (g m)) = false))
    (f : List Bool -> Bool) :
    forall m, m < M -> (g m).length = kk /\ (forall z, List.Mem z (g m) -> List.Mem z (allBits (m * (l * w + 1) + m))) /\
      forall q, List.Mem q (pairsW pts t0) ->
        (pow2 m * pow2 c ≤ count (fun _ => true) (Sx f R l w q) -> Nat.ble hh (wcnt (hitZ m (l * w + 1) (Sx f R l w q)) (g m)) = true) /\
        (count (fun _ => true) (Sx f R l w q) * pow2 c ≤ pow2 m -> Nat.ble hh (wcnt (hitZ m (l * w + 1) (Sx f R l w q)) (g m)) = false) := by
  intro m hm
  obtain ⟨h1, h2, h3⟩ := hg m hm
  refine ⟨h1, h2, fun q hq => ?_⟩
  rw [Found.Pnp2803.Sx_B f R l w q]
  exact h3 _ (mem_qbL q _ (Found.Pnp2803.len_map' f _) _ hq)

/-- **One seed choice gives the round bound for every table.** -/
theorem approx_roundsU (n s k h E : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (l w c M kk hh t0 : Nat) (hc : 1 ≤ c) (hw : R.length ≤ pow2 w)
    (hkk : kk + 1 = hh + hh) (hNN : (qbL (pairsW pts t0)).length * 2 ^ kk < pow2 c ^ hh)
    (hM : (R.length ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 : List Bool) :
    Exists fun g : Nat -> List (List Bool) => forall f : List Bool -> Bool,
      (forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y) ->
      2 ^ t0 * Ec f R (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (fun y =>
          pow2 (cntB (fun m => cond (Nat.ble (m + 1) M)
            (Nat.ble hh (wcnt (hitZ m (l * w + 1) (Sx f R l w (ps, y))) (g m))) false) M) * pow2 c) y0 pts) t0 []) ^ l
        + 2 * (pow2 c * pow2 c * 2) ≤ R.length ^ l + 2 * (pow2 c * pow2 c * 2) * 2 ^ t0 := by
  obtain ⟨g, hg⟩ := seeds_all R l w c M kk hh hc hw (pairsW pts t0) hkk hNN
  exact ⟨g, fun f hno => Found.Pnp2805.approx_rounds_of n s k h E R hR f pts hpts hkh hN hno l w c M kk hh t0 hc hM hb y0 g
    (hg_all R l w c M kk hh pts t0 g hg f)⟩

end Found.Pnp2806

#print axioms Found.Pnp2806.mem_app_l
#print axioms Found.Pnp2806.mem_app_r
#print axioms Found.Pnp2806.mem_mapP
#print axioms Found.Pnp2806.mem_qbL
#print axioms Found.Pnp2806.len_SxB
#print axioms Found.Pnp2806.d_SxB
#print axioms Found.Pnp2806.seeds_all
#print axioms Found.Pnp2806.hg_all
#print axioms Found.Pnp2806.approx_roundsU
