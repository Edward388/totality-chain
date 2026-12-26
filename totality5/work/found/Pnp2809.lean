/-
  T330 piece 2809. found/Pnp2809 -- H67 path (i), piece K6f-22e: one seed list for every table on the live chain.
  The seed words are chosen once by thr_word (Pnp2644) over the list qbL (Pnp2806) of all pairs (q, b), with the
  counted sets SxC qb = dumL (CdB n s L qb) l L (seeds_allG; cdB_len and cdB_flat of Pnp2807 give the fixed length and
  no repeats). By CdW_B the same words are right on the pairs met for every table f with Cd = CdW n s L f
  (hg_allG), so approx_roundsG_of (Pnp2807) and small_of (Pnp2660) leave at most one consistent code after t0
  rounds, for every table with no small circuit, with one g (approx_oneU).
    * SxC, len_SxC, d_SxC, seeds_allG, hg_allG, approx_oneU.
  CIC dependence: none.
-/
import found.Pnp2808
namespace Found.Pnp2809
set_option autoImplicit false
open Found.Pnp8 (InL allBits)
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Owf1 (count beqL)
open Found.Owf8 (sumL)
open Found.Pnp2591 (wcnt)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2641 (Ec good_round)
open Found.Pnp2644 (hitZ thr_word)
open Found.Pnp2646 (cntB)
open Found.Pnp2654 (dumL counter_bounds)
open Found.Pnp2655 (DomW pairsW)
open Found.Pnp2658 (seeds_fn round_stepB)
open Found.Pnp2660 (small_of)
open Found.Pnp2662 (len_iterP len_fill rightAll_of mem_filt)
open Found.Pnp2640 (fill)

open Found.Pnp2663 (SxG)
open Found.Pnp2665 (CdW RW)
open Found.Pnp2806 (QP qbL)
open Found.Pnp2807 (CdB)

def SxC (n s L l : Nat) (qb : Prod QP (List Bool)) : List (List Bool) := dumL (CdB n s L qb) l L

theorem len_SxC (n s L l : Nat) (qb : Prod QP (List Bool)) : forall z, InL z (SxC n s L l qb) -> z.length = l * L + 1 :=
  Found.Pnp2654.len_dum _ l L (Found.Pnp2807.cdB_len n s L qb)

theorem d_SxC (n s L l : Nat) (qb : Prod QP (List Bool)) :
    sumL (fun z => count (fun z' => beqL z' z) (SxC n s L l qb)) (SxC n s L l qb) = count (fun _ => true) (SxC n s L l qb) := by
  show sumL (fun z => count (fun z' => beqL z' z) (dumL (CdB n s L qb) l L)) (dumL (CdB n s L qb) l L) =
    count (fun _ => true) (dumL (CdB n s L qb) l L)
  rw [Found.Pnp2654.d_dum _ l L (Found.Pnp2807.cdB_len n s L qb), Found.Pnp2654.cnt_dum,
    Found.Owf35.coll_flat _ (Found.Pnp2807.cdB_flat n s L qb)]

/-- **Seed words right on every pair and value list, live chain.** -/
theorem seeds_allG (n s L l c M kk hh : Nat) (hc : 1 ≤ c) (qs : List QP) (hkk : kk + 1 = hh + hh)
    (hNN : (qbL qs).length * 2 ^ kk < pow2 c ^ hh) :
    Exists fun g : Nat -> List (List Bool) => forall m, m < M -> (g m).length = kk /\
      (forall z, List.Mem z (g m) -> List.Mem z (allBits (m * (l * L + 1) + m))) /\
      forall qb, List.Mem qb (qbL qs) ->
        (pow2 m * pow2 c ≤ count (fun _ => true) (SxC n s L l qb) -> Nat.ble hh (wcnt (hitZ m (l * L + 1) (SxC n s L l qb)) (g m)) = true) /\
        (count (fun _ => true) (SxC n s L l qb) * pow2 c ≤ pow2 m -> Nat.ble hh (wcnt (hitZ m (l * L + 1) (SxC n s L l qb)) (g m)) = false) :=
  seeds_fn _ (fun m => thr_word (SxC n s L l) m (l * L + 1) c hc (fun qb => len_SxC n s L l qb)
    (fun qb => d_SxC n s L l qb) (qbL qs) kk hh hkk hNN) [] M

/-- **The same seeds are right on the pairs met for every table, live chain.** -/
theorem hg_allG (n s L l c M kk hh : Nat) (pts : List (List Bool)) (t0 : Nat) (g : Nat -> List (List Bool))
    (hg : forall m, m < M -> (g m).length = kk /\
      (forall z, List.Mem z (g m) -> List.Mem z (allBits (m * (l * L + 1) + m))) /\
      forall qb, List.Mem qb (qbL (pairsW pts t0)) ->
        (pow2 m * pow2 c ≤ count (fun _ => true) (SxC n s L l qb) -> Nat.ble hh (wcnt (hitZ m (l * L + 1) (SxC n s L l qb)) (g m)) = true) /\
        (count (fun _ => true) (SxC n s L l qb) * pow2 c ≤ pow2 m -> Nat.ble hh (wcnt (hitZ m (l * L + 1) (SxC n s L l qb)) (g m)) = false))
    (f : List Bool -> Bool) :
    forall m, m < M -> (g m).length = kk /\ (forall z, List.Mem z (g m) -> List.Mem z (allBits (m * (l * L + 1) + m))) /\
      forall q, List.Mem q (pairsW pts t0) ->
        (pow2 m * pow2 c ≤ count (fun _ => true) (SxG (CdW n s L f) l L q) -> Nat.ble hh (wcnt (hitZ m (l * L + 1) (SxG (CdW n s L f) l L q)) (g m)) = true) /\
        (count (fun _ => true) (SxG (CdW n s L f) l L q) * pow2 c ≤ pow2 m -> Nat.ble hh (wcnt (hitZ m (l * L + 1) (SxG (CdW n s L f) l L q)) (g m)) = false) := by
  intro m hm
  obtain ⟨h1, h2, h3⟩ := hg m hm
  refine ⟨h1, h2, fun q hq => ?_⟩
  have e : SxG (CdW n s L f) l L q = SxC n s L l (q, (q.1 ++ [q.2]).map f) := by
    show dumL (CdW n s L f q) l L = dumL (CdB n s L (q, (q.1 ++ [q.2]).map f)) l L
    rw [Found.Pnp2807.CdW_B n s L f q]
  rw [e]
  exact h3 _ (Found.Pnp2806.mem_qbL q _ (Found.Pnp2803.len_map' f _) _ hq)

/-- **One seed choice leaves at most one consistent code for every hard table.** -/
theorem approx_oneU (n s k h E L : Nat) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M kk hh t0 : Nat) (hc : 1 ≤ c) (hkk : kk + 1 = hh + hh) (hNN : (qbL (pairsW pts t0)).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((RW n s L).length ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 : List Bool)
    (hRl : (RW n s L).length ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l) :
    Exists fun g : Nat -> List (List Bool) => forall f : List Bool -> Bool,
      (forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y) ->
      Ec f (RW n s L) (Found.Pnp2638.iterP (Found.Pnp2753.selG L c M hh l (CdW n s L f) y0 pts g) t0 []) ≤ 1 := by
  obtain ⟨g, hg⟩ := seeds_allG n s L l c M kk hh hc (pairsW pts t0) hkk hNN
  refine ⟨g, fun f hno => ?_⟩
  have hb1 : 1 ≤ pow2 c * pow2 c * 2 :=
    Nat.le_trans (Found.Owf1.pow2_pos c) (Nat.le_trans (Nat.le_mul_of_pos_right _ (Found.Owf1.pow2_pos c))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos 1)))
  exact small_of _ _ _ _ l hb1 hRl hl
    (Found.Pnp2807.approx_roundsG_of n s k h E (RW n s L) (fun V hV => Found.Pnp2665.rw_good n s L V hV) f pts hpts hkh hN hno
      l L c M kk hh t0 hc (CdW n s L f) (Found.Pnp2665.cd_cnt n s L f) hM hb y0 g (hg_allG n s L l c M kk hh pts t0 g hg f))

end Found.Pnp2809

#print axioms Found.Pnp2809.len_SxC
#print axioms Found.Pnp2809.d_SxC
#print axioms Found.Pnp2809.seeds_allG
#print axioms Found.Pnp2809.hg_allG
#print axioms Found.Pnp2809.approx_oneU
