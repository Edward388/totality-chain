/-
  T330 piece 2829. found/Pnp2829 -- H67 path (i), piece K6f-23f6a: the seed lists come with their sizes too.
  The size bound of the round circuit (Pnp2745.thr_GV) asks that each seed list g m has at most Tb words. The seeds of
  seeds_allG (Pnp2809) have exactly kk words at m < M, and the cut list gT (Pnp2826) is empty from M on, so it has at
  most kk words at every m. approx_oneUL, good_setWQUL and gap_noUL are approx_oneUT, good_setWQUT and gap_noUT
  (Pnp2824) with this size fact added; gap_noUAL is gap_noUA (Pnp2826) with it.
    * approx_oneUL, good_setWQUL, gap_noUL, gT_len, gap_noUAL.
  CIC dependence: none.
-/
import found.Pnp2828
namespace Found.Pnp2829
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
open Found.Pnp2641 (Ec)
open Found.Pnp2644 (hitZ)
open Found.Pnp2655 (pairsW)
open Found.Pnp2753 (selG)
open Found.Pnp2806 (qbL)
open Found.Pnp2809 (seeds_allG hg_allG)
open Found.Pnp2660 (small_of)

theorem approx_oneUL (n s k h E L : Nat) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M kk hh t0 : Nat) (hc : 1 ≤ c) (hkk : kk + 1 = hh + hh) (hNN : (qbL (pairsW pts t0)).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((RW n s L).length ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 : List Bool)
    (hRl : (RW n s L).length ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l) :
    Exists fun g : Nat -> List (List Bool) => (forall m, m < M -> (g m).length = kk /\ forall z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) /\ forall f : List Bool -> Bool,
      (forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y) ->
      Ec f (RW n s L) (Found.Pnp2638.iterP (Found.Pnp2753.selG L c M hh l (CdW n s L f) y0 pts g) t0 []) ≤ 1 := by
  obtain ⟨g, hg⟩ := seeds_allG n s L l c M kk hh hc (pairsW pts t0) hkk hNN
  refine ⟨g, fun m hm => ⟨(hg m hm).1, fun z hz => Found.Pnp8.allBits_len _ z (Found.Pnp193.inL_of_mem z _ ((hg m hm).2.1 z hz))⟩, fun f hno => ?_⟩
  have hb1 : 1 ≤ pow2 c * pow2 c * 2 :=
    Nat.le_trans (Found.Owf1.pow2_pos c) (Nat.le_trans (Nat.le_mul_of_pos_right _ (Found.Owf1.pow2_pos c))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos 1)))
  exact small_of _ _ _ _ l hb1 hRl hl
    (Found.Pnp2807.approx_roundsG_of n s k h E (RW n s L) (fun V hV => Found.Pnp2665.rw_good n s L V hV) f pts hpts hkh hN hno
      l L c M kk hh t0 hc (CdW n s L f) (Found.Pnp2665.cd_cnt n s L f) hM hb y0 g (hg_allG n s L l c M kk hh pts t0 g hg f))

theorem good_setWQUL (n k h E s0 L : Nat) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M kk hh t0 : Nat) (hc : 1 ≤ c) (hkk : kk + 1 = hh + hh) (hNN : (qbL (pairsW pts t0)).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((2 ^ L) ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 d : List Bool)
    (hRl : (2 ^ L) ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (hy0 : y0.length = n + 1) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L) :
    Exists fun g : Nat -> List (List Bool) => (forall m, m < M -> (g m).length = kk /\ forall z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) /\ forall f : List Bool -> Bool,
      (forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y) ->
      (forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y) ->
      Ec f (RW n L L) (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 []) ≤ 1 /\
      forall V, GoodR (n + 1) s0 V -> Exists fun y =>
        List.Mem y (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [] ++
          fill f d pts (filt (rightAll f (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 []))
            (RW n L L))) /\ votes y V ≠ f y := by
  have hRle : (RW n L L).length ^ l ≤ (2 ^ L) ^ l := Found.Pnp2670.pow_mono _ _ (Found.Pnp2670.rw_len n L L) l
  obtain ⟨g, hg⟩ := approx_oneUL n L k h E L pts hpts hkh hN l c M kk hh t0 hc hkk hNN
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hRle)) hM) hb y0 (Nat.le_trans hRle hRl) hl
  exact ⟨g, hg.1, fun f hno hno2 => ⟨hg.2 f hno, Found.Pnp2810.good_fill_of n L (RW n L L) (fun V hV => Found.Pnp2665.rw_good n L L V hV) s0 f pts hpts
    L c M hh l t0 (CdW n L L f) y0 d hy0 g (Found.Pnp2668.hallE_W n s0 L hL) hno2⟩⟩

theorem gap_noUL (n k h E s0 L : Nat) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M kk hh t0 : Nat) (hc : 1 ≤ c) (hkk : kk + 1 = hh + hh) (hNN : (qbL (pairsW pts t0)).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((2 ^ L) ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 d : List Bool)
    (hRl : (2 ^ L) ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (hy0 : y0.length = n + 1) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L) :
    Exists fun g : Nat -> List (List Bool) => (forall m, m < M -> (g m).length = kk /\ forall z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) /\ forall f : List Bool -> Bool,
      (forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y) ->
      (forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y) ->
      Found.Pnp2761.PrefL (Found.Pnp2761.pIn n L (Found.Pnp2762.Qps f
        (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [] ++
          [Found.Pnp2640.firstD f (Found.Pnp2665.toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f
            (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [])) L [])) d pts]))
        [] L) = false := by
  obtain ⟨g, hT, hg⟩ := good_setWQUL n k h E s0 L pts hpts hkh hN l c M kk hh t0 hc hkk hNN hM hb y0 d hRl hl hy0 hL
  refine ⟨g, hT, fun f hno hno2 => Found.Pnp2793.bool_false _ (fun ht => ?_)⟩
  exact Found.Pnp2783.cons_no n L f _ pts d _ (hg f hno hno2).1 (Found.Pnp2781.fill_good n L f _) hno2
    ((Found.Pnp2783.dec_iff n L f _).mp ht)

theorem gT_len (g : Nat -> List (List Bool)) (M kk : Nat) (h : forall m, m < M -> (g m).length = kk) :
    forall m, (Found.Pnp2826.gT g M m).length ≤ kk := fun m => by
  unfold Found.Pnp2826.gT
  cases hb : Nat.blt m M with
  | true => exact Nat.le_of_eq (h m (Found.Pnp2822.blt_true m M hb))
  | false => exact Nat.zero_le kk

/-- **One seed list with lengths at every m; the final query is false on every no-table.** -/
theorem gap_noUAL (n k h E s0 L : Nat) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M kk hh t0 : Nat) (hc : 1 ≤ c) (hkk : kk + 1 = hh + hh) (hNN : (qbL (pairsW pts t0)).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((2 ^ L) ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 d : List Bool)
    (hRl : (2 ^ L) ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (hy0 : y0.length = n + 1) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L) :
    Exists fun g : Nat -> List (List Bool) => (forall m, (g m).length ≤ kk) /\ (forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) /\ forall f : List Bool -> Bool,
      (forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y) ->
      (forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y) ->
      Found.Pnp2761.PrefL (Found.Pnp2761.pIn n L (Found.Pnp2762.Qps f
        (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [] ++
          [Found.Pnp2640.firstD f (Found.Pnp2665.toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f
            (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [])) L [])) d pts]))
        [] L) = false := by
  obtain ⟨g, hT, hg⟩ := gap_noUL n k h E s0 L pts hpts hkh hN l c M kk hh t0 hc hkk hNN hM hb y0 d hRl hl hy0 hL
  refine ⟨Found.Pnp2826.gT g M, gT_len g M kk (fun m hm => (hT m hm).1), Found.Pnp2826.gT_hT g M l L (fun m hm => (hT m hm).2), fun f hno hno2 => ?_⟩
  rw [Found.Pnp2826.iter_gT n L l M c hh f g y0 pts t0]
  exact hg f hno hno2

end Found.Pnp2829

#print axioms Found.Pnp2829.approx_oneUL
#print axioms Found.Pnp2829.good_setWQUL
#print axioms Found.Pnp2829.gap_noUL
#print axioms Found.Pnp2829.gT_len
#print axioms Found.Pnp2829.gap_noUAL
