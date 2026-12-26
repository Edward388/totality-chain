/-
  T330 piece 2810. found/Pnp2810 -- H67 path (i), piece K6f-22f: the gap decision with one seed list for all tables.
  The fill half of good_setQ (Pnp2753) does not use the seed choice: for any seed words g the round points plus the
  fill points catch every good circuit (good_fill_of). With approx_oneU (Pnp2809) this gives good_setWQU: one g such
  that for every table f with no small circuit (hno, hno2) the point list is a good point set. Then cons_no
  (Pnp2783) as in gap_no (Pnp2793) gives gap_noU: one g for which the final query is false on every no-table.
    * good_fill_of, good_setWQU, gap_noU.
  CIC dependence: none.
-/
import found.Pnp2809
namespace Found.Pnp2810
set_option autoImplicit false
open Found.Pnp8 (InL allBits)
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Owf1 (count beqL)
open Found.Pnp2591 (wcnt)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2641 (Ec)
open Found.Pnp2644 (hitZ)
open Found.Pnp2646 (cntB)
open Found.Pnp2655 (pairsW)
open Found.Pnp2662 (len_iterP len_fill rightAll_of mem_filt)
open Found.Pnp2640 (fill)
open Found.Pnp2663 (SxG)

open Found.Pnp2753 (selG)
open Found.Pnp2665 (CdW RW)
open Found.Pnp2806 (qbL)

/-- **The fill points catch every good circuit, for any seed words.** -/
theorem good_fill_of (n s : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V) (s0 : Nat)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (w c M hh l t0 : Nat) (Cd : Prod (List (List Bool)) (List Bool) -> List (List Bool)) (y0 d : List Bool)
    (hy0 : y0.length = n + 1) (g : Nat -> List (List Bool))
    (hallE : forall V, GoodR (n + 1) s0 V -> Exists fun V' => List.Mem V' R /\ forall y : List Bool, y.length = n + 1 -> votes y V' = votes y V)
    (hno2 : forall V, GoodR (n + 1) s V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y) :
      forall V, GoodR (n + 1) s0 V -> Exists fun y =>
        List.Mem y (Found.Pnp2638.iterP (selG w c M hh l Cd y0 pts g) t0 [] ++
          fill f d pts (filt (rightAll f (Found.Pnp2638.iterP (selG w c M hh l Cd y0 pts g) t0 [])) R)) /\ votes y V ≠ f y := by
  generalize hps : Found.Pnp2638.iterP (selG w c M hh l Cd y0 pts g) t0 [] = ps
  have hall_len : forall y, List.Mem y ps -> y.length = n + 1 := fun y hy => by
    rw [<- hps] at hy
    exact Found.Pnp2667.iterP_amin (fun y : List Bool => y.length = n + 1) _ y0 hy0 pts hpts t0 [] (fun _ h => nomatch h) y hy
  intro V hV
  cases Found.Pnp2640.agree_or f V ps with
  | inr hd =>
    obtain ⟨y, hy, hne⟩ := hd
    exact ⟨y, Found.Pnp2640.mem_app_l y ps _ hy, hne⟩
  | inl hag =>
    obtain ⟨V', hV', heq⟩ := hallE V hV
    have hag' : forall y, List.Mem y ps -> votes y V' = f y := fun y hy => by
      rw [heq y (hall_len y hy)]; exact hag y hy
    have hok := Found.Pnp2640.firstD_ok f V' d pts (hno2 V' (hR V' hV'))
    have hz : List.Mem (Found.Pnp2640.firstD f V' d pts) (fill f d pts (filt (rightAll f ps) R)) :=
      Found.Pnp2640.fill_mem f d pts _ V' (mem_filt _ V' R (rightAll_of f V' ps hag') hV')
    refine ⟨_, Found.Pnp2640.mem_app_r _ ps _ hz, ?_⟩
    rw [<- heq _ (hpts _ hok.1)]
    exact hok.2


/-- **One seed list makes a good point set for every hard table.** -/
theorem good_setWQU (n k h E s0 L : Nat) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M kk hh t0 : Nat) (hc : 1 ≤ c) (hkk : kk + 1 = hh + hh) (hNN : (qbL (pairsW pts t0)).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((2 ^ L) ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 d : List Bool)
    (hRl : (2 ^ L) ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (hy0 : y0.length = n + 1) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L) :
    Exists fun g : Nat -> List (List Bool) => forall f : List Bool -> Bool,
      (forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y) ->
      (forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y) ->
      Ec f (RW n L L) (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 []) ≤ 1 /\
      forall V, GoodR (n + 1) s0 V -> Exists fun y =>
        List.Mem y (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [] ++
          fill f d pts (filt (rightAll f (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 []))
            (RW n L L))) /\ votes y V ≠ f y := by
  have hRle : (RW n L L).length ^ l ≤ (2 ^ L) ^ l := Found.Pnp2670.pow_mono _ _ (Found.Pnp2670.rw_len n L L) l
  obtain ⟨g, hg⟩ := Found.Pnp2809.approx_oneU n L k h E L pts hpts hkh hN l c M kk hh t0 hc hkk hNN
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hRle)) hM) hb y0 (Nat.le_trans hRle hRl) hl
  exact ⟨g, fun f hno hno2 => ⟨hg f hno, good_fill_of n L (RW n L L) (fun V hV => Found.Pnp2665.rw_good n L L V hV) s0 f pts hpts
    L c M hh l t0 (CdW n L L f) y0 d hy0 g (Found.Pnp2668.hallE_W n s0 L hL) hno2⟩⟩

/-- **One seed list for which the final query is false on every no-table.** -/
theorem gap_noU (n k h E s0 L : Nat) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M kk hh t0 : Nat) (hc : 1 ≤ c) (hkk : kk + 1 = hh + hh) (hNN : (qbL (pairsW pts t0)).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((2 ^ L) ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 d : List Bool)
    (hRl : (2 ^ L) ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (hy0 : y0.length = n + 1) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L) :
    Exists fun g : Nat -> List (List Bool) => forall f : List Bool -> Bool,
      (forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y) ->
      (forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y) ->
      Found.Pnp2761.PrefL (Found.Pnp2761.pIn n L (Found.Pnp2762.Qps f
        (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [] ++
          [Found.Pnp2640.firstD f (Found.Pnp2665.toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f
            (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [])) L [])) d pts]))
        [] L) = false := by
  obtain ⟨g, hg⟩ := good_setWQU n k h E s0 L pts hpts hkh hN l c M kk hh t0 hc hkk hNN hM hb y0 d hRl hl hy0 hL
  refine ⟨g, fun f hno hno2 => Found.Pnp2793.bool_false _ (fun ht => ?_)⟩
  exact Found.Pnp2783.cons_no n L f _ pts d _ (hg f hno hno2).1 (Found.Pnp2781.fill_good n L f _) hno2
    ((Found.Pnp2783.dec_iff n L f _).mp ht)

end Found.Pnp2810

#print axioms Found.Pnp2810.good_fill_of
#print axioms Found.Pnp2810.good_setWQU
#print axioms Found.Pnp2810.gap_noU
