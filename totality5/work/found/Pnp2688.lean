/-
  T330 piece 2688. found/Pnp2688 -- H67 path (i), piece K6d-13q: the good point set computed by the circuit rounds.
  Pnp2670.good_setW only says that some list Q of at most t0 + 1 points works. Here Q is written out: QC is the
  point list of t0 rounds driven by the circuit counter (Pnp2685.ctrC with a circuit choice Cf meeting CSpecB) followed
  by the listing step (Pnp2640.fill) on the circuits of R = RW n L L that agree with f on those points. good_setC:
  under the hypotheses of good_setW and CSpecB, for the seed words g of Pnp2687.approx_oneL, QC has at most t0 + 1
  points and every good circuit of size s0 disagrees with f on one of them. The proof is that of Pnp2667.good_setE,
  with the round list replaced through Pnp2685.rounds_eq.
    * QC, good_setC.
  CIC dependence: none.
-/
import found.Pnp2687
namespace Found.Pnp2688
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp679 (Circ rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2655 (pairsW)
open Found.Pnp2662 (len_iterP len_fill rightAll_of mem_filt)
open Found.Pnp2640 (fill)
open Found.Pnp2665 (RW CdW)
open Found.Pnp2685 (ctrC ctrH)

/-- The point list of the circuit rounds followed by the listing step. -/
def QC (n L l M c hh t0 : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (Cf : Nat -> Nat -> Prod Circ Nat)
    (y0 d : List Bool) (pts : List (List Bool)) : List (List Bool) :=
  Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (ctrC n L l M c hh f g Cf ps) y0 pts) t0 [] ++
    fill f d pts (filt (rightAll f (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (ctrC n L l M c hh f g Cf ps) y0 pts) t0 []))
      (RW n L L))

/-- **The good point set from the circuit rounds.** -/
theorem good_setC (n k h E s0 L : Nat)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (l c M kk hh t0 : Nat) (hc : 1 ≤ c)
    (hkk : kk + 1 = hh + hh) (hNN : (pairsW pts t0).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((2 ^ L) ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 d : List Bool)
    (hRl : (2 ^ L) ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (hy0 : y0.length = n + 1) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L)
    (hno2 : forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y)
    (e : Found.Pnp3.PE) (Cf : Nat -> Nat -> Prod Circ Nat)
    (hC : Found.Pnp2682.CSpecB e n L l f M (Found.Pnp2684.qlen n t0 + 1) Cf) (hne : pts ≠ []) :
    Exists fun g : Nat -> List (List Bool) => (QC n L l M c hh t0 f g Cf y0 d pts).length ≤ t0 + 1 /\
      forall V, GoodR (n + 1) s0 V -> Exists fun y => List.Mem y (QC n L l M c hh t0 f g Cf y0 d pts) /\ votes y V ≠ f y := by
  have hRle : (RW n L L).length ^ l ≤ (2 ^ L) ^ l := Found.Pnp2670.pow_mono _ _ (Found.Pnp2670.rw_len n L L) l
  obtain ⟨g, hgl, hg⟩ := Found.Pnp2687.approx_oneL n L k h E (RW n L L) (fun V hV => Found.Pnp2665.rw_good n L L V hV) f pts
    hpts hkh hN hno l L c M kk hh t0 hc (CdW n L L f) (Found.Pnp2665.cd_cnt n L L f) (Found.Pnp2665.cd_len n L L f)
    (Found.Pnp2665.cd_flat n L L f) hkk hNN (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hRle)) hM) hb y0
    (Nat.le_trans hRle hRl) hl
  refine ⟨g, ?_⟩
  have hre := Found.Pnp2685.rounds_eq e n L l M c hh t0 f g Cf hC hgl pts hpts hne y0
  unfold QC
  rw [hre]
  have hg' : Found.Pnp2641.Ec f (RW n L L) (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (ctrH n L l M c hh f g ps) y0 pts) t0 []) ≤ 1 := hg
  generalize hps : Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (ctrH n L l M c hh f g ps) y0 pts) t0 [] = ps at hg'
  have hall_len : forall y, List.Mem y ps -> y.length = n + 1 := fun y hy => by
    rw [<- hps] at hy
    exact Found.Pnp2667.iterP_amin (fun y : List Bool => y.length = n + 1) _ y0 hy0 pts hpts t0 [] (fun _ h => nomatch h) y hy
  have hlen : ps.length = t0 := by
    rw [<- hps, len_iterP]
    exact Nat.zero_add t0
  refine ⟨?_, ?_⟩
  · rw [Found.Pnp2557.len_app, len_fill, hlen]
    exact Nat.add_le_add_left hg' t0
  · intro V hV
    cases Found.Pnp2640.agree_or f V ps with
    | inr hd =>
      obtain ⟨y, hy, hne'⟩ := hd
      exact ⟨y, Found.Pnp2640.mem_app_l y ps _ hy, hne'⟩
    | inl hag =>
      obtain ⟨V', hV', heq⟩ := Found.Pnp2668.hallE_W n s0 L hL V hV
      have hag' : forall y, List.Mem y ps -> votes y V' = f y := fun y hy => by
        rw [heq y (hall_len y hy)]; exact hag y hy
      have hok := Found.Pnp2640.firstD_ok f V' d pts (hno2 V' (Found.Pnp2665.rw_good n L L V' hV'))
      have hz : List.Mem (Found.Pnp2640.firstD f V' d pts) (fill f d pts (filt (rightAll f ps) (RW n L L))) :=
        Found.Pnp2640.fill_mem f d pts _ V' (mem_filt _ V' (RW n L L) (rightAll_of f V' ps hag') hV')
      refine ⟨_, Found.Pnp2640.mem_app_r _ ps _ hz, ?_⟩
      rw [<- heq _ (hpts _ hok.1)]
      exact hok.2

end Found.Pnp2688

#print axioms Found.Pnp2688.good_setC
