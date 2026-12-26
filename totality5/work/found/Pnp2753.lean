/-
  T330 piece 2753. found/Pnp2753 -- H67 path (i), piece K6f-21a: the good point set with the rounds written out.
  Pnp2667.good_setE gives some list Q of at most t0 + 1 points on which every good vote circuit of size s0
  disagrees with f. Its proof builds Q as the rounds' output ps (the hitZ rounds with seeds g, selG) followed by the
  fill points of the at most one witness circuit still right on ps. Here that Q is stated outright (good_setQ): for
  the seeds g of Pnp2663.approx_oneG, at most one witness in R is right on ps (Ec <= 1) and every good vote circuit of
  size s0 disagrees with f somewhere on ps ++ fill f d pts (filt (rightAll f ps) R). The final circuit computes ps by
  Pnp2750.rounds_circV and the fill point by a search.
    * selG, good_setQ.
  CIC dependence: none.
-/
import found.Pnp2752
namespace Found.Pnp2753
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

/-- The round selection of the hitZ rounds with seeds g. -/
def selG (w c M hh l : Nat) (Cd : Prod (List (List Bool)) (List Bool) -> List (List Bool))
    (y0 : List Bool) (pts : List (List Bool)) (g : Nat -> List (List Bool)) (ps : List (List Bool)) : List Bool :=
  Found.Pnp2636.amin (fun y => pow2 (cntB (fun m => cond (Nat.ble (m + 1) M)
    (Nat.ble hh (wcnt (hitZ m (l * w + 1) (SxG Cd l w (ps, y))) (g m))) false) M) * pow2 c) y0 pts

/-- **The good point set: rounds output, then the fill points.** -/
theorem good_setQ (n s k h E : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V) (s0 : Nat)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (l w c M kk hh t0 : Nat) (hc : 1 ≤ c) (Cd : Prod (List (List Bool)) (List Bool) -> List (List Bool))
    (hCc : forall q, count (fun _ => true) (Cd q) = Ec f R (q.1 ++ [q.2]))
    (hCl : forall q z, InL z (Cd q) -> z.length = w) (hCf : forall q, Found.Owf35.Flat (Cd q))
    (hkk : kk + 1 = hh + hh) (hNN : (pairsW pts t0).length * 2 ^ kk < pow2 c ^ hh)
    (hM : (R.length ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 d : List Bool)
    (hRl : R.length ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (hy0 : y0.length = n + 1)
    (hallE : forall V, GoodR (n + 1) s0 V -> Exists fun V' => List.Mem V' R /\ forall y : List Bool, y.length = n + 1 -> votes y V' = votes y V)
    (hno2 : forall V, GoodR (n + 1) s V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y) :
    Exists fun g : Nat -> List (List Bool) =>
      Ec f R (Found.Pnp2638.iterP (selG w c M hh l Cd y0 pts g) t0 []) ≤ 1 /\
      forall V, GoodR (n + 1) s0 V -> Exists fun y =>
        List.Mem y (Found.Pnp2638.iterP (selG w c M hh l Cd y0 pts g) t0 [] ++
          fill f d pts (filt (rightAll f (Found.Pnp2638.iterP (selG w c M hh l Cd y0 pts g) t0 [])) R)) /\ votes y V ≠ f y := by
  obtain ⟨g, hg⟩ := Found.Pnp2663.approx_oneG n s k h E R hR f pts hpts hkh hN hno l w c M kk hh t0 hc Cd hCc hCl hCf hkk hNN hM hb y0 hRl hl
  refine ⟨g, hg, ?_⟩
  generalize hps : Found.Pnp2638.iterP (selG w c M hh l Cd y0 pts g) t0 [] = ps at hg ⊢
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

end Found.Pnp2753

#print axioms Found.Pnp2753.good_setQ
