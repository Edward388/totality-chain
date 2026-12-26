/-
  T330 piece 2667. found/Pnp2667 -- H67 path (i), piece K6d-13c: the good point set when the listed circuits only
  agree in value with the target circuits.
  Pnp2663.good_setG needs every good circuit V of size s to be in the list R. With witness strings (Pnp2665) the list
  holds padded copies: a circuit of size s0 becomes a gate list of length L read from a string of length L. So
  good_setE asks only that every good V of size s0 have some V' in R with the same value on every input of length n+1
  (hallE), and that the circuits of R fail somewhere on pts (hno2 at size s). All the points met (the round points
  chosen by amin from pts, with y0, and the filling points from pts) have length n+1 (iterP_all, amin_P), so the
  value of V and V' agree there and the conclusion holds for every good V of size s0.
    * amin_P, iterP_all, iterP_amin, good_setE.
  CIC dependence: none.
-/
import found.Pnp2666
import found.Pnp104
namespace Found.Pnp2667
set_option autoImplicit false
open Found.Pnp8 (InL allBits)
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Owf1 (count beqL)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2641 (Ec)
open Found.Pnp2655 (pairsW)
open Found.Pnp2662 (len_iterP len_fill rightAll_of mem_filt)
open Found.Pnp2640 (fill)

theorem amin_P {X : Type} (P : X -> Prop) (A : X -> Nat) (y0 : X) (h0 : P y0) :
    forall ys : List X, (forall y, List.Mem y ys -> P y) -> P (Found.Pnp2636.amin A y0 ys)
  | [], _ => h0
  | y :: ys, h => h _ (Found.Pnp2636.aminA_mem A ys y)

theorem iterP_all {X : Type} (P : X -> Prop) (step : List X -> X) (hs : forall ps, P (step ps)) :
    forall (t : Nat) (ps : List X), (forall y, List.Mem y ps -> P y) -> forall y, List.Mem y (Found.Pnp2638.iterP step t ps) -> P y
  | 0, _, h => h
  | t + 1, ps, h => iterP_all P step hs t (ps ++ [step ps]) (fun y hy => by
      rcases Found.Pnp104.mem_app_or y ps [step ps] hy with h1 | h1
      · exact h y h1
      · cases h1 with
        | head => exact hs ps
        | tail _ h2 => exact nomatch h2)

theorem iterP_amin {X : Type} (P : X -> Prop) (A : List X -> X -> Nat) (y0 : X) (h0 : P y0) (pts : List X)
    (hp : forall y, List.Mem y pts -> P y) (t : Nat) (ps : List X) (h : forall y, List.Mem y ps -> P y) :
    forall y, List.Mem y (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (A ps) y0 pts) t ps) -> P y :=
  iterP_all P _ (fun ps => amin_P P (A ps) y0 h0 pts hp) t ps h

/-- **The good point set when R holds circuits of the same value.** -/
theorem good_setE (n s k h E : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V) (s0 : Nat)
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
    Exists fun Q : List (List Bool) => Q.length ≤ t0 + 1 /\
      forall V, GoodR (n + 1) s0 V -> Exists fun y => List.Mem y Q /\ votes y V ≠ f y := by
  obtain ⟨g, hg⟩ := Found.Pnp2663.approx_oneG n s k h E R hR f pts hpts hkh hN hno l w c M kk hh t0 hc Cd hCc hCl hCf hkk hNN hM hb y0 hRl hl
  generalize hps : Found.Pnp2638.iterP _ t0 [] = ps at hg
  have hall_len : forall y, List.Mem y ps -> y.length = n + 1 := fun y hy => by
    rw [<- hps] at hy
    exact iterP_amin (fun y : List Bool => y.length = n + 1) _ y0 hy0 pts hpts t0 [] (fun _ h => nomatch h) y hy
  have hlen : ps.length = t0 := by
    rw [<- hps, len_iterP]
    exact Nat.zero_add t0
  refine ⟨ps ++ fill f d pts (filt (rightAll f ps) R), ?_, ?_⟩
  · rw [Found.Pnp2557.len_app, len_fill, hlen]
    exact Nat.add_le_add_left hg t0
  · intro V hV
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

end Found.Pnp2667

#print axioms Found.Pnp2667.amin_P
#print axioms Found.Pnp2667.iterP_all
#print axioms Found.Pnp2667.iterP_amin
#print axioms Found.Pnp2667.good_setE
