/-
  T330 piece 2758. found/Pnp2758 -- H67 path (i), piece K6f-21c: one fill point from any witness right on the rounds.
  In Pnp2755.good_setWQ the fill points come from the witnesses still right on the rounds ps, and there is at most
  one (Ec <= 1). So the fill list is contained in the single point firstD f V0 d pts for any V0 that is that witness,
  or for any V0 at all when no witness is right on ps (fill_one). The final circuit therefore needs only one search:
  find some good string w right on ps (by the prefix-extension search), take V0 = toV L w, and use the point list
  ps ++ [firstD f V0 d pts] (good_setW1). When the search finds nothing, every choice of V0 works.
    * fill_one, good_setW1.
  CIC dependence: none.
-/
import found.Pnp2755
import found.Pnp2691
namespace Found.Pnp2758
set_option autoImplicit false
open Found.Pnp8 (InL allBits)
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Owf1 (count beqL)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt)
open Found.Pnp2641 (Ec)
open Found.Pnp2655 (pairsW)
open Found.Pnp2665 (RW CdW)

open Found.Pnp2607 (rightAll)
open Found.Pnp2640 (fill firstD)

/-- **A fill list of at most one witness is the single point of that witness.** -/
theorem fill_one (f : List Bool -> Bool) (d : List Bool) (pts : List (List Bool)) (Fl : List (Prod (List NG) Nat))
    (V0 : Prod (List NG) Nat) (hl : Fl.length ≤ 1) (hV : List.Mem V0 Fl \/ Fl = []) :
    forall y, List.Mem y (fill f d pts Fl) -> y = firstD f V0 d pts := by
  intro y hy
  cases Fl with
  | nil => exact nomatch hy
  | cons a l =>
    cases l with
    | cons b l' => exact absurd (Nat.le_of_succ_le_succ hl) (Nat.not_succ_le_zero _)
    | nil =>
      have hy' : y = firstD f a d pts := by
        cases hy with
        | head => rfl
        | tail _ h => exact nomatch h
      have ha : V0 = a := by
        cases hV with
        | inl h =>
          cases h with
          | head => rfl
          | tail _ h' => exact nomatch h'
        | inr h => exact nomatch h
      rw [hy', ha]

/-- **The good point set with one fill point.** -/
theorem good_setW1 (n k h E s0 L : Nat)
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
    (hno2 : forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y) :
    Exists fun g : Nat -> List (List Bool) =>
      forall V0 : Prod (List NG) Nat,
        (List.Mem V0 (filt (rightAll f (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [])) (Found.Pnp2665.RW n L L)) \/
          filt (rightAll f (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [])) (Found.Pnp2665.RW n L L) = []) ->
      forall V, GoodR (n + 1) s0 V -> Exists fun y =>
        List.Mem y (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [] ++ [Found.Pnp2640.firstD f V0 d pts]) /\ votes y V ≠ f y := by
  obtain ⟨g, hE, hQ⟩ := Found.Pnp2755.good_setWQ n k h E s0 L f pts hpts hkh hN hno l c M kk hh t0 hc hkk hNN hM hb y0 d hRl hl hy0 hL hno2
  refine ⟨g, fun V0 hV0 V hV => ?_⟩
  obtain ⟨y, hy, hne⟩ := hQ V hV
  cases Found.Pnp2691.mem_app_inv y _ _ hy with
  | inl h => exact ⟨y, Found.Pnp2640.mem_app_l y _ _ h, hne⟩
  | inr h =>
    refine ⟨y, Found.Pnp2640.mem_app_r y _ _ ?_, hne⟩
    rw [fill_one f d pts _ V0 hE hV0 y h]
    exact .head _

end Found.Pnp2758

#print axioms Found.Pnp2758.fill_one
#print axioms Found.Pnp2758.good_setW1
