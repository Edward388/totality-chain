/-
  T330 piece 2793. found/Pnp2793 -- H67 path (i), piece K6f-21i: both sides of the gap decision on the round points.
  Under the hypotheses of good_setWQ (Pnp2755: f has no circuit of the sizes of hno, hno2) there are seeds g such
  that, with ps the round points iterP ... and V0 the search output toV L (srch (Pq n L f ps) L []), the final query
  PrefL (pIn n L (Qps f (ps ++ [firstD f V0 d pts])) [] L) is false (gap_no): at most one witness circuit is right
  on ps (the Ec bound), the search finds it (fill_good) and its fill point catches it (cons_no). If f has a good
  circuit of size s0, the same query is true on every set of points of length n + 1 (gap_yes, from dec_yes).
    * bool_false, gap_no, gap_yes.
  CIC dependence: none.
-/
import found.Pnp2791
namespace Found.Pnp2793
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2655 (pairsW)
open Found.Pnp2665 (toV)
open Found.Pnp2761 (PrefL pIn)

theorem bool_false (b : Bool) (h : Not (b = true)) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

/-- **The no side on the round points.** -/
theorem gap_no (n k h E s0 L : Nat)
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
      PrefL (pIn n L (Found.Pnp2762.Qps f
        (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [] ++
          [Found.Pnp2640.firstD f (toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f
            (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [])) L [])) d pts]))
        [] L) = false := by
  obtain ⟨g, hE, _⟩ := Found.Pnp2755.good_setWQ n k h E s0 L f pts hpts hkh hN hno l c M kk hh t0 hc hkk hNN hM hb y0 d hRl hl hy0 hL hno2
  refine ⟨g, bool_false _ (fun ht => ?_)⟩
  exact Found.Pnp2783.cons_no n L f _ pts d _ hE (Found.Pnp2781.fill_good n L f _) hno2 ((Found.Pnp2783.dec_iff n L f _).mp ht)

/-- **The yes side on any points.** -/
theorem gap_yes (n s0 L : Nat) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L) (f : List Bool -> Bool)
    (V : Prod (List NG) Nat) (hV : GoodR (n + 1) s0 V) (hf : forall y : List Bool, y.length = n + 1 -> votes y V = f y)
    (Q : List (List Bool)) (hQ : forall y, List.Mem y Q -> y.length = n + 1) :
    PrefL (pIn n L (Found.Pnp2762.Qps f Q) [] L) = true :=
  Found.Pnp2785.dec_yes n s0 L hL f V hV hf Q hQ

end Found.Pnp2793

#print axioms Found.Pnp2793.bool_false
#print axioms Found.Pnp2793.gap_no
#print axioms Found.Pnp2793.gap_yes
