/-
  T330 piece 2755. found/Pnp2755 -- H67 path (i), piece K6f-21b: the good point set for the circuit counter's rounds.
  Pnp2670.good_setW with the list Q written out by Pnp2753.good_setQ. For the witness strings R = RW n L L and the
  codes CdW n L L f, the round selection selG of Pnp2753 is the selection by the hitZ counter ctrH of Pnp2685, so the
  rounds are iterP (amin (ctrH n L l M c hh f g)) t0 [] (good_setWQ). These are the rounds the value-wire round
  circuit computes (Pnp2750.rounds_circV, with pts = y1 :: ys): at most one witness is right on them, and every
  good vote circuit of size s0 disagrees with f on them or on the fill points.
    * good_setWQ.
  CIC dependence: none.
-/
import found.Pnp2754
import found.Pnp2753
import found.Pnp2685
namespace Found.Pnp2755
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
open Found.Pnp2640 (fill)

/-- **The good point set from the witness strings, with the rounds of the circuit counter ctrH written out.** -/
theorem good_setWQ (n k h E s0 L : Nat)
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
      Ec f (Found.Pnp2665.RW n L L) (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 []) ≤ 1 /\
      forall V, GoodR (n + 1) s0 V -> Exists fun y =>
        List.Mem y (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [] ++
          fill f d pts (filt (rightAll f (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 []))
            (Found.Pnp2665.RW n L L))) /\ votes y V ≠ f y := by
  have hRle : (RW n L L).length ^ l ≤ (2 ^ L) ^ l := Found.Pnp2670.pow_mono _ _ (Found.Pnp2670.rw_len n L L) l
  exact Found.Pnp2753.good_setQ n L k h E (RW n L L) (fun V hV => Found.Pnp2665.rw_good n L L V hV) s0 f pts hpts hkh hN hno
    l L c M kk hh t0 hc (CdW n L L f) (Found.Pnp2665.cd_cnt n L L f) (Found.Pnp2665.cd_len n L L f)
    (Found.Pnp2665.cd_flat n L L f) hkk hNN
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hRle)) hM) hb y0 d
    (Nat.le_trans hRle hRl) hl hy0 (Found.Pnp2668.hallE_W n s0 L hL) hno2

end Found.Pnp2755

#print axioms Found.Pnp2755.good_setWQ
