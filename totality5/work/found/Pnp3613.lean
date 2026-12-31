/-
  T330 piece 3613. found/Pnp3613 -- H67 route (i), step 8f-7s (path P6): the gap theorem with no seed family.
  The decider's rounds pick, at each step, the point of least approximate count. With the seedless count ctrHg (the
  threshold answers of tstPhi, Pnp3610, at the levels m < M) the rounds leave at most one consistent code for every
  hard table (approx_onePhi, Pnp3611); with the same final query as the seeded gap theorem gap_noUT (Pnp2824) this gives
  the no direction for every hard table, with no existential over seed lists (gap_noPhi). The arguments hh and g of
  ctrHg are kept only so that its shape matches the seeded counter ctrH of Pnp2685; they are not used.
    * ctrHg, gap_noPhi.
  CIC dependence: none.
-/
import found.Pnp3611
import found.Pnp2824
namespace Found.Pnp3613
set_option autoImplicit false
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2646 (cntB)
open Found.Pnp2665 (RW)
open Found.Pnp3610 (tstPhi lwF)

/-- the seedless counter, in the shape of the seeded counter ctrH (its arguments hh and g are not used). -/
def ctrHg (n L l M c _hh : Nat) (f : List Bool -> Bool) (_g : Nat -> List (List Bool)) (ps : List (List Bool)) (y : List Bool) : Nat :=
  pow2 (cntB (fun m => cond (Nat.ble (m + 1) M) (tstPhi n L l f (ps, y) m) false) M) * pow2 c

/-- **the gap theorem, no direction, with no seed family.** -/
theorem gap_noPhi (n k h E L : Nat) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M hh t0 : Nat) (hc : 1 ≤ c) (hcM : forall m, m < M -> (lwF l L m + 1) * lwF l L m + 1 < 2 ^ c)
    (hM : ((2 ^ L) ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 d : List Bool)
    (hRl : (2 ^ L) ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (g : Nat -> List (List Bool)) (f : List Bool -> Bool)
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (hno2 : forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y) :
    Found.Pnp2761.PrefL (Found.Pnp2761.pIn n L (Found.Pnp2762.Qps f
      (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (ctrHg n L l M c hh f g ps) y0 pts) t0 [] ++
        [Found.Pnp2640.firstD f (Found.Pnp2665.toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f
          (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (ctrHg n L l M c hh f g ps) y0 pts) t0 [])) L [])) d pts]))
      [] L) = false := by
  have hRle : (RW n L L).length ^ l ≤ (2 ^ L) ^ l := Found.Pnp2670.pow_mono _ _ (Found.Pnp2670.rw_len n L L) l
  have hE := Found.Pnp3611.approx_onePhi n k h E L pts hpts hkh hN l c M t0 hc hcM
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hRle)) hM) hb y0 (Nat.le_trans hRle hRl) hl f hno
  exact Found.Pnp2793.bool_false _ (fun ht =>
    Found.Pnp2783.cons_no n L f _ pts d _ hE (Found.Pnp2781.fill_good n L f _) hno2 ((Found.Pnp2783.dec_iff n L f _).mp ht))

end Found.Pnp3613

#print axioms Found.Pnp3613.gap_noPhi
