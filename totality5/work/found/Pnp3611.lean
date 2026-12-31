/-
  T330 piece 3611. found/Pnp3611 -- H67 route (i), step 8f-7q (path P6): one consistent code with no seed family.
  Plugging the seedless threshold test tstPhi (Pnp3610) into the rounds with any threshold test (approx_oneT,
  Pnp3609): if c >= 1, (lw + 1) lw + 1 < 2^c at every level below M, and the usual round parameters hold, then for every
  table f with no small circuit the rounds that keep the point of least seedless approximate count leave at most one
  consistent code (approx_onePhi). This replaces the seed family g of approx_oneU (Pnp2809): the counts are answers of
  the single test Phi, which is a test under NPinP (Pnp3605).
    * approx_onePhi.
  CIC dependence: none.
-/
import found.Pnp3610
namespace Found.Pnp3611
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2641 (Ec)
open Found.Pnp2646 (cntB)
open Found.Pnp3610 (tstPhi lwF)

/-- **seedless rounds leave at most one consistent code for every hard table.** -/
theorem approx_onePhi (n k h E L : Nat) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M t0 : Nat) (hc : 1 ≤ c)
    (hcM : forall m, m < M -> (lwF l L m + 1) * lwF l L m + 1 < 2 ^ c)
    (hM : ((Found.Pnp2665.RW n L L).length ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 : List Bool)
    (hRl : (Found.Pnp2665.RW n L L).length ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (f : List Bool -> Bool)
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y) :
    Ec f (Found.Pnp2665.RW n L L) (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (fun y =>
      pow2 (cntB (fun m => cond (Nat.ble (m + 1) M) (tstPhi n L l f (ps, y) m) false) M) * pow2 c) y0 pts) t0 []) ≤ 1 :=
  Found.Pnp3609.approx_oneT n L k h E L pts hpts hkh hN l c M t0 hc hM hb y0 hRl hl (tstPhi n L l f) f hno
    (fun m hm q _ => Found.Pnp3610.ht_phi n L l c M f hc hcM m hm q)

end Found.Pnp3611

#print axioms Found.Pnp3611.approx_onePhi
