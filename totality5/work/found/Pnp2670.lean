/-
  T330 piece 2670. found/Pnp2670 -- H67 path (i), piece K6d-13e: the good point set from the witness strings.
  Pnp2667.good_setE with the witness-string list R = RW n L L (Pnp2665) and the code list CdW n L L f: the code
  hypotheses are cd_cnt, cd_len, cd_flat, the circuits of R are good (rw_good), every good circuit of size s0 has a
  padded copy in R when (2 s0 + 1)(n + 1 + s0) <= L (Pnp2668.hallE_W), and |R| <= 2^L (rw_len). So good_setW needs
  only bounds on 2^L in place of |R|, and gives a list Q of at most t0 + 1 points on which every good circuit of size
  s0 disagrees with f somewhere; the counter in the rounds asks only about codes in CdW, i.e. strings of length L.
    * len_filt_le, rw_len, pow_mono, good_setW.
  CIC dependence: none.
-/
import found.Pnp2669
namespace Found.Pnp2670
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

theorem len_filt_le {A : Type} (p : A -> Bool) (l : List A) : (filt p l).length ≤ l.length := by
  rw [<- Found.Pnp2607.len_filt p l]
  exact Nat.le_add_right _ _

theorem rw_len (n s L : Nat) : (RW n s L).length ≤ 2 ^ L := by
  show ((filt _ (allBits L)).map _).length ≤ 2 ^ L
  rw [Found.Pnp2665.len_map', <- Found.Pnp2269.len_allB L]
  exact len_filt_le _ _

theorem pow_mono (a b : Nat) (h : a ≤ b) : forall l : Nat, a ^ l ≤ b ^ l
  | 0 => Nat.le_refl 1
  | l + 1 => Nat.mul_le_mul (pow_mono a b h l) h

/-- **The good point set from the witness strings of length L.** -/
theorem good_setW (n k h E s0 L : Nat)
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
    Exists fun Q : List (List Bool) => Q.length ≤ t0 + 1 /\
      forall V, GoodR (n + 1) s0 V -> Exists fun y => List.Mem y Q /\ votes y V ≠ f y := by
  have hRle : (RW n L L).length ^ l ≤ (2 ^ L) ^ l := pow_mono _ _ (rw_len n L L) l
  exact Found.Pnp2667.good_setE n L k h E (RW n L L) (fun V hV => Found.Pnp2665.rw_good n L L V hV) s0 f pts hpts hkh hN hno
    l L c M kk hh t0 hc (CdW n L L f) (Found.Pnp2665.cd_cnt n L L f) (Found.Pnp2665.cd_len n L L f)
    (Found.Pnp2665.cd_flat n L L f) hkk hNN
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hRle)) hM) hb y0 d
    (Nat.le_trans hRle hRl) hl hy0 (Found.Pnp2668.hallE_W n s0 L hL) hno2

end Found.Pnp2670

#print axioms Found.Pnp2670.len_filt_le
#print axioms Found.Pnp2670.rw_len
#print axioms Found.Pnp2670.pow_mono
#print axioms Found.Pnp2670.good_setW
