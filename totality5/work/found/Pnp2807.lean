/-
  T330 piece 2807. found/Pnp2807 -- H67 path (i), piece K6f-22d: the code sets of the live chain, seen through values.
  The chain to gap_no (Pnp2793) runs through approx_roundsG (Pnp2663) with the code sets CdW n s L f (Pnp2665), not
  through the Sx sets of Pnp2803-2806. Here the same step is done for that chain. CdB reads the table values from a
  bit list (rightB, Pnp2803), CdW n s L f q = CdB n s L (q, (q.1 ++ [q.2]).map f) (CdW_B), and CdB keeps the two
  properties the counter needs, fixed length and no repeats (cdB_len, cdB_flat). approx_roundsG_of is
  approx_roundsG with the seed words given from outside.
    * CdB, CdW_B, cdB_len, cdB_flat, approx_roundsG_of.
  CIC dependence: none.
-/
import found.Pnp2806
namespace Found.Pnp2807
set_option autoImplicit false
open Found.Pnp8 (InL allBits)
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Owf1 (count beqL)
open Found.Owf8 (sumL)
open Found.Pnp2591 (wcnt)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2641 (Ec good_round)
open Found.Pnp2644 (hitZ thr_word)
open Found.Pnp2646 (cntB)
open Found.Pnp2654 (dumL counter_bounds)
open Found.Pnp2655 (DomW pairsW)
open Found.Pnp2658 (seeds_fn round_stepB)
open Found.Pnp2660 (small_of)
open Found.Pnp2662 (len_iterP len_fill rightAll_of mem_filt)
open Found.Pnp2640 (fill)

open Found.Pnp2663 (SxG cnt_SxG)
open Found.Pnp2665 (toV goodB CdW)

/-- The codes consistent with a value list on the points of q. -/
def CdB (n s L : Nat) (qb : Prod (Prod (List (List Bool)) (List Bool)) (List Bool)) : List (List Bool) :=
  filt (fun w => Found.Pnp2803.rightB (qb.1.1 ++ [qb.1.2]) qb.2 (toV L w)) (filt (fun w => goodB n s (toV L w)) (allBits L))

/-- **The code sets see the table only on the points.** -/
theorem CdW_B (n s L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) :
    CdW n s L f q = CdB n s L (q, (q.1 ++ [q.2]).map f) :=
  Found.Pnp2641.filt_congr _ _ (fun w => Found.Pnp2803.rightAll_B f (toV L w) (q.1 ++ [q.2])) _

theorem cdB_len (n s L : Nat) (qb : Prod (Prod (List (List Bool)) (List Bool)) (List Bool)) :
    forall z, InL z (CdB n s L qb) -> z.length = L := fun z h =>
  Found.Pnp8.allBits_len L z (Found.Pnp2665.InL_filt _ z _ (Found.Pnp2665.InL_filt _ z _ h))

theorem cdB_flat (n s L : Nat) (qb : Prod (Prod (List (List Bool)) (List Bool)) (List Bool)) :
    Found.Owf35.Flat (CdB n s L qb) := fun x h => by
  have hb : InL x (allBits L) := Found.Pnp2665.InL_filt _ x _ (Found.Pnp2665.InL_filt _ x _ h)
  have h1 := Found.Owf2.count_one L x (Found.Pnp8.allBits_len L x hb)
  have le1 : count (fun y => beqL y x) (CdB n s L qb) ≤ 1 := by
    rw [<- h1]
    exact Nat.le_trans (Found.Pnp2665.count_filt_le _ _ _) (Found.Pnp2665.count_filt_le _ _ _)
  exact Nat.le_antisymm le1 (Found.Pnp2665.count_pos x _ h)

/-- **The rounds driven by the threshold counter with fixed seed words.** -/
theorem approx_roundsG_of (n s k h E : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (l w c M kk hh t0 : Nat) (hc : 1 ≤ c) (Cd : Prod (List (List Bool)) (List Bool) -> List (List Bool))
    (hCc : forall q, count (fun _ => true) (Cd q) = Ec f R (q.1 ++ [q.2]))
    (hM : (R.length ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 : List Bool)
    (g : Nat -> List (List Bool))
    (hg : forall m, m < M -> (g m).length = kk /\ (forall z, List.Mem z (g m) -> List.Mem z (allBits (m * (l * w + 1) + m))) /\
      forall q, List.Mem q (pairsW pts t0) ->
        (pow2 m * pow2 c ≤ count (fun _ => true) (SxG Cd l w q) -> Nat.ble hh (wcnt (hitZ m (l * w + 1) (SxG Cd l w q)) (g m)) = true) /\
        (count (fun _ => true) (SxG Cd l w q) * pow2 c ≤ pow2 m -> Nat.ble hh (wcnt (hitZ m (l * w + 1) (SxG Cd l w q)) (g m)) = false)) :
      2 ^ t0 * Ec f R (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (fun y =>
          pow2 (cntB (fun m => cond (Nat.ble (m + 1) M)
            (Nat.ble hh (wcnt (hitZ m (l * w + 1) (SxG Cd l w (ps, y))) (g m))) false) M) * pow2 c) y0 pts) t0 []) ^ l
        + 2 * (pow2 c * pow2 c * 2) ≤ R.length ^ l + 2 * (pow2 c * pow2 c * 2) * 2 ^ t0 := by
  let beta := pow2 c * pow2 c * 2
  let ans : Prod (List (List Bool)) (List Bool) -> Nat -> Bool := fun q m =>
    cond (Nat.ble (m + 1) M) (Nat.ble hh (wcnt (hitZ m (l * w + 1) (SxG Cd l w q)) (g m))) false
  -- the counter is right on the points met
  have hcount : forall q, List.Mem q (pairsW pts t0) ->
      Ec f R (q.1 ++ [q.2]) ^ l < pow2 (cntB (ans q) M) * pow2 c /\
      pow2 (cntB (ans q) M) * pow2 c ≤ beta * (Ec f R (q.1 ++ [q.2]) ^ l + 1) := fun q hq => by
    have hK := cnt_SxG Cd l w hCc q
    have hEle : Ec f R (q.1 ++ [q.2]) ≤ R.length := by
      show (filt (rightAll f (q.1 ++ [q.2])) R).length ≤ R.length
      have := Found.Pnp2607.len_filt (rightAll f (q.1 ++ [q.2])) R
      rw [<- this]; exact Nat.le_add_right _ _
    have hM' : (Ec f R (q.1 ++ [q.2]) ^ l + 1) * pow2 c ≤ pow2 M :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Found.Pnp2648.pow_le_l _ _ hEle l) 1)) hM
    have r := counter_bounds (ans q) (Ec f R (q.1 ++ [q.2]) ^ l) c M hc
      (fun m hm => by
        cases Found.Pnp2559.lt_or_ge' m M with
        | inl hl =>
          show cond (Nat.ble (m + 1) M) _ false = true
          rw [Nat.ble_eq_true_of_le hl]
          exact ((hg m hl).2.2 q hq).1 (by rw [hK]; exact hm)
        | inr hge =>
          apply False.elim
          have p1 : (Ec f R (q.1 ++ [q.2]) ^ l + 1) * pow2 c ≤ pow2 m :=
            Nat.le_trans hM' (Found.Pnp2646.pow2_le M m hge)
          have p2 : pow2 m ≤ Ec f R (q.1 ++ [q.2]) ^ l + 1 :=
            Nat.le_trans (Nat.le_mul_of_pos_right _ (Found.Owf1.pow2_pos c)) hm
          have p3 := Nat.le_trans p1 p2
          have p4 : 2 ≤ pow2 c := Found.Pnp2646.pow2_le 1 c hc
          have p5 : (Ec f R (q.1 ++ [q.2]) ^ l + 1) * 2 ≤ Ec f R (q.1 ++ [q.2]) ^ l + 1 :=
            Nat.le_trans (Nat.mul_le_mul_left _ p4) p3
          rw [Nat.mul_two] at p5
          exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _) p5))
      (fun m hm => by
        cases Found.Pnp2559.lt_or_ge' m M with
        | inl hl =>
          show cond (Nat.ble (m + 1) M) _ false = false
          rw [Nat.ble_eq_true_of_le hl]
          exact ((hg m hl).2.2 q hq).2 (by rw [hK]; exact hm)
        | inr hge =>
          show cond (Nat.ble (m + 1) M) _ false = false
          cases e : Nat.ble (m + 1) M with
          | false => rfl
          | true => exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true e) hge) (Nat.not_succ_le_self m))
      hM'
    exact r
  have hne : pts ≠ [] := by
    obtain ⟨y, hy, _⟩ := hno [] 0 True.intro (Nat.succ_pos _) (Nat.zero_le _)
    intro e; rw [e] at hy; cases hy
  let B : List (List Bool) -> List Bool -> Nat := fun ps y => pow2 (cntB (ans (ps, y)) M) * pow2 c
  let step : List (List Bool) -> List Bool := fun ps => Found.Pnp2636.amin (B ps) y0 pts
  have hstep : forall j ps, DomW pts t0 (j + 1) ps ->
      2 * (Ec f R (ps ++ [step ps])) ^ l ≤ Ec f R ps ^ l + 2 * beta := fun j ps hd => by
    have hlt := Found.Pnp2655.domW_lt pts t0 j ps hd
    have hin : forall y, List.Mem y pts -> List.Mem (ps, y) (pairsW pts t0) := fun y hy =>
      Found.Pnp2655.mem_pairsW pts t0 ps y hd.1 hlt hy
    obtain ⟨ys, hys, hgr⟩ := good_round n s k h E R hR f pts hpts hkh hN hno ps
    have r1 := round_stepB (B ps) (Ec f R) beta E l y0 ps pts hne
      (fun y hy => Nat.le_of_lt (hcount (ps, y) (hin y hy)).1) (fun y hy => (hcount (ps, y) (hin y hy)).2) ys hys hgr
    exact Found.Pnp2652.half_step ((E + 1) ^ l) _ _ beta (E ^ l)
      (Nat.le_trans (Nat.le_of_eq (Found.Pnp2652.one_pow' l).symm) (Found.Pnp2648.pow_le_l 1 (E + 1) (Nat.succ_le_succ (Nat.zero_le E)) l))
      r1 hb
  have r := Found.Pnp2655.slack_roundsD (fun ps => Ec f R ps ^ l) step beta (DomW pts t0)
    (fun j ps hd => Found.Pnp2655.domW_step pts t0 step (fun ps => Found.Pnp2636.amin_mem (B ps) y0 pts hne) j ps hd)
    hstep t0 [] ⟨(fun _ hy => nomatch hy), Nat.zero_add t0⟩
  have e0 : Ec f R [] = R.length := by
    show (filt (rightAll f []) R).length = R.length
    rw [Found.Pnp2641.filt_congr (rightAll f []) (fun _ => true) (fun _ => rfl) R, Found.Pnp2641.filt_true]
  have r' : 2 ^ t0 * Ec f R (Found.Pnp2638.iterP step t0 []) ^ l + 2 * beta ≤ Ec f R [] ^ l + 2 * beta * 2 ^ t0 := r
  rw [e0] at r'
  exact r'



end Found.Pnp2807

#print axioms Found.Pnp2807.CdW_B
#print axioms Found.Pnp2807.cdB_len
#print axioms Found.Pnp2807.cdB_flat
#print axioms Found.Pnp2807.approx_roundsG_of
