/-
  T330 piece 2663. found/Pnp2663 -- H67 path (i), piece K6d-13a: the counter-driven rounds for any flat code list.
  Pnp2658-2662 coded the consistent circuits by their positions in R. The NP language of the counter will instead use
  the witness strings themselves (Pnp2630: every string of length L is a gate list). So the rounds are restated for
  any code list Cd (ps, y) whose size is Ec(ps ++ [y]) (hCc), whose entries have length w (hCl) and in which no code
  repeats (hCf, Owf35.Flat): approx_roundsG, approx_oneG and good_setG, with the same bounds as before.
    * cnt_SxG, len_SxG, d_SxG, approx_roundsG, approx_oneG, good_setG.
  CIC dependence: none.
-/
import found.Pnp2662
namespace Found.Pnp2663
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

/-- The counted list at a point, for a code list Cd. -/
def SxG (Cd : Prod (List (List Bool)) (List Bool) -> List (List Bool)) (l w : Nat)
    (q : Prod (List (List Bool)) (List Bool)) : List (List Bool) := dumL (Cd q) l w

theorem cnt_SxG {f : List Bool -> Bool} {R : List (Prod (List NG) Nat)} (Cd : Prod (List (List Bool)) (List Bool) -> List (List Bool))
    (l w : Nat) (hCc : forall q, count (fun _ => true) (Cd q) = Ec f R (q.1 ++ [q.2])) (q : Prod (List (List Bool)) (List Bool)) :
    count (fun _ => true) (SxG Cd l w q) = Ec f R (q.1 ++ [q.2]) ^ l + 1 := by
  show count (fun _ => true) (dumL (Cd q) l w) = _
  rw [Found.Pnp2654.cnt_dum, hCc q]

theorem len_SxG (Cd : Prod (List (List Bool)) (List Bool) -> List (List Bool)) (l w : Nat)
    (hCl : forall q z, InL z (Cd q) -> z.length = w) (q : Prod (List (List Bool)) (List Bool)) :
    forall z, InL z (SxG Cd l w q) -> z.length = l * w + 1 :=
  Found.Pnp2654.len_dum _ l w (hCl q)

theorem d_SxG (Cd : Prod (List (List Bool)) (List Bool) -> List (List Bool)) (l w : Nat)
    (hCl : forall q z, InL z (Cd q) -> z.length = w) (hCf : forall q, Found.Owf35.Flat (Cd q))
    (q : Prod (List (List Bool)) (List Bool)) :
    sumL (fun z => count (fun z' => beqL z' z) (SxG Cd l w q)) (SxG Cd l w q) = count (fun _ => true) (SxG Cd l w q) := by
  show sumL (fun z => count (fun z' => beqL z' z) (dumL (Cd q) l w)) (dumL (Cd q) l w) = count (fun _ => true) (dumL (Cd q) l w)
  rw [Found.Pnp2654.d_dum _ l w (hCl q), Found.Pnp2654.cnt_dum, Found.Owf35.coll_flat _ (hCf q)]

/-- **The rounds driven by the threshold counter with fixed seed words.** -/
theorem approx_roundsG (n s k h E : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (l w c M kk hh t0 : Nat) (hc : 1 ≤ c) (Cd : Prod (List (List Bool)) (List Bool) -> List (List Bool))
    (hCc : forall q, count (fun _ => true) (Cd q) = Ec f R (q.1 ++ [q.2]))
    (hCl : forall q z, InL z (Cd q) -> z.length = w) (hCf : forall q, Found.Owf35.Flat (Cd q))
    (hkk : kk + 1 = hh + hh) (hNN : (pairsW pts t0).length * 2 ^ kk < pow2 c ^ hh)
    (hM : (R.length ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 : List Bool) :
    Exists fun g : Nat -> List (List Bool) =>
      2 ^ t0 * Ec f R (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (fun y =>
          pow2 (cntB (fun m => cond (Nat.ble (m + 1) M)
            (Nat.ble hh (wcnt (hitZ m (l * w + 1) (SxG Cd l w (ps, y))) (g m))) false) M) * pow2 c) y0 pts) t0 []) ^ l
        + 2 * (pow2 c * pow2 c * 2) ≤ R.length ^ l + 2 * (pow2 c * pow2 c * 2) * 2 ^ t0 := by
  let beta := pow2 c * pow2 c * 2
  -- the seeds
  obtain ⟨g, hg⟩ := seeds_fn (fun m T => T.length = kk /\ (forall z, List.Mem z T -> List.Mem z (allBits (m * (l * w + 1) + m))) /\
      forall q, List.Mem q (pairsW pts t0) ->
        (pow2 m * pow2 c ≤ count (fun _ => true) (SxG Cd l w q) -> Nat.ble hh (wcnt (hitZ m (l * w + 1) (SxG Cd l w q)) T) = true) /\
        (count (fun _ => true) (SxG Cd l w q) * pow2 c ≤ pow2 m -> Nat.ble hh (wcnt (hitZ m (l * w + 1) (SxG Cd l w q)) T) = false))
    (fun m => thr_word (SxG Cd l w) m (l * w + 1) c hc (fun q => len_SxG Cd l w hCl q) (fun q => d_SxG Cd l w hCl hCf q)
      (pairsW pts t0) kk hh hkk hNN) [] M
  refine ⟨g, ?_⟩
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


/-- **At most one consistent circuit is left after t0 rounds with fixed seed words.** -/
theorem approx_oneG (n s k h E : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (l w c M kk hh t0 : Nat) (hc : 1 ≤ c) (Cd : Prod (List (List Bool)) (List Bool) -> List (List Bool))
    (hCc : forall q, count (fun _ => true) (Cd q) = Ec f R (q.1 ++ [q.2]))
    (hCl : forall q z, InL z (Cd q) -> z.length = w) (hCf : forall q, Found.Owf35.Flat (Cd q))
    (hkk : kk + 1 = hh + hh) (hNN : (pairsW pts t0).length * 2 ^ kk < pow2 c ^ hh)
    (hM : (R.length ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 : List Bool)
    (hRl : R.length ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l) :
    Exists fun g : Nat -> List (List Bool) =>
      Ec f R (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (fun y =>
          pow2 (cntB (fun m => cond (Nat.ble (m + 1) M)
            (Nat.ble hh (wcnt (hitZ m (l * w + 1) (SxG Cd l w (ps, y))) (g m))) false) M) * pow2 c) y0 pts) t0 []) ≤ 1 := by
  obtain ⟨g, hg⟩ := approx_roundsG n s k h E R hR f pts hpts hkh hN hno l w c M kk hh t0 hc Cd hCc hCl hCf hkk hNN hM hb y0
  have hb1 : 1 ≤ pow2 c * pow2 c * 2 :=
    Nat.le_trans (Found.Owf1.pow2_pos c) (Nat.le_trans (Nat.le_mul_of_pos_right _ (Found.Owf1.pow2_pos c))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos 1)))
  exact ⟨g, small_of _ _ _ _ l hb1 hRl hl hg⟩


/-- **A small point list on which every well-formed circuit of size s is wrong.** -/
theorem good_setG (n s k h E : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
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
    (hall : forall V, GoodR (n + 1) s V -> List.Mem V R)
    (hno2 : forall V, GoodR (n + 1) s V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y) :
    Exists fun Q : List (List Bool) => Q.length ≤ t0 + 1 /\
      forall V, GoodR (n + 1) s V -> Exists fun y => List.Mem y Q /\ votes y V ≠ f y := by
  obtain ⟨g, hg⟩ := approx_oneG n s k h E R hR f pts hpts hkh hN hno l w c M kk hh t0 hc Cd hCc hCl hCf hkk hNN hM hb y0 hRl hl
  generalize hps : Found.Pnp2638.iterP _ t0 [] = ps at hg
  have hlen : ps.length = t0 := by
    rw [<- hps, len_iterP]
    exact Nat.zero_add t0
  refine ⟨ps ++ fill f d pts (filt (rightAll f ps) R), ?_, ?_⟩
  · rw [Found.Pnp2557.len_app, len_fill, hlen]
    exact Nat.add_le_add_left hg t0
  · exact Found.Pnp2640.complete_good n s f d pts ps (filt (rightAll f ps) R)
      (fun V hV hc' => mem_filt _ V R (rightAll_of f V ps hc') (hall V hV)) hno2


end Found.Pnp2663

#print axioms Found.Pnp2663.cnt_SxG
#print axioms Found.Pnp2663.len_SxG
#print axioms Found.Pnp2663.d_SxG
#print axioms Found.Pnp2663.approx_roundsG
#print axioms Found.Pnp2663.approx_oneG
#print axioms Found.Pnp2663.good_setG
