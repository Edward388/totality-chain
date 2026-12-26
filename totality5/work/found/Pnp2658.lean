/-
  T330 piece 2658. found/Pnp2658 -- H67 path (i), piece K6d-10: the rounds driven by the threshold counter.
  For each point (ps, y) met in t0 rounds (the finite list pairsW pts t0 of Pnp2655) the counted list is
  Sx (ps, y) = dumL (codes of the circuits of R consistent with ps ++ [y]) l w (Pnp2654, Pnp2656): it has
  Ec(ps ++ [y])^l + 1 distinct entries. For every hash length m < M one seed word T_m, chosen once by Pnp2644.thr_word
  for all these points at the same time (seeds_fn: finitely many existence statements give one function), gives the
  threshold answers; A(ps, y) = 2^(cntB ans M) 2^c then lies between Ec^l and beta (Ec^l + 1), beta = 2^(2c+1)
  (counter_ok, Pnp2654.counter_bounds). Picking y with least A in each round (round_stepB) halves Ec^l up to 2 beta
  (approx_rounds):
      2^t0 Ec(after t0 rounds)^l + 2 beta <= |R|^l + 2 beta 2^t0.
  The seed words are fixed advice; nothing random is used.
    * seeds_fn, cnt_Sx, len_Sx, d_Sx, round_stepB, approx_rounds.
  CIC dependence: none.
-/
import found.Pnp2657
namespace Found.Pnp2658
set_option autoImplicit false
open Found.Pnp8 (InL allBits)
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Owf1 (count beqL)
open Found.Owf8 (sumL)
open Found.Pnp2591 (wcnt)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2641 (Ec good_round)
open Found.Pnp2644 (hitZ thr_word)
open Found.Pnp2646 (cntB)
open Found.Pnp2654 (dumL counter_bounds)
open Found.Pnp2655 (DomW pairsW)
open Found.Pnp2656 (idxL)

/-- Finitely many existence statements give one function. -/
theorem seeds_fn {Y : Type} (Q : Nat -> Y -> Prop) (hQ : forall m, Exists fun T => Q m T) (d : Y) : forall M : Nat,
    Exists fun g : Nat -> Y => forall m, m < M -> Q m (g m)
  | 0 => ⟨fun _ => d, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | M + 1 => by
    obtain ⟨g, hg⟩ := seeds_fn Q hQ d M
    obtain ⟨T, hT⟩ := hQ M
    refine ⟨fun m => cond (Nat.beq m M) T (g m), fun m hm => ?_⟩
    cases e : Nat.beq m M with
    | true =>
      have em : m = M := LibMod.beq_true e
      show Q m (cond (Nat.beq m M) T (g m))
      rw [e, em]; exact hT
    | false =>
      show Q m (cond (Nat.beq m M) T (g m))
      rw [e]
      cases Found.Pnp2558.le_cases m M (Nat.le_of_lt_succ hm) with
      | inl em => rw [em, LibMod.beq_self] at e; exact nomatch e
      | inr hl => exact hg m hl

/-- The counted list at a point. -/
def Sx (f : List Bool -> Bool) (R : List (Prod (List NG) Nat)) (l w : Nat)
    (q : Prod (List (List Bool)) (List Bool)) : List (List Bool) :=
  dumL (idxL w (rightAll f (q.1 ++ [q.2])) 0 R) l w

theorem cnt_Sx (f : List Bool -> Bool) (R : List (Prod (List NG) Nat)) (l w : Nat) (q : Prod (List (List Bool)) (List Bool)) :
    count (fun _ => true) (Sx f R l w q) = Ec f R (q.1 ++ [q.2]) ^ l + 1 := by
  show count (fun _ => true) (dumL (idxL w (rightAll f (q.1 ++ [q.2])) 0 R) l w) = _
  rw [Found.Pnp2654.cnt_dum, Found.Pnp2656.cnt_idx]
  rfl

theorem len_Sx (f : List Bool -> Bool) (R : List (Prod (List NG) Nat)) (l w : Nat) (q : Prod (List (List Bool)) (List Bool)) :
    forall z, InL z (Sx f R l w q) -> z.length = l * w + 1 :=
  Found.Pnp2654.len_dum _ l w (Found.Pnp2656.len_idx w _ 0 R)

theorem d_Sx (f : List Bool -> Bool) (R : List (Prod (List NG) Nat)) (l w : Nat) (hR : R.length ≤ pow2 w)
    (q : Prod (List (List Bool)) (List Bool)) :
    sumL (fun z => count (fun z' => beqL z' z) (Sx f R l w q)) (Sx f R l w q) = count (fun _ => true) (Sx f R l w q) := by
  show sumL (fun z => count (fun z' => beqL z' z) (dumL (idxL w (rightAll f (q.1 ++ [q.2])) 0 R) l w))
    (dumL (idxL w (rightAll f (q.1 ++ [q.2])) 0 R) l w) = count (fun _ => true) (dumL (idxL w (rightAll f (q.1 ++ [q.2])) 0 R) l w)
  rw [Found.Pnp2654.d_dum _ l w (Found.Pnp2656.len_idx w _ 0 R), Found.Pnp2654.cnt_dum, Found.Pnp2656.d_idx w _ R hR]

/-- One round with the values B y of a counter for fixed ps. -/
theorem round_stepB {X : Type} (B : X -> Nat) (E : List X -> Nat) (beta D l : Nat) (y0 : X) (ps cands : List X)
    (hne : cands ≠ [])
    (hlo : forall y, List.Mem y cands -> E (ps ++ [y]) ^ l ≤ B y)
    (hhi : forall y, List.Mem y cands -> B y ≤ beta * (E (ps ++ [y]) ^ l + 1))
    (ystar : X) (hs : List.Mem ystar cands) (hg : (D + 1) * E (ps ++ [ystar]) ≤ D * E ps) :
    (D + 1) ^ l * E (ps ++ [Found.Pnp2636.amin B y0 cands]) ^ l ≤ beta * D ^ l * E ps ^ l + beta * (D + 1) ^ l := by
  have hm := Found.Pnp2636.amin_mem B y0 cands hne
  have h1 : E (ps ++ [Found.Pnp2636.amin B y0 cands]) ^ l ≤ beta * (E (ps ++ [ystar]) ^ l + 1) :=
    Nat.le_trans (hlo _ hm) (Nat.le_trans (Found.Pnp2636.amin_le B y0 cands ystar hs) (hhi ystar hs))
  have h2 : ((D + 1) * E (ps ++ [ystar])) ^ l ≤ (D * E ps) ^ l := Found.Pnp2648.pow_le_l _ _ hg l
  rw [Found.Pnp2648.mul_pow', Found.Pnp2648.mul_pow'] at h2
  refine Nat.le_trans (Nat.mul_le_mul_left _ h1) ?_
  have e2 : (D + 1) ^ l * (beta * (E (ps ++ [ystar]) ^ l + 1)) =
      beta * ((D + 1) ^ l * E (ps ++ [ystar]) ^ l) + beta * (D + 1) ^ l := by lib_nat
  have e3 : beta * D ^ l * E ps ^ l = beta * (D ^ l * E ps ^ l) := by lib_nat
  rw [e2, e3]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _

/-- **The rounds driven by the threshold counter with fixed seed words.** -/
theorem approx_rounds (n s k h E : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y)
    (l w c M kk hh t0 : Nat) (hc : 1 ≤ c) (hw : R.length ≤ pow2 w)
    (hkk : kk + 1 = hh + hh) (hNN : (pairsW pts t0).length * 2 ^ kk < pow2 c ^ hh)
    (hM : (R.length ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 : List Bool) :
    Exists fun g : Nat -> List (List Bool) =>
      2 ^ t0 * Ec f R (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (fun y =>
          pow2 (cntB (fun m => cond (Nat.ble (m + 1) M)
            (Nat.ble hh (wcnt (hitZ m (l * w + 1) (Sx f R l w (ps, y))) (g m))) false) M) * pow2 c) y0 pts) t0 []) ^ l
        + 2 * (pow2 c * pow2 c * 2) ≤ R.length ^ l + 2 * (pow2 c * pow2 c * 2) * 2 ^ t0 := by
  let beta := pow2 c * pow2 c * 2
  -- the seeds
  obtain ⟨g, hg⟩ := seeds_fn (fun m T => T.length = kk /\ (forall z, List.Mem z T -> List.Mem z (allBits (m * (l * w + 1) + m))) /\
      forall q, List.Mem q (pairsW pts t0) ->
        (pow2 m * pow2 c ≤ count (fun _ => true) (Sx f R l w q) -> Nat.ble hh (wcnt (hitZ m (l * w + 1) (Sx f R l w q)) T) = true) /\
        (count (fun _ => true) (Sx f R l w q) * pow2 c ≤ pow2 m -> Nat.ble hh (wcnt (hitZ m (l * w + 1) (Sx f R l w q)) T) = false))
    (fun m => thr_word (Sx f R l w) m (l * w + 1) c hc (fun q => len_Sx f R l w q) (fun q => d_Sx f R l w hw q)
      (pairsW pts t0) kk hh hkk hNN) [] M
  refine ⟨g, ?_⟩
  let ans : Prod (List (List Bool)) (List Bool) -> Nat -> Bool := fun q m =>
    cond (Nat.ble (m + 1) M) (Nat.ble hh (wcnt (hitZ m (l * w + 1) (Sx f R l w q)) (g m))) false
  -- the counter is right on the points met
  have hcount : forall q, List.Mem q (pairsW pts t0) ->
      Ec f R (q.1 ++ [q.2]) ^ l < pow2 (cntB (ans q) M) * pow2 c /\
      pow2 (cntB (ans q) M) * pow2 c ≤ beta * (Ec f R (q.1 ++ [q.2]) ^ l + 1) := fun q hq => by
    have hK := cnt_Sx f R l w q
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

end Found.Pnp2658

#print axioms Found.Pnp2658.seeds_fn
#print axioms Found.Pnp2658.cnt_Sx
#print axioms Found.Pnp2658.len_Sx
#print axioms Found.Pnp2658.d_Sx
#print axioms Found.Pnp2658.round_stepB
#print axioms Found.Pnp2658.approx_rounds
