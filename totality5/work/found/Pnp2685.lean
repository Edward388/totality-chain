/-
  T330 piece 2685. found/Pnp2685 -- H67 path (i), piece K6d-13o: the rounds driven by the circuit counter are the
  rounds driven by hitZ. The rounds (Pnp2658, Pnp2663) pick in each round the point y of pts with least counter value
  A ps y = 2^(cntB ans M) 2^c, where ans m thresholds the count of seed words of g m that hit. Replacing the hitZ
  count by the count read from a circuit choice (Pnp2679.wcntC) gives a counter AC. On every point met in t0 rounds
  the two counters agree (ctr_eq: Pnp2682.wcnt_circB with the context bound Pnp2684.qof_lt and the seed word length),
  so the two round procedures produce the same point list (rounds_eq, from amin_congr and iterP_congr). Everything
  proved about the hitZ rounds (Pnp2663.good_setG, Pnp2670.good_setW) holds for the rounds the circuits run.
    * aminA_congr, amin_congr, iterP_congr, cntB_congr, ctrH, ctrC, ctr_eq, rounds_eq.
  CIC dependence: none.
-/
import found.Pnp2684
namespace Found.Pnp2685
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp679 (Circ)
open Found.Pnp2591 (wcnt)
open Found.Pnp2644 (hitZ)
open Found.Pnp2646 (cntB)
open Found.Pnp2636 (aminA amin)
open Found.Pnp2638 (iterP)
open Found.Pnp2655 (allIn)
open Found.Pnp2679 (Qof wcntC)
open Found.Pnp2682 (CSpecB)

theorem aminA_congr {X : Type} (A B : X -> Nat) : forall (ys : List X) (b : X), (forall y, List.Mem y (b :: ys) -> A y = B y) ->
    aminA A b ys = aminA B b ys
  | [], _, _ => rfl
  | y :: ys, b, h => by
    show aminA A (cond (Nat.ble (A b) (A y)) b y) ys = aminA B (cond (Nat.ble (B b) (B y)) b y) ys
    rw [h b (.head _), h y (.tail _ (.head _))]
    apply aminA_congr A B ys
    intro z hz
    cases e : Nat.ble (B b) (B y) with
    | true =>
      rw [e] at hz
      have hz' : List.Mem z (b :: ys) := hz
      cases hz' with
      | head => exact h _ (.head _)
      | tail _ h' => exact h z (.tail _ (.tail _ h'))
    | false =>
      rw [e] at hz
      have hz' : List.Mem z (y :: ys) := hz
      exact h z (.tail _ hz')

theorem amin_congr {X : Type} (A B : X -> Nat) (y0 : X) : forall ys : List X, (forall y, List.Mem y ys -> A y = B y) ->
    amin A y0 ys = amin B y0 ys
  | [], _ => rfl
  | y :: ys, h => aminA_congr A B ys y h

theorem iterP_congr {X : Type} (pts : List X) (t0 : Nat) (s1 s2 : List X -> X) (hs : forall ps, allIn pts ps -> List.Mem (s1 ps) pts)
    (heq : forall ps, allIn pts ps -> ps.length < t0 -> s1 ps = s2 ps) :
    forall (j : Nat) (ps : List X), allIn pts ps -> ps.length + j = t0 -> iterP s1 j ps = iterP s2 j ps
  | 0, _, _, _ => rfl
  | j + 1, ps, ha, hl => by
    show iterP s1 j (ps ++ [s1 ps]) = iterP s2 j (ps ++ [s2 ps])
    have hlt : ps.length < t0 := by rw [<- hl]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le j)) ps.length
    rw [<- heq ps ha hlt]
    apply iterP_congr pts t0 s1 s2 hs heq j _ (Found.Pnp2655.allIn_snoc pts ps _ ha (hs ps ha))
    rw [Found.Pnp2655.len_snoc, <- hl, Nat.add_right_comm, Nat.add_assoc]

theorem cntB_congr (a b : Nat -> Bool) : forall M, (forall m, m < M -> a m = b m) -> cntB a M = cntB b M
  | 0, _ => rfl
  | M + 1, h => by
    show cntB a M + cond (a M) 1 0 = cntB b M + cond (b M) 1 0
    rw [cntB_congr a b M (fun m hm => h m (Nat.le_succ_of_le hm)), h M (Nat.le_refl _)]

/-- The counter from hitZ. -/
def ctrH (n L l M c hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool)) (y : List Bool) : Nat :=
  pow2 (cntB (fun m => cond (Nat.ble (m + 1) M)
    (Nat.ble hh (wcnt (hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L (ps, y))) (g m))) false) M) * pow2 c

/-- The counter from the circuit choice. -/
def ctrC (n L l M c hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (Cf : Nat -> Nat -> Prod Circ Nat)
    (ps : List (List Bool)) (y : List Bool) : Nat :=
  pow2 (cntB (fun m => cond (Nat.ble (m + 1) M) (Nat.ble hh (wcntC n L l m Cf (Qof f (ps, y)) (g m))) false) M) * pow2 c

theorem ctr_eq (e : Found.Pnp3.PE) (n L l M c hh t0 : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool))
    (Cf : Nat -> Nat -> Prod Circ Nat) (hC : CSpecB e n L l f M (Found.Pnp2684.qlen n t0 + 1) Cf)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m)
    (ps : List (List Bool)) (y : List Bool) (h1 : forall z, List.Mem z ps -> z.length = n + 1) (h2 : y.length = n + 1)
    (ht : ps.length < t0) : ctrC n L l M c hh f g Cf ps y = ctrH n L l M c hh f g ps y := by
  unfold ctrC ctrH
  rw [cntB_congr _ (fun m => cond (Nat.ble (m + 1) M)
    (Nat.ble hh (wcnt (hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L (ps, y))) (g m))) false) M
    (fun m hm => by
      rw [Found.Pnp2682.wcnt_circB e n L l M (Found.Pnp2684.qlen n t0 + 1) m f Cf hC hm (ps, y)
        (Found.Pnp2684.qof_lt n t0 f (ps, y) h1 h2 ht) (g m) (hg m hm)])]

/-- **The circuit rounds are the hitZ rounds.** -/
theorem rounds_eq (e : Found.Pnp3.PE) (n L l M c hh t0 : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool))
    (Cf : Nat -> Nat -> Prod Circ Nat) (hC : CSpecB e n L l f M (Found.Pnp2684.qlen n t0 + 1) Cf)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m)
    (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1) (hne : pts ≠ []) (y0 : List Bool) :
    iterP (fun ps => amin (ctrC n L l M c hh f g Cf ps) y0 pts) t0 [] =
      iterP (fun ps => amin (ctrH n L l M c hh f g ps) y0 pts) t0 [] :=
  iterP_congr pts t0 _ _ (fun _ _ => Found.Pnp2636.amin_mem _ y0 pts hne)
    (fun ps ha hl => amin_congr _ _ y0 pts (fun y hy =>
      ctr_eq e n L l M c hh t0 f g Cf hC hg ps y (fun z hz => hpts z (ha z hz)) (hpts y hy) hl)) t0 [] (fun _ h => nomatch h)
    (Nat.zero_add t0)

end Found.Pnp2685

#print axioms Found.Pnp2685.aminA_congr
#print axioms Found.Pnp2685.amin_congr
#print axioms Found.Pnp2685.iterP_congr
#print axioms Found.Pnp2685.cntB_congr
#print axioms Found.Pnp2685.ctr_eq
#print axioms Found.Pnp2685.rounds_eq
