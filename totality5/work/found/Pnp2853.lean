/-
  T330 piece 2853. found/Pnp2853 -- H67 path (i), piece K6f-24c: the deciding circuit on truth tables.
  The gap instances at input length n + 1 (tables of length 2^(n+1)) are named by explicit size functions:
  yesE s n T (some NAND circuit with at most s n gates has table T) and noE S n T (no NAND circuit with at most S n
  gates has table T). With the points allBits (n + 1) (Pnp2851.ab_cons, ab_len), base 0, default the first point and
  the table read as input (inp_tab), the hypotheses of decide_par (Pnp2850) hold: a yes-table gives a good voting
  circuit that votes the table (yes_votes), and on a no-table every circuit of at most Sp n (s n) gates, with
  Sp = 3 + (2n+1) L + 3(n+1)(2n+1) + L, differs from the table at a point (no_diff). So under InPpoly sg, for every
  size function s and every n there is one circuit C and wire w with |C| <= szF n (s n) ... and
  C(T)_w = 1 on yesE s n T and 0 on noE (Sp (s)) n T (decide_tab).
    * Lv, t0v, Mv, hhv, kkv, QBv, SCv, Sp, szF, yesE, noE, decide_tab.
  CIC dependence: none.
-/
import found.Pnp2851
namespace Found.Pnp2853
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
open Found.Pnp2663 (SxG)
open Found.Pnp2665 (CdW RW)
open Found.Pnp2806 (QP qbL)
open Found.Pnp2807 (CdB)
open Found.Pnp2641 (Ec)
open Found.Pnp2644 (hitZ)
open Found.Pnp2655 (pairsW)
open Found.Pnp2753 (selG)
open Found.Pnp2806 (qbL)
open Found.Pnp679 (Circ InPpoly)
open Found.Pnp2512 (tabN)

def Lv (n s0 : Nat) : Nat := (2 * s0 + 1) * (n + 1 + s0)
def t0v (n s0 : Nat) : Nat := Lv n s0 * 42
def Mv (n s0 : Nat) : Nat := Lv n s0 * 42 + 4
def hhv (n s0 : Nat) : Nat := (n + 3) * t0v n s0 + 1
def kkv (n s0 : Nat) : Nat := ((n + 3) * t0v n s0 + 1) + (n + 3) * t0v n s0
def QBv (n s0 : Nat) : Nat :=
  Found.Pnp2677.hInLen 42 (Lv n s0) n (Mv n s0) (Found.Pnp2684.qlen n (t0v n s0)) (42 * Lv n s0 + 1) (Mv n s0 * (42 * Lv n s0 + 1)) (Mv n s0)
def SCv (e : Found.Pnp3.PE) (n s0 : Nat) : Nat :=
  Found.Pnp3.pe e (Found.Pnp2677.hInLen 42 (Lv n s0) n (Mv n s0) (Found.Pnp2823.qlenF (n + 1) (t0v n s0)) (42 * Lv n s0 + 1)
    (Mv n s0 * (42 * Lv n s0 + 1)) (Mv n s0)) + 1

/-- The no-side size: every circuit the decider must reject. -/
def Sp (n s0 : Nat) : Nat := 3 + (n + 1 + n) * Lv n s0 + 3 * (n + 1) * (n + 1 + n) + Lv n s0

/-- The size of the deciding circuit (ly + 1 points, start circuit of size c0). -/
def szF (n s0 : Nat) (e eP eB : Found.Pnp3.PE) (ly c0 : Nat) : Nat :=
  (c0 + (t0v n s0) * ((ly + 1) * (n + 2 + ((Mv n s0) * ((kkv n s0) * ((QBv n s0) + 1 + (SCv e n s0)) + ((kkv n s0) + 1) * (3 * ((hhv n s0) + 1))) +
          ((Mv n s0) + 1) * (3 * ((Mv n s0) + 1)))) + ly * (3 * (Mv n s0) + 1 + (4 * ((Mv n s0) + 1) + 4 * (n + 1))) + (n + 1) + 3 * 2 ^ (n + 1)) +
        (Lv n s0) * (Found.Pnp2763.pLen n (Lv n s0) (Found.Pnp2684.qlen n (t0v n s0)) + 1 + Found.Pnp3.pe eP (Found.Pnp2763.pLen n (Lv n s0) (Found.Pnp2684.qlen n (t0v n s0))) + 1) +
        (ly + 1) * ((n + 1) + (n + 1) + ((Lv n s0) + 2) + 1 + Found.Pnp3.pe eB ((n + 1) + (n + 1) + ((Lv n s0) + 2)) + 4)) +
      (((ly + 1) * (n + 1) + (n + 1)) + (3 * (ly + 1) + 1)) +
      (Found.Pnp2763.pLen n (Lv n s0) (Found.Pnp2684.qlen n ((t0v n s0) + 1)) + 1) + Found.Pnp3.pe eP (Found.Pnp2763.pLen n (Lv n s0) (Found.Pnp2684.qlen n ((t0v n s0) + 1)))

/-- Yes-tables at input length n + 1: some circuit with at most s n gates. -/
def yesE (s : Nat -> Nat) (n : Nat) (T : List Bool) : Prop :=
  T.length = 2 ^ (n + 1) /\ Exists fun C : List NG => Exists fun o : Nat =>
    C.length ≤ s n /\ WFC (n + 1) 0 C /\ o < n + 1 + C.length /\ tabN (n + 1) C o = T

/-- No-tables at input length n + 1: no circuit with at most S n gates. -/
def noE (S : Nat -> Nat) (n : Nat) (T : List Bool) : Prop :=
  T.length = 2 ^ (n + 1) /\ forall (C : List NG) (o : Nat),
    C.length ≤ S n -> WFC (n + 1) 0 C -> o < n + 1 + C.length -> Not (tabN (n + 1) C o = T)

/-- **The deciding circuit on truth tables.** -/
theorem decide_tab (hs : InPpoly Found.Pnp2525.sg) :
    Exists fun e : Found.Pnp3.PE => Exists fun eP : Found.Pnp3.PE => Exists fun eB : Found.Pnp3.PE =>
    forall (s : Nat -> Nat) (n : Nat), Exists fun C : Circ => Exists fun w : Nat =>
      Exists fun ly : Nat => ly + 1 = 2 ^ (n + 1) /\ Found.Pnp679.sizeC C ≤ szF n (s n) e eP eB ly 0 /\
      forall T : List Bool,
        (yesE s n T -> rdW (Found.Pnp679.evalC (Found.Pnp191.asg T) C) w = true) /\
        (noE (fun n => Sp n (s n)) n T -> rdW (Found.Pnp679.evalC (Found.Pnp191.asg T) C) w = false) := by
  obtain ⟨e, eP, eB, H⟩ := Found.Pnp2850.decide_par hs
  refine ⟨e, eP, eB, fun s n => ?_⟩
  obtain ⟨y1, ys, hab⟩ := Found.Pnp2851.ab_cons (n + 1)
  have hlen : (y1 :: ys).length = 2 ^ (n + 1) := by rw [<- hab]; exact LibAccRestrict.len_allBits (n + 1)
  have hpts : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1 :=
    fun y hy => Found.Pnp2851.ab_len (n + 1) y (by rw [hab]; exact hy)
  have hd : y1.length = n + 1 := hpts y1 (.head _)
  obtain ⟨Cf, g, Ch, o, Ce, oe, Cd, od, hyes, hno, hsz⟩ := H n (s n) y1 ys (Nat.le_of_eq hlen) hpts y1 hd 0 []
  refine ⟨?C, ?w, ys.length, hlen, ?sz, fun T => ⟨fun hy => ?yes, fun hn => ?no⟩⟩
  case sz => exact hsz
  case yes =>
    obtain ⟨_, C', o', hc, hwf, ho, htab⟩ := hy
    exact hyes (fun z => rdW T (Found.Pnp2694.idx z)) (Found.Pnp191.asg T) y1 (fun z _ => Found.Pnp2851.inp_tab T z) hd
      (s n) (Nat.le_refl _) (C', o') ⟨hwf, ho, hc⟩
      (fun y hy' => by rw [Found.Pnp2851.yes_votes (n + 1) C' o' y hy', htab])
  case no =>
    obtain ⟨hT, hn'⟩ := hn
    exact hno (fun z => rdW T (Found.Pnp2694.idx z))
      (fun C o' hwf ho hc => by
        obtain ⟨y, hy, hne⟩ := Found.Pnp2851.no_diff (n + 1) T hT C o'
          (hn' C o' (Nat.le_trans hc (Nat.le_add_right _ _)) hwf ho)
        exact ⟨y, by rw [hab] at hy; exact hy, hne⟩)
      (fun V hV => by
        obtain ⟨hwf, ho, hc⟩ := hV
        obtain ⟨y, hy, hne⟩ := Found.Pnp2851.no_diff (n + 1) T hT V.1 V.2
          (hn' V.1 V.2 (Nat.le_trans hc (Nat.le_add_left _ _)) hwf ho)
        exact ⟨y, by rw [hab] at hy; exact hy, hne⟩)
      (Found.Pnp191.asg T) (fun z _ => Found.Pnp2851.inp_tab T z)

end Found.Pnp2853

#print axioms Found.Pnp2853.decide_tab
