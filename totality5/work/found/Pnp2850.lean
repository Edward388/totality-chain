/-
  T330 piece 2850. found/Pnp2850 -- H67 path (i), piece K6f-24a: the deciding circuit with all parameters chosen.
  DecC (the conclusion of decide_allF, Pnp2842: one circuit, chosen before the table, outputs 1 on yes-tables and 0 on
  no-tables and has the explicit size) is named, and decide_sg (Pnp2843) is restated with it (decide_sgC). Then all
  parameters are fixed: l = 42, c = 3, E = 7, h = n, k = 2n + 1, L = (2 s0 + 1)(n + 1 + s0), t0 = 42 L, M = 42 L + 4,
  hh = (n + 3) t0 + 1, kk = 2 (n + 3) t0 + 1, and QB, SC as in Pnp2849, discharging every side condition with
  Pnp2845 (par_E, par_hh, cE, cl), Pnp2847 (q_bound) and Pnp2849 (cond_t0, cond_M, cond_QB, cond_SC). So under the
  single hypothesis InPpoly sg, for every n, s0, every list of at most 2^(n+1) points of length n + 1 and every
  default d, the deciding circuit exists with no further side condition (decide_par).
    * DecC, decide_sgC, decide_par.
  CIC dependence: none.
-/
import found.Pnp2849
import found.Pnp2843
namespace Found.Pnp2850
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
open Found.Pnp2676 (HitL)

/-- The conclusion of decide_allF: one circuit decides the gap and has the explicit size. -/
def DecC (n k h L : Nat) (y1 : List Bool) (ys : List (List Bool)) (l M kk hh t0 : Nat) (d : List Bool) (base : Nat)
    (C0 : Circ) (QB SC : Nat) (eP eB : Found.Pnp3.PE) : Prop :=
  Exists fun Cf : Nat -> Nat -> Prod Circ Nat => Exists fun g : Nat -> List (List Bool) =>
    Exists fun Ch : Circ => Exists fun o : Nat => Exists fun Ce : Circ => Exists fun oe : Nat =>
    Exists fun Cd : Circ => Exists fun od : Nat =>
      (forall (f : List Bool -> Bool) (x : Nat -> Bool) (y0' : List Bool),
        (forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z) -> y0'.length = n + 1 ->
        forall (s0' : Nat), (2 * s0' + 1) * (n + 1 + s0') ≤ L -> forall (V : Prod (List Found.Pnp2512.NG) Nat), GoodR (n + 1) s0' V ->
        (forall y : List Bool, y.length = n + 1 -> votes y V = f y) ->
        Found.Pnp2820.outD n L l (fun _ => false) Cf base g hh M y1 ys t0 C0 d Ch o Ce oe Cd od x = true) /\
      (forall (f : List Bool -> Bool), (forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y (y1 :: ys) /\ rdW (runN y C) o ≠ f y) -> (forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y (y1 :: ys) /\ votes y V ≠ f y) ->
        forall (x : Nat -> Bool), (forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z) ->
        Found.Pnp2820.outD n L l (fun _ => false) Cf base g hh M y1 ys t0 C0 d Ch o Ce oe Cd od x = false) /\
      Found.Pnp679.sizeC (Found.Pnp2797.fullR n L base (Found.Pnp2743.iterC n L l (fun _ => false) Cf base g hh M y1 ys t0 C0 []).1 (Found.Pnp2743.iterC n L l (fun _ => false) Cf base g hh M y1 ys t0 C0 []).2 (y1 :: ys) d Ch o Ce oe Cd) ≤
      (Found.Pnp679.sizeC C0 + t0 * ((ys.length + 1) * (n + 2 + (M * (kk * (QB + 1 + SC) + (kk + 1) * (3 * (hh + 1))) +
          (M + 1) * (3 * (M + 1)))) + ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1) + 3 * 2 ^ (n + 1)) +
        L * (Found.Pnp2763.pLen n L (Found.Pnp2684.qlen n t0) + 1 + Found.Pnp3.pe eP (Found.Pnp2763.pLen n L (Found.Pnp2684.qlen n t0)) + 1) +
        (y1 :: ys).length * ((n + 1) + (n + 1) + (L + 2) + 1 + Found.Pnp3.pe eB ((n + 1) + (n + 1) + (L + 2)) + 4)) +
      (((y1 :: ys).length * (n + 1) + (n + 1)) + (3 * (y1 :: ys).length + 1)) +
      (Found.Pnp2763.pLen n L (Found.Pnp2684.qlen n (t0 + 1)) + 1) + Found.Pnp3.pe eP (Found.Pnp2763.pLen n L (Found.Pnp2684.qlen n (t0 + 1)))

theorem decide_sgC (hs : InPpoly Found.Pnp2525.sg) :
    Exists fun e : Found.Pnp3.PE => Exists fun eP : Found.Pnp3.PE => Exists fun eB : Found.Pnp3.PE => forall (n k h E s0 L : Nat) (y1 : List Bool) (ys : List (List Bool)) (_ : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1)
    (_ : k + 1 = (h + 1) + (h + 1)) (_ : (y1 :: ys).length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M kk hh t0 : Nat) (_ : 1 ≤ c) (_ : kk + 1 = hh + hh) (_ : (qbL (pairsW (y1 :: ys) t0)).length * 2 ^ kk < pow2 c ^ hh)
    (_ : ((2 ^ L) ^ l + 1) * pow2 c ≤ pow2 M)
    (_ : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 d : List Bool)
    (_ : (2 ^ L) ^ l ≤ 2 ^ t0) (_ : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (_ : y0.length = n + 1) (_ : (2 * s0 + 1) * (n + 1 + s0) ≤ L) 
    (base : Nat) (C0 : Circ) (_ : d.length = n + 1)
    (QB SC : Nat) (_ : 1 ≤ SC)
    (_ : forall m qd, m < M -> qd < (Found.Pnp2823.qlenF (n + 1) t0 + 1) -> Found.Pnp3.pe e (Found.Pnp2677.hInLen l L n m qd (l * L + 1) (m * (l * L + 1)) m) + 1 ≤ SC)
    (_ : forall m w, m < M -> w ≤ t0 -> Found.Pnp2677.hInLen l L n m (Found.Pnp2684.qlen n w) (l * L + 1) (m * (l * L + 1)) m ≤ QB),
    DecC n k h L y1 ys l M kk hh t0 d base C0 QB SC eP eB :=
  match Found.Pnp2843.decide_sg hs with
  | ⟨e, eP, eB, H⟩ => ⟨e, eP, eB, H⟩

/-- **All parameters chosen: one hypothesis, no side conditions.** -/
theorem decide_par (hs : InPpoly Found.Pnp2525.sg) :
    Exists fun e : Found.Pnp3.PE => Exists fun eP : Found.Pnp3.PE => Exists fun eB : Found.Pnp3.PE =>
    forall (n s0 : Nat) (y1 : List Bool) (ys : List (List Bool)) (_ : (y1 :: ys).length ≤ 2 ^ (n + 1))
      (_ : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1) (d : List Bool) (_ : d.length = n + 1)
      (base : Nat) (C0 : Circ),
      DecC n (n + 1 + n) n ((2 * s0 + 1) * (n + 1 + s0)) y1 ys 42 (((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4) ((((n + 3) * (((2 * s0 + 1) * (n + 1 + s0)) * 42)) + 1) + ((n + 3) * (((2 * s0 + 1) * (n + 1 + s0)) * 42))) (((n + 3) * (((2 * s0 + 1) * (n + 1 + s0)) * 42)) + 1) (((2 * s0 + 1) * (n + 1 + s0)) * 42) d base C0 (Found.Pnp2677.hInLen 42 ((2 * s0 + 1) * (n + 1 + s0)) n (((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4) (Found.Pnp2684.qlen n (((2 * s0 + 1) * (n + 1 + s0)) * 42)) (42 * ((2 * s0 + 1) * (n + 1 + s0)) + 1) ((((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4) * (42 * ((2 * s0 + 1) * (n + 1 + s0)) + 1)) (((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4)) (Found.Pnp3.pe e (Found.Pnp2677.hInLen 42 ((2 * s0 + 1) * (n + 1 + s0)) n (((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4) (Found.Pnp2823.qlenF (n + 1) (((2 * s0 + 1) * (n + 1 + s0)) * 42)) (42 * ((2 * s0 + 1) * (n + 1 + s0)) + 1) ((((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4) * (42 * ((2 * s0 + 1) * (n + 1 + s0)) + 1)) (((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4)) + 1) eP eB :=
  match decide_sgC hs with
  | ⟨e, eP, eB, H⟩ => ⟨e, eP, eB, fun n s0 y1 ys hl hpts d hd base C0 =>
      H n (n + 1 + n) n 7 s0 ((2 * s0 + 1) * (n + 1 + s0)) y1 ys hpts rfl (Found.Pnp2845.par_E n (n + 1 + n) _ rfl hl)
        42 3 (((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4) ((((n + 3) * (((2 * s0 + 1) * (n + 1 + s0)) * 42)) + 1) + ((n + 3) * (((2 * s0 + 1) * (n + 1 + s0)) * 42))) (((n + 3) * (((2 * s0 + 1) * (n + 1 + s0)) * 42)) + 1) (((2 * s0 + 1) * (n + 1 + s0)) * 42) (Nat.le_of_ble_eq_true rfl) rfl
        (Found.Pnp2845.par_hh ((n + 3) * (((2 * s0 + 1) * (n + 1 + s0)) * 42)) ((((n + 3) * (((2 * s0 + 1) * (n + 1 + s0)) * 42)) + 1) + ((n + 3) * (((2 * s0 + 1) * (n + 1 + s0)) * 42))) _ rfl (Found.Pnp2847.q_bound n (((2 * s0 + 1) * (n + 1 + s0)) * 42) (y1 :: ys) hl))
        (Found.Pnp2849.cond_M ((2 * s0 + 1) * (n + 1 + s0)) 42) Found.Pnp2845.cE d d (Found.Pnp2849.cond_t0 ((2 * s0 + 1) * (n + 1 + s0)) 42) Found.Pnp2845.cl hd
        (Nat.le_refl _) base C0 hd (Found.Pnp2677.hInLen 42 ((2 * s0 + 1) * (n + 1 + s0)) n (((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4) (Found.Pnp2684.qlen n (((2 * s0 + 1) * (n + 1 + s0)) * 42)) (42 * ((2 * s0 + 1) * (n + 1 + s0)) + 1) ((((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4) * (42 * ((2 * s0 + 1) * (n + 1 + s0)) + 1)) (((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4)) (Found.Pnp3.pe e (Found.Pnp2677.hInLen 42 ((2 * s0 + 1) * (n + 1 + s0)) n (((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4) (Found.Pnp2823.qlenF (n + 1) (((2 * s0 + 1) * (n + 1 + s0)) * 42)) (42 * ((2 * s0 + 1) * (n + 1 + s0)) + 1) ((((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4) * (42 * ((2 * s0 + 1) * (n + 1 + s0)) + 1)) (((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4)) + 1) (Nat.succ_le_succ (Nat.zero_le _))
        (Found.Pnp2849.cond_SC e 42 ((2 * s0 + 1) * (n + 1 + s0)) n (((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4) (((2 * s0 + 1) * (n + 1 + s0)) * 42)) (Found.Pnp2849.cond_QB 42 ((2 * s0 + 1) * (n + 1 + s0)) n (((2 * s0 + 1) * (n + 1 + s0)) * 42 + 4) (((2 * s0 + 1) * (n + 1 + s0)) * 42))⟩

end Found.Pnp2850

#print axioms Found.Pnp2850.decide_sgC
#print axioms Found.Pnp2850.decide_par
