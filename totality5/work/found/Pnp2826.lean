/-
  T330 piece 2826. found/Pnp2826 -- H67 path (i), piece K6f-23f4: one seed list with the length fact for every m.
  The counter ctrH (Pnp2685) reads the seed list g only at m < M (its answers are cut by m + 1 <= M). So the list
  gT g M, equal to g below M and empty from M on, gives the same counter (ctrH_gT), the same choices (amin_congr) and
  the same rounds (iterP_congr, iter_gT). Its words have the right length at every m (gT_hT), which is the form the
  round circuit asks for (hypothesis hT of decide_pp, Pnp2820). With gap_noUT (Pnp2824) this gives gap_noUA: one seed
  list, with the length fact for all m, for which the final query is false on every no-table.
    * gT, gT_hT, cntB_congr, ctrH_gT, aminA_congr, amin_congr, iterP_congr, iter_gT, gap_noUA.
  CIC dependence: none.
-/
import found.Pnp2825
namespace Found.Pnp2826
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

/-- The seed list cut off at M. -/
def gT (g : Nat -> List (List Bool)) (M m : Nat) : List (List Bool) := cond (Nat.blt m M) (g m) []

theorem gT_hT (g : Nat -> List (List Bool)) (M l L : Nat)
    (hT : forall m, m < M -> forall z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) :
    forall m z, List.Mem z (gT g M m) -> z.length = m * (l * L + 1) + m := fun m z hz => by
  unfold gT at hz
  cases h : Nat.blt m M with
  | true => rw [h] at hz; exact hT m (Found.Pnp2822.blt_true m M h) z hz
  | false => rw [h] at hz; exact nomatch hz

theorem cntB_congr (a b : Nat -> Bool) : forall M, (forall m, m < M -> a m = b m) -> cntB a M = cntB b M
  | 0, _ => rfl
  | M + 1, h => by
    show cntB a M + cond (a M) 1 0 = cntB b M + cond (b M) 1 0
    rw [cntB_congr a b M (fun m hm => h m (Nat.le_succ_of_le hm)), h M (Nat.lt_succ_self M)]

theorem gT_eq (g : Nat -> List (List Bool)) (M m : Nat) (h : Nat.ble (m + 1) M = true) : gT g M m = g m := by
  unfold gT
  show cond (Nat.ble (m + 1) M) (g m) [] = g m
  rw [h]
  rfl

theorem ctrH_gT (n L l M c hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool)) (y : List Bool) :
    Found.Pnp2685.ctrH n L l M c hh f (gT g M) ps y = Found.Pnp2685.ctrH n L l M c hh f g ps y := by
  unfold Found.Pnp2685.ctrH
  rw [cntB_congr (fun m => cond (Nat.ble (m + 1) M) (Nat.ble hh (wcnt (hitZ m (l * L + 1) (SxG (CdW n L L f) l L (ps, y))) (gT g M m))) false)
    (fun m => cond (Nat.ble (m + 1) M) (Nat.ble hh (wcnt (hitZ m (l * L + 1) (SxG (CdW n L L f) l L (ps, y))) (g m))) false) M
    (fun m _ => by
      show cond (Nat.ble (m + 1) M) (Nat.ble hh (wcnt (hitZ m (l * L + 1) (SxG (CdW n L L f) l L (ps, y))) (gT g M m))) false =
        cond (Nat.ble (m + 1) M) (Nat.ble hh (wcnt (hitZ m (l * L + 1) (SxG (CdW n L L f) l L (ps, y))) (g m))) false
      cases h : Nat.ble (m + 1) M with
      | true => rw [gT_eq g M m h]
      | false => rfl)]

theorem aminA_congr {X : Type} (A B : X -> Nat) (h : forall y, A y = B y) : forall (b : X) (ys : List X),
    Found.Pnp2636.aminA A b ys = Found.Pnp2636.aminA B b ys
  | _, [] => rfl
  | b, y :: ys => by
    show Found.Pnp2636.aminA A (cond (Nat.ble (A b) (A y)) b y) ys = Found.Pnp2636.aminA B (cond (Nat.ble (B b) (B y)) b y) ys
    rw [h b, h y, aminA_congr A B h _ ys]

theorem amin_congr {X : Type} (A B : X -> Nat) (h : forall y, A y = B y) (y0 : X) : forall ys : List X,
    Found.Pnp2636.amin A y0 ys = Found.Pnp2636.amin B y0 ys
  | [] => rfl
  | y :: ys => aminA_congr A B h y ys

theorem iterP_congr {X : Type} (F G : List X -> X) (h : forall ps, F ps = G ps) : forall (t : Nat) (ps : List X),
    Found.Pnp2638.iterP F t ps = Found.Pnp2638.iterP G t ps
  | 0, _ => rfl
  | t + 1, ps => by
    show Found.Pnp2638.iterP F t (ps ++ [F ps]) = Found.Pnp2638.iterP G t (ps ++ [G ps])
    rw [h ps, iterP_congr F G h t]

theorem iter_gT (n L l M c hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (y0 : List Bool)
    (pts : List (List Bool)) (t0 : Nat) :
    Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f (gT g M) ps) y0 pts) t0 [] =
      Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [] :=
  iterP_congr _ _ (fun ps => amin_congr _ _ (fun y => ctrH_gT n L l M c hh f g ps y) y0 pts) t0 []

/-- **One seed list with lengths at every m; the final query is false on every no-table.** -/
theorem gap_noUA (n k h E s0 L : Nat) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M kk hh t0 : Nat) (hc : 1 ≤ c) (hkk : kk + 1 = hh + hh) (hNN : (qbL (pairsW pts t0)).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((2 ^ L) ^ l + 1) * pow2 c ≤ pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 d : List Bool)
    (hRl : (2 ^ L) ^ l ≤ 2 ^ t0) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (hy0 : y0.length = n + 1) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L) :
    Exists fun g : Nat -> List (List Bool) => (forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) /\ forall f : List Bool -> Bool,
      (forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y) ->
      (forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y) ->
      Found.Pnp2761.PrefL (Found.Pnp2761.pIn n L (Found.Pnp2762.Qps f
        (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [] ++
          [Found.Pnp2640.firstD f (Found.Pnp2665.toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f
            (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 pts) t0 [])) L [])) d pts]))
        [] L) = false := by
  obtain ⟨g, hT, hg⟩ := Found.Pnp2824.gap_noUT n k h E s0 L pts hpts hkh hN l c M kk hh t0 hc hkk hNN hM hb y0 d hRl hl hy0 hL
  refine ⟨gT g M, gT_hT g M l L hT, fun f hno hno2 => ?_⟩
  rw [iter_gT n L l M c hh f g y0 pts t0]
  exact hg f hno hno2

end Found.Pnp2826

#print axioms Found.Pnp2826.gT_hT
#print axioms Found.Pnp2826.cntB_congr
#print axioms Found.Pnp2826.gT_eq
#print axioms Found.Pnp2826.ctrH_gT
#print axioms Found.Pnp2826.aminA_congr
#print axioms Found.Pnp2826.amin_congr
#print axioms Found.Pnp2826.iterP_congr
#print axioms Found.Pnp2826.iter_gT
#print axioms Found.Pnp2826.gap_noUA
