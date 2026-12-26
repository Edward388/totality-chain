/-
  T330 piece 2812. found/Pnp2812 -- H67 path (i), piece K6f-23a: the circuit decides the gap.
  On the round circuit the output wire is the final query (full_iter, Pnp2799). The query points have the point
  length: round points come from the candidate list and the fill point is a candidate or the default d (qpts_len,
  firstD_len). So on a table with a good circuit V of size s0 the output is 1 (decide_yes, by gap_yes of Pnp2793),
  and on a table for which the final query is false the output is 0 (decide_no; gap_noU of Pnp2810 gives one seed
  list g for which that holds on every no-table).
    * firstD_len, qpts_len, decide_yes, decide_no.
  CIC dependence: none.
-/
import found.Pnp2811
namespace Found.Pnp2812
set_option autoImplicit false
open Found.Pnp679 (Circ rdW rdV evalC)
open Found.Pnp191 (asg)
open Found.Pnp2696 (V QF)
open Found.Pnp2665 (toV)
open Found.Pnp2761 (PrefL pIn)
open Found.Pnp2764 (pInF)
open Found.Pnp2789 (addR recR)

open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)

theorem firstD_len (f : List Bool -> Bool) (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) (k : Nat) (hd : d.length = k) :
    forall pts : List (List Bool), (forall y, List.Mem y pts -> y.length = k) -> (Found.Pnp2640.firstD f V d pts).length = k
  | [], _ => hd
  | y :: ys, hk => by
    show (cond (Nat.beq (cond (votes y V) 1 0) (cond (f y) 1 0)) (Found.Pnp2640.firstD f V d ys) y).length = k
    cases Nat.beq (cond (votes y V) 1 0) (cond (f y) 1 0)
    · exact hk y (.head _)
    · exact firstD_len f V d k hd ys (fun z hz => hk z (.tail _ hz))

theorem qpts_len (n : Nat) (A : List (List Bool) -> List Bool -> Nat) (y0 : List Bool) (hy0 : y0.length = n + 1)
    (pts : List (List Bool)) (hk : forall y, List.Mem y pts -> y.length = n + 1) (t0 : Nat) (z : List Bool) (hz : z.length = n + 1) :
    forall y, List.Mem y (Found.Pnp2638.iterP (fun ps => Found.Pnp2636.amin (A ps) y0 pts) t0 [] ++ [z]) -> y.length = n + 1 := by
  intro y hy
  cases Found.Pnp2691.mem_app_inv y _ [z] hy with
  | inl h => exact Found.Pnp2667.iterP_amin (fun y : List Bool => y.length = n + 1) A y0 hy0 pts hk t0 [] (fun _ h => nomatch h) y h
  | inr h => rw [Found.Pnp2783.mem_one y z h]; exact hz

/-- **Yes side: a table with a good circuit gives output 1.** -/
theorem decide_yes (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
    (g : Nat -> List (List Bool)) (hh M : Nat) (y1 : List Bool) (ys : List (List Bool))
    (t0 : Nat) (hC : forall (ps : List (List Bool)), ps.length < t0 -> (forall z, List.Mem z ps -> z.length = n + 1) -> forall (y : List Bool), y.length = n + 1 -> forall m, m < M -> Found.Pnp2727.LSpec n L l f Cf m (ps, y))
    (x : Nat -> Bool) (c : Nat) (y0 : List Bool)
    (hx : forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z)
    (ho : forall (ps : List (List Bool)), ps.length < t0 -> (forall z, List.Mem z ps -> z.length = n + 1) -> forall (y : List Bool), y.length = n + 1 -> forall m, m < M ->
      (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m)
    (hyk : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1)
    (C0 : Circ) (d : List Bool) (hd : d.length = n + 1)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat)
    (hCh : forall y : List Bool, y.length = Found.Pnp2763.pLen n L (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)).length ->
      rdW (evalC (asg y) Ch) o = PrefL y)
    (hCe : forall y, List.Mem y (y1 :: ys) -> forall z : List Bool,
      z.length = (Found.Pnp2767.ptE y (Found.Pnp2765.srC n L (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) Ch o L [] (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1).2).length ->
      rdW (evalC (asg z) Ce) oe = Found.Pnp2629.evB z)
    (Cd : Circ) (od : Nat) (E : List V)
    (hE : E = pInF n L (QF (((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2 ++ [recR (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).1
      (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).2]).map Found.Pnp2735.prV)) [] L)
    (hCd : forall y : List Bool, y.length = E.length -> rdW (evalC (asg y) Cd) od = PrefL y)
    (hy0 : y0.length = n + 1) (s0 : Nat) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L)
    (V : Prod (List Found.Pnp2512.NG) Nat) (hV : GoodR (n + 1) s0 V) (hf : forall y : List Bool, y.length = n + 1 -> votes y V = f y) :
    rdW (evalC x (Found.Pnp2797.fullR n L base (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2 (y1 :: ys) d Ch o Ce oe Cd))
        ((addR (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).1
          (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).2
          (Found.Pnp2787.fillHV n L base (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (y1 :: ys) d Ch o Ce oe)).length + (E.length + 1) + od) = true := by
  rw [Found.Pnp2799.full_iter n L l f Cf base g hh M y1 ys t0 hC x c y0 hx ho hT hyk C0 d hd Ch o Ce oe hCh hCe Cd od E hE hCd]
  exact Found.Pnp2793.gap_yes n s0 L hL f V hV hf _ (qpts_len n _ y0 hy0 (y1 :: ys) hyk t0 _
    (firstD_len f _ d (n + 1) hd (y1 :: ys) hyk))

/-- **No side: when the final query is false the output is 0.** -/
theorem decide_no (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
    (g : Nat -> List (List Bool)) (hh M : Nat) (y1 : List Bool) (ys : List (List Bool))
    (t0 : Nat) (hC : forall (ps : List (List Bool)), ps.length < t0 -> (forall z, List.Mem z ps -> z.length = n + 1) -> forall (y : List Bool), y.length = n + 1 -> forall m, m < M -> Found.Pnp2727.LSpec n L l f Cf m (ps, y))
    (x : Nat -> Bool) (c : Nat) (y0 : List Bool)
    (hx : forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z)
    (ho : forall (ps : List (List Bool)), ps.length < t0 -> (forall z, List.Mem z ps -> z.length = n + 1) -> forall (y : List Bool), y.length = n + 1 -> forall m, m < M ->
      (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m)
    (hyk : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1)
    (C0 : Circ) (d : List Bool) (hd : d.length = n + 1)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat)
    (hCh : forall y : List Bool, y.length = Found.Pnp2763.pLen n L (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)).length ->
      rdW (evalC (asg y) Ch) o = PrefL y)
    (hCe : forall y, List.Mem y (y1 :: ys) -> forall z : List Bool,
      z.length = (Found.Pnp2767.ptE y (Found.Pnp2765.srC n L (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) Ch o L [] (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1).2).length ->
      rdW (evalC (asg z) Ce) oe = Found.Pnp2629.evB z)
    (Cd : Circ) (od : Nat) (E : List V)
    (hE : E = pInF n L (QF (((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2 ++ [recR (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).1
      (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).2]).map Found.Pnp2735.prV)) [] L)
    (hCd : forall y : List Bool, y.length = E.length -> rdW (evalC (asg y) Cd) od = PrefL y)
    (hq : PrefL (pIn n L (Found.Pnp2762.Qps f
        (Found.Pnp2638.iterP (fun ps' => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps') y0 (y1 :: ys)) t0 [] ++
          [Found.Pnp2640.firstD f (toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f
            (Found.Pnp2638.iterP (fun ps' => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps') y0 (y1 :: ys)) t0 [])) L [])) d (y1 :: ys)]))
        [] L) = false) :
    rdW (evalC x (Found.Pnp2797.fullR n L base (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2 (y1 :: ys) d Ch o Ce oe Cd))
        ((addR (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).1
          (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).2
          (Found.Pnp2787.fillHV n L base (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (y1 :: ys) d Ch o Ce oe)).length + (E.length + 1) + od) = false := by
  rw [Found.Pnp2799.full_iter n L l f Cf base g hh M y1 ys t0 hC x c y0 hx ho hT hyk C0 d hd Ch o Ce oe hCh hCe Cd od E hE hCd]
  exact hq

end Found.Pnp2812

#print axioms Found.Pnp2812.firstD_len
#print axioms Found.Pnp2812.qpts_len
#print axioms Found.Pnp2812.decide_yes
#print axioms Found.Pnp2812.decide_no
