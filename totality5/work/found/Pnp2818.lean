/-
  T330 piece 2818. found/Pnp2818 -- H67 path (i), piece K6f-23d: one circuit decides the gap for every table.
  decide_yes and decide_no (Pnp2812) speak of the round circuit built from the table f itself. By iterC_f (Pnp2816)
  that circuit is the same for every table, so it can be built once from a fixed table f0: the hypotheses on the
  PrefL and evB circuits (hCh, hCe, hE) and the conclusion are then stated with f0, and the decision still holds for
  every table f (decide_yesU, decide_noU). The circuit no longer depends on the function it is tested on.
    * decide_yesU, decide_noU.
  CIC dependence: none.
-/
import found.Pnp2817
namespace Found.Pnp2818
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

/-- **Yes side with the circuit built from a fixed table f0.** -/
theorem decide_yesU (n L l : Nat) (f f0 : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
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
    (hCh : forall y : List Bool, y.length = Found.Pnp2763.pLen n L (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)).length ->
      rdW (evalC (asg y) Ch) o = PrefL y)
    (hCe : forall y, List.Mem y (y1 :: ys) -> forall z : List Bool,
      z.length = (Found.Pnp2767.ptE y (Found.Pnp2765.srC n L (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) Ch o L [] (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1).2).length ->
      rdW (evalC (asg z) Ce) oe = Found.Pnp2629.evB z)
    (Cd : Circ) (od : Nat) (E : List V)
    (hE : E = pInF n L (QF (((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2 ++ [recR (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).1
      (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).2]).map Found.Pnp2735.prV)) [] L)
    (hCd : forall y : List Bool, y.length = E.length -> rdW (evalC (asg y) Cd) od = PrefL y)
    (hy0 : y0.length = n + 1) (s0 : Nat) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L)
    (V : Prod (List Found.Pnp2512.NG) Nat) (hV : GoodR (n + 1) s0 V) (hf : forall y : List Bool, y.length = n + 1 -> votes y V = f y) :
    rdW (evalC x (Found.Pnp2797.fullR n L base (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2 (y1 :: ys) d Ch o Ce oe Cd))
        ((addR (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).1
          (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).2
          (Found.Pnp2787.fillHV n L base (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (y1 :: ys) d Ch o Ce oe)).length + (E.length + 1) + od) = true := by
  rw [Found.Pnp2816.iterC_f n L l f0 f Cf base g hh M y1 ys t0 C0 []] at hCh hCe hE ⊢
  exact Found.Pnp2812.decide_yes n L l f Cf base g hh M y1 ys t0 hC x c y0 hx ho hT hyk C0 d hd Ch o Ce oe hCh hCe Cd od E hE hCd hy0 s0 hL V hV hf

/-- **No side with the circuit built from a fixed table f0.** -/
theorem decide_noU (n L l : Nat) (f f0 : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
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
    (hCh : forall y : List Bool, y.length = Found.Pnp2763.pLen n L (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)).length ->
      rdW (evalC (asg y) Ch) o = PrefL y)
    (hCe : forall y, List.Mem y (y1 :: ys) -> forall z : List Bool,
      z.length = (Found.Pnp2767.ptE y (Found.Pnp2765.srC n L (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) Ch o L [] (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1).2).length ->
      rdW (evalC (asg z) Ce) oe = Found.Pnp2629.evB z)
    (Cd : Circ) (od : Nat) (E : List V)
    (hE : E = pInF n L (QF (((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2 ++ [recR (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).1
      (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).2]).map Found.Pnp2735.prV)) [] L)
    (hCd : forall y : List Bool, y.length = E.length -> rdW (evalC (asg y) Cd) od = PrefL y)
    (hq : PrefL (pIn n L (Found.Pnp2762.Qps f
        (Found.Pnp2638.iterP (fun ps' => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps') y0 (y1 :: ys)) t0 [] ++
          [Found.Pnp2640.firstD f (toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f
            (Found.Pnp2638.iterP (fun ps' => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps') y0 (y1 :: ys)) t0 [])) L [])) d (y1 :: ys)]))
        [] L) = false) :
    rdW (evalC x (Found.Pnp2797.fullR n L base (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2 (y1 :: ys) d Ch o Ce oe Cd))
        ((addR (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).1
          (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).2
          (Found.Pnp2787.fillHV n L base (Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f0 Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (y1 :: ys) d Ch o Ce oe)).length + (E.length + 1) + od) = false := by
  rw [Found.Pnp2816.iterC_f n L l f0 f Cf base g hh M y1 ys t0 C0 []] at hCh hCe hE ⊢
  exact Found.Pnp2812.decide_no n L l f Cf base g hh M y1 ys t0 hC x c y0 hx ho hT hyk C0 d hd Ch o Ce oe hCh hCe Cd od E hE hCd hq

end Found.Pnp2818

#print axioms Found.Pnp2818.decide_yesU
#print axioms Found.Pnp2818.decide_noU
