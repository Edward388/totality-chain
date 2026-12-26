/-
  T330 piece 2799. found/Pnp2799 -- H67 path (i), piece K6f-21k: the whole circuit on the round circuit.
  Take R1, R2 = iterC (all t0 rounds, Pnp2743) started from a circuit C0 with no records. By iter_valI (Pnp2779) its
  records read the round points P = iterP (amin (ctrH ... g) y0 (y1 :: ys)) t0 [] and satisfy the record invariants,
  so full_valR (Pnp2797) applies: the output wire of fullR on the round circuit is PrefL (pIn n L (Qps f (P ++
  [firstD f V0 d (y1 :: ys)])) [] L) (full_iter), the query of gap_no / gap_yes (Pnp2793) for the same seeds g.
    * full_iter.
  CIC dependence: none.
-/
import found.Pnp2798
namespace Found.Pnp2799
set_option autoImplicit false
open Found.Pnp679 (Circ rdW rdV evalC)
open Found.Pnp191 (asg)
open Found.Pnp2696 (V QF)
open Found.Pnp2665 (toV)
open Found.Pnp2761 (PrefL pIn)
open Found.Pnp2764 (pInF)
open Found.Pnp2789 (addR recR)

/-- **The output wire of the whole circuit on the rounds.** -/
theorem full_iter (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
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
    (hCd : forall y : List Bool, y.length = E.length -> rdW (evalC (asg y) Cd) od = PrefL y) :
    rdW (evalC x (Found.Pnp2797.fullR n L base (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2 (y1 :: ys) d Ch o Ce oe Cd))
        ((addR (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).1
          (Found.Pnp2777.fillH n L (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) (y1 :: ys) d Ch o Ce oe).2
          (Found.Pnp2787.fillHV n L base (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (QF ((Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2.map Found.Pnp2735.prV)) (y1 :: ys) d Ch o Ce oe)).length + (E.length + 1) + od) =
      PrefL (pIn n L (Found.Pnp2762.Qps f
        (Found.Pnp2638.iterP (fun ps' => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps') y0 (y1 :: ys)) t0 [] ++
          [Found.Pnp2640.firstD f (toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f
            (Found.Pnp2638.iterP (fun ps' => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps') y0 (y1 :: ys)) t0 [])) L [])) d (y1 :: ys)]))
        [] L) := by
  obtain ⟨hP, _, hWK, hv⟩ := Found.Pnp2779.iter_valI n L l f Cf base g hh M y1 ys t0 hC x c y0 hx ho hT hyk t0 C0 [] []
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) rfl (Nat.le_of_eq (Nat.zero_add t0))
  exact Found.Pnp2797.full_valR x n L base f (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).1 (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t0 C0 []).2 _ hP hWK hv (y1 :: ys) d hd hyk hx Ch o Ce oe hCh hCe Cd od E hE hCd

end Found.Pnp2799

#print axioms Found.Pnp2799.full_iter
