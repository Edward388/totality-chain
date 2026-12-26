/-
  T330 piece 2791. found/Pnp2791 -- H67 path (i), piece K6f-21h3: the final query wire.
  On a circuit C3 whose point records W satisfy the record invariants (wires inside C3, value wires carry f), the
  final query decC = qGad C3 (pInF n L (QF (W.map prV)) [] L) Ch asks the PrefL circuit Ch on the honest input of
  the context of W with the empty prefix. Its output wire is PrefL (pIn n L (Qps f points) [] L) (dec_val), which by
  dec_iff, cons_no and dec_yes (Pnp2783, Pnp2785) is the gap decision on the points ps ++ [fill] of Pnp2789.
    * rb_pInF0, ev_pInF0, decC, dec_val.
  CIC dependence: none.
-/
import found.Pnp2790
import found.Pnp2789
namespace Found.Pnp2791
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV evalC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB QF)
open Found.Pnp2700 (rbL)
open Found.Pnp2761 (PrefL pIn)
open Found.Pnp2764 (pInF)

theorem rb_pInF0 (K n L m : Nat) (EQ : List V) (hEQ : rbL K EQ) : rbL K (pInF n L EQ [] m) := by
  unfold pInF
  apply Found.Pnp2700.rb_encF _ _ _ (Found.Pnp2700.rb_trF K m)
  apply Found.Pnp2700.rb_encF
  · exact Found.Pnp2700.rb_encF _ _ _ (Found.Pnp2700.rb_trF K (n + 1)) (Found.Pnp2700.rb_encF _ _ _ (Found.Pnp2700.rb_trF K L) hEQ)
  · exact Found.Pnp2700.rb_encF _ _ _ (fun _ h => nomatch h) (fun _ h => nomatch h)

/-- The final query on top of C3. -/
def decC (n L : Nat) (C3 : Circ) (W : List (Prod (List Nat) Nat)) (Ch : Circ) : Circ :=
  Found.Pnp2697.qGad C3 (pInF n L (QF (W.map Found.Pnp2735.prV)) [] L) Ch

/-- **The final query wire is PrefL on the context of the records.** -/
theorem dec_val (x : Nat -> Bool) (n L : Nat) (f : List Bool -> Bool) (C3 : Circ) (W : List (Prod (List Nat) Nat))
    (hWK : forall p, List.Mem p W -> (forall w, List.Mem w p.1 -> w < C3.length) /\ p.2 < C3.length)
    (hv : forall p, List.Mem p W -> rdV x (evalC x C3) (.inr p.2) = f (Found.Pnp2712.readW x (evalC x C3) p.1))
    (Ch : Circ) (o : Nat)
    (hCh : forall y : List Bool, y.length = (pInF n L (QF (W.map Found.Pnp2735.prV)) [] L).length ->
      rdW (evalC (asg y) Ch) o = PrefL y) :
    rdW (evalC x (decC n L C3 W Ch)) (C3.length + ((pInF n L (QF (W.map Found.Pnp2735.prV)) [] L).length + 1) + o) =
      PrefL (pIn n L (Found.Pnp2762.Qps f (W.map (fun p => Found.Pnp2712.readW x (evalC x C3) p.1))) [] L) := by
  unfold decC
  rw [Found.Pnp2697.qGad_val PrefL Ch o x C3 _ hCh (rb_pInF0 C3.length n L L _ (Found.Pnp2735.rb_QV C3.length W hWK)),
    Found.Pnp2764.ev_pInF, Found.Pnp2779.ctx_val x f C3 W hv]
  rfl

end Found.Pnp2791

#print axioms Found.Pnp2791.rb_pInF0
#print axioms Found.Pnp2791.dec_val
