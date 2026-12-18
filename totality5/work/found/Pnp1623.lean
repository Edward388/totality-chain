/-
  T330 piece 1623. found/Pnp1623 -- the ready state moves along agreeing registers (route (a)-2,
  PNP_MAP note 91 progress 264): if y agrees with y1 on every register of a predicate P, and P holds
  on every register the ready state Rdy (Pnp1620) and the readout state OSt (Pnp1434) read (the window
  area R .. R + 91, M, the simulated registers and their counters, S, t, u, vr, K + 1 .. K + 11,
  L0 + 1 .. L0 + 10 and the pre-check block), then Rdy and OSt of y1 hold for y (rdy_keep, ost_keep).
  With P the outside of the cover area this moves the end facts of the value pass of check (C1)
  (c1_runR, Pnp1622) to the end of check (C1).

  rdy_keep, ost_keep.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1620

namespace Found.Pnp1623

open Found.Pnp779 (onesL)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1432 (WReady)
open Found.Pnp1434 (OSt)
open Found.Pnp1438 (ost_tr wr_tr)
open Found.Pnp1620 (Rdy)

theorem rdy_keep (R W s M m T S b t u vr K L0 B : Nat) (P : Nat -> Prop) (y1 y : Nat -> List Bool)
    (hk : forall z, P z -> y z = y1 z)
    (pR : forall c, c < 92 -> P (R + c)) (pM : P M) (pE : forall i, i < T -> P i /\ P (Ab T i) /\ P (Be T i))
    (pT : P T) (pS : P S) (pt : P t) (pu : P u) (pv : P vr) (pK : forall c, 1 <= c -> c <= 11 -> P (K + c))
    (pL : forall c, 1 <= c -> c <= 10 -> P (L0 + c)) (pB : forall i, B <= i -> i < B + 26 -> P i)
    (r : Rdy R W s M m T S b t u vr K L0 B y1) : Rdy R W s M m T S b t u vr K L0 B y := by
  obtain ⟨⟨jv, wr⟩, rM, rE, rT, rS, rt, ru, rv, rK, rL, rB⟩ := r
  exact ⟨⟨jv, wr_tr R W s jv y1 y (fun c hc => hk _ (pR c hc)) wr⟩, (hk M pM).trans rM,
    fun i hi => ⟨(hk i (pE i hi).1).trans (rE i hi).1, (hk _ (pE i hi).2.1).trans (rE i hi).2.1,
      (hk _ (pE i hi).2.2).trans (rE i hi).2.2⟩,
    (hk T pT).trans rT, (hk S pS).trans rS, (hk t pt).trans rt, (hk u pu).trans ru, (hk vr pv).trans rv,
    fun c a c' => (hk _ (pK c a c')).trans (rK c a c'), fun c a c' => (hk _ (pL c a c')).trans (rL c a c'),
    fun i a c' => (hk i (pB i a c')).trans (rB i a c')⟩

theorem ost_keep (R W Q : Nat) (P : Nat -> Prop) (y1 y : Nat -> List Bool)
    (hk : forall z, P z -> y z = y1 z) (pR : forall c, c < 92 -> P (R + c)) (o : OSt R W y1 Q) : OSt R W y Q :=
  ost_tr R W Q y1 y (fun c hc => hk _ (pR c hc)) o

end Found.Pnp1623

#print axioms Found.Pnp1623.rdy_keep
#print axioms Found.Pnp1623.ost_keep
