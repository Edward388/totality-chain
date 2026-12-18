/-
  T330 piece 1634. found/Pnp1634 -- the simulation pass as a decision (route (a)-2, PNP_MAP note 91
  progress 276, completeness step D3a): simP_runD is simP_run (Pnp1508) whose reject branch also says
  why: the end pc compare eqB of the table pc against the simulated end pc is false.

  simP_runD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1508
import found.Pnp1507
import found.Pnp1506

namespace Found.Pnp1634

open Found.Pnp1508 (SimPAt)

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA)
open Found.Pnp1304 (Ab Be mnL)
open Found.Pnp1305 (Cnt SOk hiR hiT hiA hiB)
open Found.Pnp1353 (eqB eqB_sound)
open Found.Pnp1502 (onesL_inj)
open Found.Pnp1506 (SimEAt simE_run)
open Found.Pnp1507 (PcChkAt pcchk_run ln')


/-- The run of a block simulation with the end pc checked. -/
theorem simP_runD (xs : List (List Bool)) (q : List IIns) (o S t u v T w Z E e k K A B a1 a2 Y1 Y Nn : Nat)
    (P : List IIns) (ps : List Bool)
    (he : SimPAt q o S t u v T w Z E e k K A B a1 a2 Y1 Y Nn P ps)
    (hok : forall n ins, inthI P n = some ins -> SOk T ins)
    (hS : 3 * T + 1 <= S) (ht : 3 * T + 1 <= t) (hu : 3 * T + 1 <= u)
    (hSt : Nat.beq S t = false) (hSu : Nat.beq S u = false) (htu : Nat.beq t u = false)
    (hv : 3 * T + 1 <= v) (hSv : Nat.beq S v = false) (htv : Nat.beq t v = false) (huv : Nat.beq u v = false)
    (hK : 3 * T + 1 <= K) (huK : u < K) (hvK : v < K) (hA : A < K) (hB : B < K)
    (hA3 : 3 * T + 1 <= A) (hB3 : 3 * T + 1 <= B) (hAu : Nat.beq A u = false) (hBu : Nat.beq B u = false)
    (hAB : Nat.beq A B = false) (hAv : Nat.beq A v = false) (hBv : Nat.beq B v = false)
    (m b W : Nat) (jv : List Bool) (c : Cfg) (x : Nat -> List Bool)
    (hlo : forall r, r < T -> x r = c.regs r)
    (hcnt : forall r, r < T -> Cnt m (c.regs r) (x (Ab T r)) (x (Be T r)))
    (hT : x T = []) (hxS : x S = onesL b) (hxt : x t = []) (hxu : x u = onesL c.pc) (hxv : x v = [])
    (xA : x A = onesL W) (xB : x B = jv) (x0 : forall c, 1 <= c -> c <= 11 -> x (K + c) = []) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x Y y /\
        (forall r, r < T -> y r = (irunW m xs P b c).regs r) /\
        (forall r, r < T -> Cnt m ((irunW m xs P b c).regs r) (y (Ab T r)) (y (Be T r))) /\
        y T = [] /\ y u = [] /\
        (forall i, 3 * T + 1 <= i -> Nat.beq i u = false -> y i = x i) /\
        mnL (irunW m xs P b c).pc P.length = binV (rdL xs k (binV (rA ps jv)) W [])) \/
      (IRuns xs q N o x Nn y /\ eqB (onesL (binV (rdL xs k (binV (rA ps jv)) W []))) (onesL (mnL (irunW m xs P b c).pc P.length)) = false) := by
  obtain ⟨N1, y1, _, R1, lo1, cn1, yT1, yu1, yv1, f1⟩ := simE_run xs q o S t u v T w Z E e P he.sm hok hS ht hu
    hSt hSu htu hv hSv htv huv m b c x hlo hcnt hT hxS hxt hxu hxv
  have y1A : y1 A = onesL W := (f1 A hA3 hAu hAv).trans xA
  have y1B : y1 B = jv := (f1 B hB3 hBu hBv).trans xB
  have y10 : forall c, 1 <= c -> c <= 11 -> y1 (K + c) = [] := fun c a b =>
    (f1 (K + c) (Nat.le_trans hK (Nat.le_add_right K c)) (ln' u K c huK) (ln' v K c hvK)).trans (x0 c a b)
  obtain ⟨N2, y2, R2, acc⟩ := pcchk_run xs q e k K A B v a1 a2 Y1 Y Nn ps he.pc hA hB hvK hAB hAv hBv W jv
    (onesL (mnL (irunW m xs P b c).pc P.length)) y1 y1A y1B yv1 y10
  cases h : eqB (onesL (binV (rdL xs k (binV (rA ps jv)) W []))) (onesL (mnL (irunW m xs P b c).pc P.length)) with
  | false =>
    rw [h] at R2
    exact ⟨N1 + N2, y2, Or.inr ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, rfl⟩⟩
  | true =>
    rw [h] at R2
    obtain ⟨v2, f2⟩ := acc h
    refine ⟨N1 + N2, y2, Or.inl ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro r hr; rw [f2 r (hcd' _ _ (hiR T r v hr hv))]; exact lo1 r hr
    · intro r hr
      rw [f2 _ (hcd' _ _ (hiA T r v hr hv)), f2 _ (hcd' _ _ (hiB T r v hr hv))]; exact cn1 r hr
    · rw [f2 T (hcd' _ _ (hiT T v hv))]; exact yT1
    · rw [f2 u huv]; exact yu1
    · intro i hi hiu
      cases e : Nat.beq i v with
      | true => rw [Found.Pnp1279.eq_of_beq i v e, v2]; exact hxv.symm
      | false => rw [f2 i e]; exact f1 i hi hiu e
    · exact (onesL_inj _ _ (eqB_sound _ _ h)).symm

end Found.Pnp1634

#print axioms Found.Pnp1634.simP_runD
