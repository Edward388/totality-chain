/-
  ym/LadderRef — T45, G78g route (B): one rung against a concrete next reference M′ = refL (K2 head, junction N,
  end ratio r, last index E = 4M + 4, the length of one MK step of a length-(M+2) list). The tail hypotheses of
  RungFull.rung_of_cert come from RefTail and RefB; the head hypothesis from the kernel check. Lean 4 core only,
  no axioms.
-/
import ym.RungFull
import ym.RefTail

namespace LadderRef

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- the head of the concrete reference is the natural-number list K2 -/
theorem ref_head (K2 : List Nat) (N : Nat) (r : R) (E : Nat) (hNE : N ≤ E) (n : Nat) (hn : n ≤ N) :
    co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K2 n)) N r E) n = K.mul K.one (cN K (HeatLadder.coN K2 n)) := by
  rw [RefB.co_refL K O F _ N r E n (Nat.le_trans hn hNE), RefB.valB_head K O F _ N r E n hn]
  lib_ring

/-- **one certified rung against a concrete route (B) reference** -/
theorem rung_ref (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X Mr : List R) (M : Nat)
    (hXg : L1Full.Good K O X) (hMg : L1Full.Good K O Mr) (haM : FlowStep.ANoninc K O Mr)
    (hX : X.length = M + 2) (hM : Mr.length = M + 2) (hb : FlowCmp.Below K O X Mr)
    (K2 : List Nat) (N T : Nat) (r : R) (hNT : 4 * M + 4 = N + T)
    (hM'g : L1Full.Good K O (RefB.refL K O F (fun n => cN K (HeatLadder.coN K2 n)) N r (4 * M + 4)))
    (hr : O.le K.zero r) (hrn : r ≠ K.zero)
    (hd : ∀ k, O.le K.zero (RefB.den K O F r k)) (hdn : ∀ k, RefB.den K O F r k ≠ K.zero)
    (Hlo Hup : List Nat) (M0 e : Nat)
    (hlo : Hlo.length = M0 + 2) (hupl : Hup.length = M0 + 2) (hN0 : M0 + 2 ≤ M + 2)
    (hHn : ∀ k, O.le K.zero (co K (Hlo.map (cN K)) k))
    (hle : ∀ k, O.le (co K (Hlo.map (cN K)) k) (co K (lmap (fun j => co K Mr j) 0 (M0 + 2)) k))
    (hge : ∀ k, O.le (co K (lmap (fun j => co K Mr j) 0 (M0 + 2)) k) (co K (Hup.map (cN K)) k))
    (hW : O.le (K.mul (K.mul (WMass.W K (HeatTrunc.tlL K Mr (M0 + 2) (M + 2)))
            (K.add (WMass.W K Mr) (WMass.W K (HeatTrunc.trL K Mr (M0 + 2) (M + 2)))))
          (K.add (K.mul (WMass.W K Mr) (WMass.W K Mr))
            (K.mul (WMass.W K (HeatTrunc.trL K Mr (M0 + 2) (M + 2))) (WMass.W K (HeatTrunc.trL K Mr (M0 + 2) (M + 2))))))
        (cN K e))
    (hc : RungCheck.rungsLU Hlo Hup K2 M0 M0 e N = true)
    (hJ : O.le (RatioSeq.yr K O F (FlowStep.mk K O F Mr M) N) (RefB.zB K O F r (4 * M + 4) N)) :
    FlowCmp.Below K O (FlowStep.mk K O F X M) (RefB.refL K O F (fun n => cN K (HeatLadder.coN K2 n)) N r (4 * M + 4)) := by
  have hNE : N ≤ 4 * M + 4 := by rw [hNT]; exact Nat.le_add_right N T
  have hlen : (RefB.refL K O F (fun n => cN K (HeatLadder.coN K2 n)) N r (4 * M + 4)).length = 4 * M + 5 :=
    RefB.refL_len K O F _ N r (4 * M + 4)
  have zp := RefTail.z_pos K O F h10 r hr hrn hd hdn (4 * M + 4)
  refine RungFull.rung_of_cert K O F h1 h10 X Mr _ M hXg hMg haM hX hM hb hM'g N T
    (by rw [show 4 * M + 5 = 4 * M + 4 + 1 from rfl, hNT]) hlen Hlo Hup K2 M0 e K.one h1 hlo hupl hN0 hHn hle hge hW
    (fun n hn => ref_head K O F K2 N r (4 * M + 4) hNE n hn) hc (RefB.zB K O F r (4 * M + 4))
    (fun n hn => RefTail.ref_ratio K O F _ N r (4 * M + 4) n hn) (fun k => (zp (N + k)).1)
    (fun k hk => (zp (N + k)).2 (by rw [hNT]; exact Nat.add_lt_add_left hk N))
    (fun k hk => RefTail.z_dec_le K O F h10 r hr hrn hd hdn (4 * M + 4) (N + k)
      (by rw [hNT, show N + k + 1 = N + (k + 1) by lib_nat]; exact Nat.add_le_add_left hk N))
    (fun k hk => by
      have v := RefB.zB_vv K O F r (4 * M + 4) (N + k) (by rw [hNT, show N + k + 2 = N + (k + 2) by lib_nat]; exact Nat.add_le_add_left hk N) hdn
      rw [show N + (k + 1) = N + k + 1 by lib_nat, show N + (k + 2) = N + k + 2 by lib_nat]
      exact v)
    (RefB.zB_ge K O F r (4 * M + 4) (N + T) (Nat.le_of_eq hNT)) hJ

end LadderRef

#print axioms LadderRef.ref_head
#print axioms LadderRef.rung_ref
