/-
  T330 piece 1580. found/Pnp1580 -- the count compare on the tape (route (a)-2, PNP_MAP note 91 progress
  216, step (c3), the count side of the pre-check CoAt): CntChkAt is OwnAt (Pnp1418: the low, high and
  length chunks of the skeleton cell of the node in R + 6 through the slot bits ps0, ps1, ps2 onto
  R + 13 .. R + 15) followed by the value compare EqVAt (Pnp1535) of a register A (holding the count
  field of the readout) with R + 13. cntchk_run: from the node bits p in R + 6 and f in A (A below R or
  from R + 16 on) the run ends at bsel (eqV f (rdL (rA ps0 p) s)) Y Nn. cnt_hcnt: with ps0 = psK r and
  binV p = j + 1 the passed compare is the count hypothesis hcnt of item_hsrc (Pnp1573), since
  binV (rA (psK r) p) = cPos psK (j + 1) r (cPos_rA, Pnp1415).

  CntChkAt; cntchk_run, cnt_hcnt.
    * CntChkAt; cntchk_run, cnt_hcnt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1418
import found.Pnp1535
import found.Pnp1404
import found.Pnp404

namespace Found.Pnp1580

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1418 (OwnAt)
open Found.Pnp1415 (cPos)
open Found.Pnp1535 (eqV EqVAt)

structure CntChkAt (q : List IIns) (o k R a1 e1 a2 e2 a3 e A Y Nn : Nat) (ps0 ps1 ps2 : List Bool) : Prop where
  ow : OwnAt q o k R a1 e1 a2 e2 a3 e ps0 ps1 ps2
  eq : EqVAt q e A (R + 13) Y Nn

theorem cntchk_run (xs : List (List Bool)) (q : List IIns) (o k R a1 e1 a2 e2 a3 e A Y Nn : Nat)
    (ps0 ps1 ps2 : List Bool) (he : CntChkAt q o k R a1 e1 a2 e2 a3 e A Y Nn ps0 ps1 ps2)
    (hA : A < R \/ R + 16 <= A) (s W : Nat) (p f : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h12 : x (R + 12) = onesL s) (h6 : x (R + 6) = p) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = [])
    (hf : x A = f) :
    Exists fun N => Exists fun y => IRuns xs q N o x (bsel (eqV f (rdL xs k (binV (rA ps0 p)) s [])) Y Nn) y := by
  obtain ⟨N1, y1, _, R1, l1, _, _, _, _, _, _, _, _, _, _, _, _, k1⟩ :=
    Found.Pnp1418.own_run xs q o k R a1 e1 a2 e2 a3 e ps0 ps1 ps2 he.ow s W p x g1 g2 g3 g4 h5 h12 h6 h7 h8 h13 h14 h15
  have a1' : y1 A = f := by rw [k1 A hA]; exact hf
  have d1 : Nat.beq A (R + 13) = false := Found.Pnp1418.fr16 R A 13 rfl hA
  obtain ⟨N2, y2, R2, _, _⟩ := Found.Pnp1535.eqv_run xs q e A (R + 13) Y Nn he.eq d1
    (Found.Pnp404.beq_symm A (R + 13) d1) f _ y1 a1' l1
  exact ⟨N1 + N2, y2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2⟩

/-- A passed count compare is the count hypothesis of item_hsrc. -/
theorem cnt_hcnt (xs : List (List Bool)) (k s : Nat) (psK : Nat -> List Bool) (r j : Nat) (p f : List Bool)
    (hp : binV p = j + 1) (h : eqV f (rdL xs k (binV (rA (psK r) p)) s []) = true) :
    eqV f (rdL xs k (cPos psK (j + 1) r) s []) = true := by
  rw [Found.Pnp1415.cPos_rA, hp] at h
  exact h

end Found.Pnp1580

#print axioms Found.Pnp1580.cntchk_run
#print axioms Found.Pnp1580.cnt_hcnt
