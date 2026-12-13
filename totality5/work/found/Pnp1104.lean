/-
  T330 piece 1104. found/Pnp1104 -- the read check over three strings (route (a)-2, route R1: the
  replayed read of a simulated rdx kf compares the recorded output with the bit of the string that
  the universal machine keeps for kf; the string-number field kf (unary, register kr) is dispatched
  by Pnp1103 to one of four read checks of Pnp897, for kf = 0, 1, 2 and for every larger kf, each
  with its own string number; the result is the check against string dsel ku0 ku1 ku2 kuN kf).

  RdChk3At: the dispatch and the four checks. pick: the check at the dispatched exit.
  rdchk3_run: the run.
    * RdChk3At; pick, rdchk3_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1103
import found.Pnp897

namespace Found.Pnp1104

open Found.Pnp774 (IIns binV strAt)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp864 (encOut)
open Found.Pnp897 (RdChkAt chkV rdchk_run)
open Found.Pnp1103 (Disp3At dsel disp_run)

structure RdChk3At (q : List IIns) (o kr S O ku0 ku1 ku2 kuN c0 c1 c2 cN : Nat)
    (eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad : Nat) : Prop where
  ds : Disp3At q o kr c0 c1 c2 cN
  r0 : RdChkAt q c0 ku0 S O eE0 e00 e10 ok bad
  r1 : RdChkAt q c1 ku1 S O eE1 e01 e11 ok bad
  r2 : RdChkAt q c2 ku2 S O eE2 e02 e12 ok bad
  rN : RdChkAt q cN kuN S O eEN e0N e1N ok bad

section
variable (q : List IIns) (o kr S O ku0 ku1 ku2 kuN c0 c1 c2 cN : Nat)
  (eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad : Nat)
  (h : RdChk3At q o kr S O ku0 ku1 ku2 kuN c0 c1 c2 cN eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad)

include h in
theorem pick : forall kf : Nat, RdChkAt q (dsel c0 c1 c2 cN kf) (dsel ku0 ku1 ku2 kuN kf) S O (dsel eE0 eE1 eE2 eEN kf)
    (dsel e00 e01 e02 e0N kf) (dsel e10 e11 e12 e1N kf) ok bad
  | 0 => h.r0
  | n + 1 => by
    cases n with
    | zero => exact h.r1
    | succ m => cases m with
      | zero => exact h.r2
      | succ _ => exact h.rN

include h in
theorem rdchk3_run (xs : List (List Bool)) (hkS : Nat.beq kr S = false) (hkO : Nat.beq kr O = false)
    (hSO : Nat.beq S O = false) (kf : Nat) (ov : Option Bool) (x : Nat -> List Bool) (hx : x kr = trs kf)
    (hO : x O = encOut ov) :
    Exists fun N => Exists fun y => N <= 5 /\
      IRuns xs q N o x (chkV ok bad ov (strAt xs (dsel ku0 ku1 ku2 kuN kf) (binV (x S)))) y /\ y S = x S /\
      y O = [] /\ forall r, Nat.beq r O = false -> Nat.beq r kr = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, _, k1⟩ := disp_run xs q o kr c0 c1 c2 cN h.ds kf x hx
  have y1S : y1 S = x S := k1 S (Found.Pnp831.beq_symm kr S hkS)
  have y1O : y1 O = encOut ov := (k1 O (Found.Pnp831.beq_symm kr O hkO)).trans hO
  obtain ⟨y, R2, a2, b2, k2⟩ := rdchk_run xs q _ _ S O _ _ _ ok bad
    (pick q o kr S O ku0 ku1 ku2 kuN c0 c1 c2 cN eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad h kf)
    hSO ov y1 y1O
  rw [y1S] at R2 a2
  exact ⟨N1 + 2, y, Nat.add_le_add_right b1 2, iruns_seq xs q N1 2 o _ _ x y1 y R1 R2, a2, b2,
    fun r rO rk => (k2 r rO).trans (k1 r rk)⟩

end

end Found.Pnp1104

#print axioms Found.Pnp1104.pick
#print axioms Found.Pnp1104.rdchk3_run
