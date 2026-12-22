/-
  T330 piece 2407. found/Pnp2407 -- the universal verifier names only registers below 80 (cell 3, step (S0')).

  regs_app, regs_shift: regsLt R is kept by concatenation and by a shift of the jump targets. pow_regs: regsLt 80
  (powP k) by induction on k. u_regs: regsLt 80 (uP k) = true, so (Pnp2406) a run of uP k leaves every register
  from 80 on unchanged and depends only on the registers below 80.
    * regs_app, regs_shift, pow_regs, uB_regs, u_regs.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2406
import lib.Semi

namespace Found.Pnp2407

set_option autoImplicit false

open Found.Pnp20 (Ins)
open Found.Pnp21 (shift)
open Found.Pnp2406 (insOk regsLt)
open Found.Pnp2367 (and_l and_r)
open Found.Pnp2391 (powP)
open Found.Pnp2398 (frontP)
open Found.Pnp2400 (uB uP)

theorem regs_app (R : Nat) (B : List Ins) (hB : regsLt R B = true) :
    forall A : List Ins, regsLt R A = true -> regsLt R (A ++ B) = true
  | [], _ => hB
  | i :: A, h => by
    show (insOk R i && regsLt R (A ++ B)) = true
    rw [and_l _ _ h, regs_app R B hB A (and_r _ _ h)]
    rfl

theorem ins_shift (R s : Nat) : forall i : Ins, insOk R i = true -> insOk R (shift s i) = true
  | .push _ _, h => h
  | .pop _ _ _ _, h => h
  | .jmp _, _ => rfl

theorem regs_shift (R s : Nat) : forall P : List Ins, regsLt R P = true -> regsLt R (P.map (shift s)) = true
  | [], _ => rfl
  | i :: P, h => by
    show (insOk R (shift s i) && regsLt R (P.map (shift s))) = true
    rw [ins_shift R s i (and_l _ _ h), regs_shift R s P (and_r _ _ h)]
    rfl

theorem pow_regs : forall k : Nat, regsLt 80 (powP k) = true
  | 0 => rfl
  | k + 1 => by
    show regsLt 80 (Found.Pnp2391.powStep ++ ((powP k).map (shift 26) ++ [])) = true
    have h0 : regsLt 80 Found.Pnp2391.powStep = true := rfl
    exact regs_app _ _ (regs_app _ [] rfl _ (regs_shift 80 26 (powP k) (pow_regs k))) _ h0

set_option maxRecDepth 20000 in
theorem uB_regs : regsLt 80 uB = true := rfl

theorem u_regs (k : Nat) : regsLt 80 (uP k) = true := by
  have hA : regsLt 80 Found.Pnp2398.frontA = true := rfl
  have hFB : regsLt 80 (Found.Pnp2398.frontB 1129) = true := rfl
  have cP := regs_shift 80 23 (powP (k + 1)) (pow_regs (k + 1))
  have cB := regs_shift 80 (23 + 26 * (k + 1)) (Found.Pnp2398.frontB 1129) hFB
  have cU := regs_shift 80 (45 + 26 * (k + 1)) uB uB_regs
  have cF : regsLt 80 (frontP k 1129) = true :=
    regs_app _ _ (regs_app _ _ (regs_app _ [] rfl _ cB) _ cP) _ hA
  exact regs_app _ _ (regs_app _ [] rfl _ cU) _ cF

end Found.Pnp2407

#print axioms Found.Pnp2407.regs_app
#print axioms Found.Pnp2407.ins_shift
#print axioms Found.Pnp2407.regs_shift
#print axioms Found.Pnp2407.pow_regs
#print axioms Found.Pnp2407.uB_regs
#print axioms Found.Pnp2407.u_regs
