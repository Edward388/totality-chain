/-
  T330 piece 2421. found/Pnp2421 -- the layout of the diagonal decider (cell 3, step (S0')).

  e_regs: the end test eP k (Pnp2409) names only registers below 100, so relocated at 200 it touches only 200-299.
  e_closed: every jump of eP k lands inside it (take_cl for the header reader). gP k is the diagonal decider:
  gH k (95 instructions: the prologue gpre of Pnp2420, the branch on the end bit 216, the copy 193 -> 313 and the
  negated answer of the scan) followed by the end test relocated to 200 (at 95), a jump back to 70, the scan
  relocated to 300 (at S0 k), a jump back to 90, and the universal verifier uP k itself (at U0 k, registers below
  80) which ends at the end ENDG k of gP k. g_len, f_E, f_S, f_U, at_E, at_S and the lookups at 69-94 locate the
  parts.
    * regs_mono, e_regs, take_cl, e_closed, S0, U0, ENDG, gH, gP, gH_len, g_len, f_pre, f_dup, f_E, f_S, f_U, at_E,
      at_S, g69, g70, g71, g89, g90, g91, g92, g93, g94.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2420
import lib.Semi

namespace Found.Pnp2421

set_option autoImplicit false

open Found.Pnp20 (Ins nthI)
open Found.Pnp21 (shift Frag)
open Found.Pnp67 (relocP)
open Found.Pnp2343 (mvallP)
open Found.Pnp2360 (dupP)
open Found.Pnp2367 (closedB insB)
open Found.Pnp2391 (powP)
open Found.Pnp2393 (preP)
open Found.Pnp2394 (takeP)
open Found.Pnp2398 (len_appG len_mapG pow_len frag_mid2)
open Found.Pnp2400 (uP)
open Found.Pnp2404 (le_ble closed_app closed_mono closed_shift pow_closed)
open Found.Pnp2406 (regsLt insOk)
open Found.Pnp2407 (regs_app regs_shift pow_regs)
open Found.Pnp2408 (dcP)
open Found.Pnp2409 (xE headE eFront tailE eT eP eP_len)
open Found.Pnp2414 (scP app_assocI)
open Found.Pnp2418 (cl_jmp)
open Found.Pnp2420 (gpre)

theorem regs_mono (R R' : Nat) (h : R <= R') : forall P : List Ins, regsLt R P = true -> regsLt R' P = true
  | [], _ => rfl
  | i :: P, hP => by
    show (insOk R' i && regsLt R' P) = true
    have hi : insOk R' i = true := by
      have a := Found.Pnp2367.and_l _ _ hP
      cases i with
      | push r _ => exact le_ble _ _ (Nat.le_trans (Found.Pnp2367.ble_le _ _ a) h)
      | pop r _ _ _ => exact le_ble _ _ (Nat.le_trans (Found.Pnp2367.ble_le _ _ a) h)
      | jmp _ => rfl
    rw [hi, regs_mono R R' h P (Found.Pnp2367.and_r _ _ hP)]
    rfl

theorem e_regs (k : Nat) : regsLt 100 (eP k) = true := by
  have hH : regsLt 100 (headE k) = true := rfl
  have hT : regsLt 100 (tailE.map (shift (eT k)) ++ []) = true :=
    regs_app 100 [] rfl _ (regs_shift 100 (eT k) tailE rfl)
  have hP : regsLt 100 ((powP (k + 1)).map (shift 71) ++ []) = true :=
    regs_app 100 [] rfl _ (regs_shift 100 71 _ (regs_mono 80 100 (Found.Pnp2367.ble_le 80 100 rfl) _ (pow_regs (k + 1))))
  exact regs_app 100 _ hT (eFront k) (regs_app 100 _ hP (headE k) hH)

theorem take_cl (n x : Nat) (h16 : 16 <= n) (hx : x <= n) : closedB n (takeP x) = true := by
  have a : closedB n [Ins.jmp 16, Ins.jmp x] = true := cl_jmp n 16 h16 _ (cl_jmp n x hx [] rfl)
  have b := closed_app n _ a ((mvallP 78 46).map (shift 9)) (closed_mono 16 n h16 _ rfl)
  exact closed_app n _ b [Ins.pop 73 15 3 1, Ins.push 77 true, Ins.jmp 0, Ins.pop 77 9 4 4, Ins.pop 73 15 5 7,
    Ins.push 78 false, Ins.jmp 3, Ins.push 78 true, Ins.jmp 3] (closed_mono 16 n h16 _ rfl)

theorem e_closed (k : Nat) : closedB (eP k).length (eP k) = true := by
  rw [eP_len]
  have hn : eT k + 29 = 100 + 26 * (k + 1) := by
    show 71 + 26 * (k + 1) + 29 = 100 + 26 * (k + 1)
    lib_nat
  rw [hn]
  have h71 : 71 <= 100 + 26 * (k + 1) := Nat.le_trans (Found.Pnp2367.ble_le 71 100 rfl) (Nat.le_add_right _ _)
  have hx : 50 + xE k <= 100 + 26 * (k + 1) := by
    show 50 + (49 + 26 * (k + 1)) <= 100 + 26 * (k + 1)
    have e : 100 + 26 * (k + 1) = 50 + (49 + 26 * (k + 1)) + 1 := by lib_nat
    rw [e]
    exact Nat.le_succ _
  have h16 : 16 <= xE k := Nat.le_trans (Found.Pnp2367.ble_le 16 49 rfl) (Nat.le_add_right _ _)
  have c4 : closedB (100 + 26 * (k + 1)) (dcP.map (shift 66) ++ []) = true :=
    closed_app _ [] rfl _ (closed_mono 71 _ h71 _ rfl)
  have c3 := closed_app _ _ c4 ((takeP (xE k)).map (shift 50))
    (closed_mono _ _ hx _ (closed_shift (xE k) 50 _ (take_cl (xE k) (xE k) h16 (Nat.le_refl _))))
  have c2 := closed_app _ _ c3 ((mvallP 61 81).map (shift 45)) (closed_mono 71 _ h71 _ rfl)
  have c1 := closed_app _ _ c2 preP (closed_mono 71 _ h71 _ rfl)
  have p1 : closedB (100 + 26 * (k + 1)) ((powP (k + 1)).map (shift 71) ++ []) = true :=
    closed_app _ [] rfl _ (closed_mono _ _ (Nat.add_le_add_right (Found.Pnp2367.ble_le 71 100 rfl) _) _
      (closed_shift _ 71 _ (pow_closed (k + 1))))
  have fr := closed_app _ _ p1 (headE k) c1
  have t1 : closedB (100 + 26 * (k + 1)) (tailE.map (shift (eT k)) ++ []) = true := by
    have a := closed_shift 29 (eT k) tailE rfl
    rw [hn] at a
    exact closed_app _ [] rfl _ a
  exact closed_app _ _ t1 (eFront k) fr

def S0 (k : Nat) : Nat := 96 + (eP k).length

def U0 (k : Nat) : Nat := S0 k + (scP k).length + 1

def ENDG (k : Nat) : Nat := U0 k + (uP k).length

def gH (k : Nat) : List Ins :=
  gpre ++ ([Ins.jmp 95, Ins.pop 216 71 71 72, Ins.jmp (U0 k)] ++ ((dupP 193 313 94 95).map (shift 72) ++
    [Ins.jmp (S0 k), Ins.pop 316 93 93 91, Ins.push 16 false, Ins.jmp (ENDG k), Ins.push 16 true, Ins.jmp (ENDG k)]))

def gP (k : Nat) : List Ins :=
  gH k ++ ((relocP 200 (eP k)).map (shift 95) ++ ([Ins.jmp 70] ++ ((relocP 300 (scP k)).map (shift (S0 k)) ++
    ([Ins.jmp 90] ++ ((uP k).map (shift (U0 k)) ++ [])))))

set_option maxRecDepth 20000 in
theorem gH_len (k : Nat) : (gH k).length = 95 := rfl

theorem g_len (k : Nat) : (gP k).length = ENDG k := by
  show (gH k ++ ((relocP 200 (eP k)).map (shift 95) ++ ([Ins.jmp 70] ++ ((relocP 300 (scP k)).map (shift (S0 k)) ++
    ([Ins.jmp 90] ++ ((uP k).map (shift (U0 k)) ++ [])))))).length = S0 k + (scP k).length + 1 + (uP k).length
  rw [len_appG, len_appG, len_appG, len_appG, len_appG, len_appG, len_mapG, len_mapG, len_mapG, Found.Pnp69.relocP_len,
    Found.Pnp69.relocP_len, gH_len]
  show 95 + ((eP k).length + (1 + ((scP k).length + (1 + ((uP k).length + 0))))) =
    96 + (eP k).length + (scP k).length + 1 + (uP k).length
  lib_nat

set_option maxRecDepth 20000 in
theorem f_pre (k : Nat) : Frag (gP k) 0 gpre := by
  have h : Frag (gP k) 0 (gH k) := Found.Pnp2347.frag_pre (gP k) 0 (gH k) _ (Found.Pnp59.frag_self (gP k))
  exact Found.Pnp2347.frag_pre (gP k) 0 gpre _ h

set_option maxRecDepth 20000 in
theorem f_dup (k : Nat) : Frag (gP k) 72 (dupP 193 313 94 95) := by
  have h : Frag (gP k) 0 (gH k) := Found.Pnp2347.frag_pre (gP k) 0 (gH k) _ (Found.Pnp59.frag_self (gP k))
  exact Found.Pnp2342.frag_mid (gP k) 0 (gpre ++ [Ins.jmp 95, Ins.pop 216 71 71 72, Ins.jmp (U0 k)])
    (dupP 193 313 94 95) _ h

theorem f_E (k : Nat) : Frag (gP k) 95 (relocP 200 (eP k)) := by
  have h := frag_mid2 (gP k) 0 95 (gH k) (relocP 200 (eP k)) _ (Found.Pnp59.frag_self (gP k)) (gH_len k)
  rw [Nat.zero_add] at h
  exact h

theorem f_S (k : Nat) : Frag (gP k) (S0 k) (relocP 300 (scP k)) := by
  have e : gP k = (gH k ++ ((relocP 200 (eP k)).map (shift 95) ++ [Ins.jmp 70])) ++
      ((relocP 300 (scP k)).map (shift (S0 k)) ++ ([Ins.jmp 90] ++ ((uP k).map (shift (U0 k)) ++ []))) := by
    rw [app_assocI, app_assocI]
    rfl
  have hl : (gH k ++ ((relocP 200 (eP k)).map (shift 95) ++ [Ins.jmp 70])).length = S0 k := by
    rw [len_appG, len_appG, len_mapG, Found.Pnp69.relocP_len, gH_len]
    show 95 + ((eP k).length + 1) = 96 + (eP k).length
    lib_nat
  have hf : Frag (gP k) 0 ((gH k ++ ((relocP 200 (eP k)).map (shift 95) ++ [Ins.jmp 70])) ++
      ((relocP 300 (scP k)).map (shift (S0 k)) ++ ([Ins.jmp 90] ++ ((uP k).map (shift (U0 k)) ++ [])))) := by
    rw [← e]
    exact Found.Pnp59.frag_self (gP k)
  have h := frag_mid2 (gP k) 0 (S0 k) _ (relocP 300 (scP k)) _ hf hl
  rw [Nat.zero_add] at h
  exact h

theorem f_U (k : Nat) : Frag (gP k) (U0 k) (uP k) := by
  have e : gP k = (gH k ++ ((relocP 200 (eP k)).map (shift 95) ++ ([Ins.jmp 70] ++
      ((relocP 300 (scP k)).map (shift (S0 k)) ++ [Ins.jmp 90])))) ++ ((uP k).map (shift (U0 k)) ++ []) := by
    rw [app_assocI, app_assocI, app_assocI, app_assocI]
    rfl
  have hl : (gH k ++ ((relocP 200 (eP k)).map (shift 95) ++ ([Ins.jmp 70] ++
      ((relocP 300 (scP k)).map (shift (S0 k)) ++ [Ins.jmp 90])))).length = U0 k := by
    rw [len_appG, len_appG, len_appG, len_appG, len_mapG, len_mapG, Found.Pnp69.relocP_len, Found.Pnp69.relocP_len, gH_len]
    show 95 + ((eP k).length + (1 + ((scP k).length + 1))) = 96 + (eP k).length + (scP k).length + 1
    lib_nat
  have hf : Frag (gP k) 0 ((gH k ++ ((relocP 200 (eP k)).map (shift 95) ++ ([Ins.jmp 70] ++
      ((relocP 300 (scP k)).map (shift (S0 k)) ++ [Ins.jmp 90])))) ++ ((uP k).map (shift (U0 k)) ++ [])) := by
    rw [← e]
    exact Found.Pnp59.frag_self (gP k)
  have h := frag_mid2 (gP k) 0 (U0 k) _ (uP k) _ hf hl
  rw [Nat.zero_add] at h
  exact h

theorem at_E (k : Nat) : nthI (gP k) (95 + (eP k).length) = some (Ins.jmp 70) := by
  have e : 95 + (eP k).length = (gH k).length + (((relocP 200 (eP k)).map (shift 95)).length + 0) := by
    rw [len_mapG, Found.Pnp69.relocP_len, gH_len]
    rfl
  rw [e]
  show nthI (gH k ++ ((relocP 200 (eP k)).map (shift 95) ++ ([Ins.jmp 70] ++ ((relocP 300 (scP k)).map (shift (S0 k)) ++
    ([Ins.jmp 90] ++ ((uP k).map (shift (U0 k)) ++ [])))))) _ = _
  rw [Found.Pnp2342.nthI_app_right, Found.Pnp2342.nthI_app_right]
  rfl

theorem at_S (k : Nat) : nthI (gP k) (S0 k + (scP k).length) = some (Ins.jmp 90) := by
  have e : S0 k + (scP k).length = (gH k).length + (((relocP 200 (eP k)).map (shift 95)).length +
      ([Ins.jmp 70].length + (((relocP 300 (scP k)).map (shift (S0 k))).length + 0))) := by
    rw [len_mapG, len_mapG, Found.Pnp69.relocP_len, Found.Pnp69.relocP_len, gH_len]
    show 96 + (eP k).length + (scP k).length = 95 + ((eP k).length + (1 + ((scP k).length + 0)))
    lib_nat
  rw [e]
  show nthI (gH k ++ ((relocP 200 (eP k)).map (shift 95) ++ ([Ins.jmp 70] ++ ((relocP 300 (scP k)).map (shift (S0 k)) ++
    ([Ins.jmp 90] ++ ((uP k).map (shift (U0 k)) ++ [])))))) _ = _
  rw [Found.Pnp2342.nthI_app_right, Found.Pnp2342.nthI_app_right, Found.Pnp2342.nthI_app_right,
    Found.Pnp2342.nthI_app_right]
  rfl

set_option maxRecDepth 20000 in
theorem g69 (k : Nat) : nthI (gP k) 69 = some (Ins.jmp 95) := rfl
set_option maxRecDepth 20000 in
theorem g70 (k : Nat) : nthI (gP k) 70 = some (Ins.pop 216 71 71 72) := rfl
set_option maxRecDepth 20000 in
theorem g71 (k : Nat) : nthI (gP k) 71 = some (Ins.jmp (U0 k)) := rfl
set_option maxRecDepth 20000 in
theorem g89 (k : Nat) : nthI (gP k) 89 = some (Ins.jmp (S0 k)) := rfl
set_option maxRecDepth 20000 in
theorem g90 (k : Nat) : nthI (gP k) 90 = some (Ins.pop 316 93 93 91) := rfl
set_option maxRecDepth 20000 in
theorem g91 (k : Nat) : nthI (gP k) 91 = some (Ins.push 16 false) := rfl
set_option maxRecDepth 20000 in
theorem g92 (k : Nat) : nthI (gP k) 92 = some (Ins.jmp (ENDG k)) := rfl
set_option maxRecDepth 20000 in
theorem g93 (k : Nat) : nthI (gP k) 93 = some (Ins.push 16 true) := rfl
set_option maxRecDepth 20000 in
theorem g94 (k : Nat) : nthI (gP k) 94 = some (Ins.jmp (ENDG k)) := rfl

end Found.Pnp2421

#print axioms Found.Pnp2421.regs_mono
#print axioms Found.Pnp2421.e_regs
#print axioms Found.Pnp2421.take_cl
#print axioms Found.Pnp2421.e_closed
#print axioms Found.Pnp2421.gH_len
#print axioms Found.Pnp2421.g_len
#print axioms Found.Pnp2421.f_pre
#print axioms Found.Pnp2421.f_dup
#print axioms Found.Pnp2421.f_E
#print axioms Found.Pnp2421.f_S
#print axioms Found.Pnp2421.f_U
#print axioms Found.Pnp2421.at_E
#print axioms Found.Pnp2421.at_S
#print axioms Found.Pnp2421.g69
#print axioms Found.Pnp2421.g70
#print axioms Found.Pnp2421.g71
#print axioms Found.Pnp2421.g89
#print axioms Found.Pnp2421.g90
#print axioms Found.Pnp2421.g91
#print axioms Found.Pnp2421.g92
#print axioms Found.Pnp2421.g93
#print axioms Found.Pnp2421.g94
