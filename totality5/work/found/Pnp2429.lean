/-
  T330 piece 2429. found/Pnp2429 -- the bounded-witness verifier, layout (cell 3, step (S0')).

  hP a j c D wraps a verifier program D: it copies the input 13 to SD D + 13 (SD D = regB D + 100 lies above every
  register of D, regs_regB), runs the witness length check wq a j c (Pnp2427) relocated to SD D, branches on the
  flag SD D + 90, writes 0 to 16 on a too long witness, and otherwise runs D with its jump targets clamped
  (Pnp289.clampP) so that hP is closed (h_closed) and well formed (h_wf, from closed_wf).
    * regs_regB, regs_clamp, clamp_closed, closed_wf, SD, hq, hs, hE, hP, h_len, hf_dup, hf_wq, hf_D, at_h0, at_h1,
      at_h2, h_closed, h_wf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2428
import lib.Semi

namespace Found.Pnp2429

set_option autoImplicit false

open Found.Pnp20 (Ins nthI)
open Found.Pnp21 (shift Frag)
open Found.Pnp67 (relocP)
open Found.Pnp289 (clampP clampI clampN clampN_le)
open Found.Pnp2302 (regB insR)
open Found.Pnp2352 (WF tgt)
open Found.Pnp2360 (dupP)
open Found.Pnp2367 (closedB insB ble_le)
open Found.Pnp2398 (len_appG len_mapG frag_mid2)
open Found.Pnp2404 (le_ble closed_app closed_mono closed_shift)
open Found.Pnp2406 (regsLt insOk)
open Found.Pnp2418 (reloc_closed)
open Found.Pnp2427 (wq Lq wq_len wq_closed frag_last ins_nil)

theorem regs_regB : forall p : List Ins, regsLt (regB p) p = true
  | [] => rfl
  | i :: p => by
    show (insOk (insR i + regB p) i && regsLt (insR i + regB p) p) = true
    have h1 : insOk (insR i + regB p) i = true := by
      cases i with
      | push r _ => exact le_ble _ _ (Nat.le_add_right _ _)
      | pop r _ _ _ => exact le_ble _ _ (Nat.le_add_right _ _)
      | jmp _ => rfl
    rw [h1, Found.Pnp2421.regs_mono _ _ (Nat.le_add_left _ _) p (regs_regB p)]
    rfl

theorem regs_clamp (R n : Nat) : forall P : List Ins, regsLt R (clampP n P) = regsLt R P
  | [] => rfl
  | i :: P => by
    show (insOk R (clampI n i) && regsLt R (clampP n P)) = (insOk R i && regsLt R P)
    rw [regs_clamp R n P]
    cases i <;> rfl

theorem clamp_closed (n : Nat) : forall P : List Ins, closedB n (clampP n P) = true
  | [] => rfl
  | i :: P => by
    show (insB n (clampI n i) && closedB n (clampP n P)) = true
    rw [clamp_closed n P]
    cases i with
    | push _ _ => rfl
    | pop _ e z o =>
      show (Nat.ble (clampN n e) n && (Nat.ble (clampN n z) n && Nat.ble (clampN n o) n) && true) = true
      rw [le_ble _ _ (clampN_le n e), le_ble _ _ (clampN_le n z), le_ble _ _ (clampN_le n o)]
      rfl
    | jmp l =>
      show (Nat.ble (clampN n l) n && true) = true
      rw [le_ble _ _ (clampN_le n l)]
      rfl

theorem ins_tgt (n : Nat) (i : Ins) (h : insB n i = true) : tgt i n := by
  cases i with
  | push _ _ => exact True.intro
  | pop _ e z o =>
    have h' : (Nat.ble e n && (Nat.ble z n && Nat.ble o n)) = true := h
    exact ⟨ble_le _ _ (Found.Pnp2367.and_l _ _ h'), ble_le _ _ (Found.Pnp2367.and_l _ _ (Found.Pnp2367.and_r _ _ h')),
      ble_le _ _ (Found.Pnp2367.and_r _ _ (Found.Pnp2367.and_r _ _ h'))⟩
  | jmp l => exact ble_le _ _ h

theorem closed_nth (n : Nat) : forall (p : List Ins) (pc : Nat) (i : Ins), closedB n p = true -> nthI p pc = some i ->
    insB n i = true
  | [], _, _, _, h => by cases h
  | j :: p, 0, i, hc, h => by
    cases h
    exact Found.Pnp2367.and_l _ _ hc
  | _ :: p, pc + 1, i, hc, h => closed_nth n p pc i (Found.Pnp2367.and_r _ _ hc) h

theorem closed_wf (p : List Ins) (h : closedB p.length p = true) : WF p :=
  fun pc i hi => ins_tgt _ i (closed_nth _ p pc i h hi)

def SD (D : List Ins) : Nat := regB D + 100

def hq (a j c : Nat) : Nat := 17 + (Lq a j c + 2)

def hs (a j c : Nat) : Nat := hq a j c + 3

def hE (a j c : Nat) (D : List Ins) : Nat := hs a j c + D.length

def hP (a j c : Nat) (D : List Ins) : List Ins :=
  dupP 13 (SD D + 13) (SD D + 94) (SD D + 95) ++ ((relocP (SD D) (wq a j c)).map (shift 17) ++
    ([Ins.pop (SD D + 90) (hs a j c) (hq a j c + 1) (hq a j c + 1), Ins.push 16 false, Ins.jmp (hE a j c D)] ++
    ((clampP D.length D).map (shift (hs a j c)) ++ [])))

theorem h_len (a j c : Nat) (D : List Ins) : (hP a j c D).length = hE a j c D := by
  show (dupP 13 (SD D + 13) (SD D + 94) (SD D + 95) ++ ((relocP (SD D) (wq a j c)).map (shift 17) ++
    ([Ins.pop (SD D + 90) (hs a j c) (hq a j c + 1) (hq a j c + 1), Ins.push 16 false, Ins.jmp (hE a j c D)] ++
    ((clampP D.length D).map (shift (hs a j c)) ++ [])))).length = hq a j c + 3 + D.length
  have e : (clampP D.length D).length = D.length := Found.Pnp289.len_map _ D
  rw [len_appG, len_appG, len_appG, len_appG, len_mapG, Found.Pnp69.relocP_len, wq_len, len_mapG, e]
  show 17 + (Lq a j c + 2 + (3 + (D.length + 0))) = 17 + (Lq a j c + 2) + 3 + D.length
  lib_nat

section
variable (a j c : Nat) (D : List Ins)

theorem hf_dup : Frag (hP a j c D) 0 (dupP 13 (SD D + 13) (SD D + 94) (SD D + 95)) :=
  Found.Pnp2347.frag_pre _ 0 _ _ (Found.Pnp59.frag_self (hP a j c D))

theorem hf_wq : Frag (hP a j c D) 17 (relocP (SD D) (wq a j c)) :=
  frag_mid2 (hP a j c D) 0 17 _ _ _ (Found.Pnp59.frag_self (hP a j c D)) rfl

theorem pre_eq : hP a j c D = (dupP 13 (SD D + 13) (SD D + 94) (SD D + 95) ++ ((relocP (SD D) (wq a j c)).map (shift 17) ++
    [Ins.pop (SD D + 90) (hs a j c) (hq a j c + 1) (hq a j c + 1), Ins.push 16 false, Ins.jmp (hE a j c D)])) ++
    ((clampP D.length D).map (shift (hs a j c)) ++ []) := by
  show _ = _
  rw [Found.Pnp2414.app_assocI, Found.Pnp2414.app_assocI]
  rfl

theorem pre_len : (dupP 13 (SD D + 13) (SD D + 94) (SD D + 95) ++ ((relocP (SD D) (wq a j c)).map (shift 17) ++
    [Ins.pop (SD D + 90) (hs a j c) (hq a j c + 1) (hq a j c + 1), Ins.push 16 false, Ins.jmp (hE a j c D)])).length =
    hs a j c := by
  rw [len_appG, len_appG, len_mapG, Found.Pnp69.relocP_len, wq_len]
  rfl

theorem hf_D : Frag (hP a j c D) (hs a j c) (clampP D.length D) := by
  have h : Frag (hP a j c D) 0 ((dupP 13 (SD D + 13) (SD D + 94) (SD D + 95) ++ ((relocP (SD D) (wq a j c)).map (shift 17) ++
      [Ins.pop (SD D + 90) (hs a j c) (hq a j c + 1) (hq a j c + 1), Ins.push 16 false, Ins.jmp (hE a j c D)])) ++
      ((clampP D.length D).map (shift (hs a j c)) ++ [])) := by
    rw [← pre_eq a j c D]
    exact Found.Pnp59.frag_self (hP a j c D)
  have h2 := frag_mid2 (hP a j c D) 0 (hs a j c) _ _ _ h (pre_len a j c D)
  rw [Nat.zero_add] at h2
  exact h2

theorem at_h (i : Nat) (ins : Ins)
    (hi : nthI [Ins.pop (SD D + 90) (hs a j c) (hq a j c + 1) (hq a j c + 1), Ins.push 16 false, Ins.jmp (hE a j c D)] i =
      some ins) : nthI (hP a j c D) (hq a j c + i) = some ins := by
  have e : hq a j c + i = (dupP 13 (SD D + 13) (SD D + 94) (SD D + 95)).length +
      (((relocP (SD D) (wq a j c)).map (shift 17)).length + i) := by
    rw [len_mapG, Found.Pnp69.relocP_len, wq_len]
    show 17 + (Lq a j c + 2) + i = 17 + (Lq a j c + 2 + i)
    lib_nat
  rw [e]
  show nthI (dupP 13 (SD D + 13) (SD D + 94) (SD D + 95) ++ ((relocP (SD D) (wq a j c)).map (shift 17) ++
    ([Ins.pop (SD D + 90) (hs a j c) (hq a j c + 1) (hq a j c + 1), Ins.push 16 false, Ins.jmp (hE a j c D)] ++
    ((clampP D.length D).map (shift (hs a j c)) ++ [])))) _ = _
  rw [Found.Pnp2342.nthI_app_right, Found.Pnp2342.nthI_app_right]
  exact Found.Pnp2342.nthI_app_left _ _ _ _ hi

theorem at_h0 : nthI (hP a j c D) (hq a j c) =
    some (Ins.pop (SD D + 90) (hs a j c) (hq a j c + 1) (hq a j c + 1)) := at_h a j c D 0 _ rfl
theorem at_h1 : nthI (hP a j c D) (hq a j c + 1) = some (Ins.push 16 false) := at_h a j c D 1 _ rfl
theorem at_h2 : nthI (hP a j c D) (hq a j c + 2) = some (Ins.jmp (hE a j c D)) := at_h a j c D 2 _ rfl

theorem h_closed : closedB (hP a j c D).length (hP a j c D) = true := by
  rw [h_len]
  have hS : hs a j c <= hE a j c D := Nat.le_add_right _ _
  have hQ : hq a j c + 1 <= hE a j c D := Nat.le_trans (Nat.add_le_add_left (Found.Pnp2367.ble_le 1 3 rfl) _) hS
  have h17 : 17 <= hE a j c D := Nat.le_trans (Nat.le_trans (Nat.le_add_right 17 _) (Nat.le_succ _)) hQ
  have c4 : closedB (hE a j c D) ((clampP D.length D).map (shift (hs a j c)) ++ []) = true :=
    closed_app _ [] rfl _ (closed_shift _ _ _ (clamp_closed D.length D))
  have c3 : closedB (hE a j c D) [Ins.pop (SD D + 90) (hs a j c) (hq a j c + 1) (hq a j c + 1), Ins.push 16 false,
      Ins.jmp (hE a j c D)] = true := by
    show (Nat.ble (hs a j c) (hE a j c D) && (Nat.ble (hq a j c + 1) (hE a j c D) && Nat.ble (hq a j c + 1) (hE a j c D))
      && (true && (Nat.ble (hE a j c D) (hE a j c D) && true))) = true
    rw [le_ble _ _ hS, le_ble _ _ hQ, le_ble _ _ (Nat.le_refl _)]
    rfl
  have c2 : closedB (hE a j c D) ((relocP (SD D) (wq a j c)).map (shift 17)) = true := by
    have h := closed_shift _ 17 _ (reloc_closed _ (SD D) (wq a j c) (wq_closed a j c))
    rw [wq_len] at h
    exact closed_mono _ _ (Nat.le_trans (Nat.le_succ _) hQ) _ h
  have c1 : closedB (hE a j c D) (dupP 13 (SD D + 13) (SD D + 94) (SD D + 95)) = true := closed_mono 17 _ h17 _ rfl
  exact closed_app _ _ (closed_app _ _ (closed_app _ _ c4 _ c3) _ c2) _ c1

theorem h_wf : WF (hP a j c D) := closed_wf _ (h_closed a j c D)

end

end Found.Pnp2429

#print axioms Found.Pnp2429.regs_regB
#print axioms Found.Pnp2429.regs_clamp
#print axioms Found.Pnp2429.clamp_closed
#print axioms Found.Pnp2429.ins_tgt
#print axioms Found.Pnp2429.closed_nth
#print axioms Found.Pnp2429.closed_wf
#print axioms Found.Pnp2429.h_len
#print axioms Found.Pnp2429.hf_dup
#print axioms Found.Pnp2429.hf_wq
#print axioms Found.Pnp2429.pre_eq
#print axioms Found.Pnp2429.pre_len
#print axioms Found.Pnp2429.hf_D
#print axioms Found.Pnp2429.at_h
#print axioms Found.Pnp2429.at_h0
#print axioms Found.Pnp2429.at_h1
#print axioms Found.Pnp2429.at_h2
#print axioms Found.Pnp2429.h_closed
#print axioms Found.Pnp2429.h_wf
