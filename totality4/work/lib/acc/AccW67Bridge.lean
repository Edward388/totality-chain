/-
  lib/acc/AccW67Bridge.lean — T46 shared library, P vs NP cell 5' (round 1401). **The function model and the list model
  of wall W67 agree.** A list of MOD_6 gates G becomes the function circuit with weights wa (gat G g) and constants
  cst G g; then the number of gates on is the same (cntGW_onC), the second count bit is the same (b2f_t), and the wires
  of weight not 0 mod 6 are at most the list wires (wires_le). So W67F implies W67 (w67F_list), and with cube_w67 the
  open cube statement CubeB2 implies the open wall W67 as written in AccW67Stmt (cube_W67). Lean 4 core only, proofs
  by hand, no axioms.
-/
import lib.acc.AccW67CubeImp
namespace LibAccW67Bridge
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccXm6W (cntGW gW cntW)
open LibAccFull1Chk (b2t)
open LibAccSubXorTop (b2f)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccW67Cube (gv onC CubeB2)
open LibAccB2GatesL (lstS wa gat len_lst cntW_lst cntB_lst cntF)
open LibAccIndepGreedy (cnt rd)
open LibAccUnitPick (ups)
open LibAccW67CubeImp (W67F cube_w67 pw_mono)

/-- The constant of gate g. -/
def cst : List (List Nat × Nat) → Nat → Nat
  | [], _ => 0
  | p :: G, g => match g with
    | 0 => p.2
    | j + 1 => cst G j

theorem onC_shift (F : Nat → (Nat → Bool) → Bool) (x : Nat → Bool) : ∀ r,
    onC F x (r + 1) = cond (F 0 x) 1 0 + onC (fun g => F (g + 1)) x r
  | 0 => by
    show 0 + cond (F 0 x) 1 0 = cond (F 0 x) 1 0 + 0
    rw [Nat.zero_add, Nat.add_zero]
  | r + 1 => by
    show onC F x (r + 1) + cond (F (r + 1) x) 1 0 = cond (F 0 x) 1 0 + (onC (fun g => F (g + 1)) x r + cond (F (r + 1) x) 1 0)
    rw [onC_shift F x r, Nat.add_assoc]

theorem gW_lst (ws : List Nat) (c n : Nat) (z : Nat → Bool) :
    gW ws c (lstS n z) = LibAccSymLCirc.gval (sw (wa ws) z n + c) := by
  show LibAccSymLCirc.gval (cntW ws (lstS n z) + c) = _
  rw [cntW_lst]

theorem cntGW_onC (n : Nat) (z : Nat → Bool) : ∀ G : List (List Nat × Nat),
    cntGW G (lstS n z) = onC (gv (fun g => wa (gat G g)) (cst G) n) z G.length
  | [] => rfl
  | (ws, c) :: G => by
    show cond (gW ws c (lstS n z)) (cntGW G (lstS n z) + 1) (cntGW G (lstS n z)) =
      onC (gv (fun g => wa (gat ((ws, c) :: G) g)) (cst ((ws, c) :: G)) n) z (G.length + 1)
    rw [onC_shift, cntGW_onC n z G, gW_lst]
    show cond (LibAccSymLCirc.gval (sw (wa ws) z n + c)) (onC (gv (fun g => wa (gat G g)) (cst G) n) z G.length + 1)
        (onC (gv (fun g => wa (gat G g)) (cst G) n) z G.length) =
      cond (LibAccSymLCirc.gval (sw (wa ws) z n + c)) 1 0 + onC (gv (fun g => wa (gat G g)) (cst G) n) z G.length
    generalize onC (gv (fun g => wa (gat G g)) (cst G) n) z G.length = X
    cases LibAccSymLCirc.gval (sw (wa ws) z n + c) with
    | false => exact (Nat.zero_add X).symm
    | true => exact Nat.add_comm X 1

theorem b2t4 (t : Nat) : b2t (t + 4) = b2t t := by
  have h4 : (0:Nat) < 4 := by decide
  show ((t + 4) % 4 == 2 || (t + 4) % 4 == 3) = (t % 4 == 2 || t % 4 == 3)
  rw [LibNatMod.mod_eq_md h4, LibNatMod.mod_eq_md h4]
  show (md 4 (t + 4 * 1) == 2 || md 4 (t + 4 * 1) == 3) = _
  rw [LibMod.md_add_mul h4 t 1]

theorem b2f_t : ∀ t, b2f t = b2t t
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | m + 4 => by
    show b2f m = b2t (m + 4)
    rw [b2t4, b2f_t m]

theorem wAt_wa : ∀ (ws : List Nat) (p : Nat), LibAccSqAdd.wAt ws p = wa ws p
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ws, k + 1 => wAt_wa ws k

theorem ind_le (w : Nat) : ind (!Nat.beq (md 6 w) 0) ≤ cond (!Nat.beq w 0) 1 0 := by
  cases w with
  | zero => exact Nat.le_refl 0
  | succ k =>
    show ind (!Nat.beq (md 6 (k + 1)) 0) ≤ 1
    cases (!Nat.beq (md 6 (k + 1)) 0) with
    | false => exact Nat.zero_le 1
    | true => exact Nat.le_refl 1

/-- Wires of one gate: weights not 0 mod 6 are at most the nonzero weights. -/
theorem gate_wires (ws : List Nat) : ∀ n,
    gsum (fun e => ind (!Nat.beq (md 6 (wa ws e)) 0)) n ≤ cnt (rd ws) (ups n)
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show gsum (fun e => ind (!Nat.beq (md 6 (wa ws e)) 0)) n + ind (!Nat.beq (md 6 (wa ws n)) 0) ≤
      cond (rd ws n) (cnt (rd ws) (ups n) + 1) (cnt (rd ws) (ups n))
    have h1 := gate_wires ws n
    have h2 := ind_le (wa ws n)
    have e : rd ws n = !Nat.beq (wa ws n) 0 := by
      show (!Nat.beq (LibAccSqAdd.wAt ws n) 0) = _
      rw [wAt_wa]
    rw [e]
    revert h2
    cases (!Nat.beq (wa ws n) 0) with
    | false => intro h2; exact Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_refl _)
    | true => intro h2; exact Nat.add_le_add h1 h2

theorem gsum_sh (f : Nat → Nat) : ∀ r, gsum f (r + 1) = f 0 + gsum (fun g => f (g + 1)) r
  | 0 => by
    show 0 + f 0 = f 0 + 0
    rw [Nat.zero_add, Nat.add_zero]
  | r + 1 => by
    show gsum f (r + 1) + f (r + 1) = f 0 + (gsum (fun g => f (g + 1)) r + f (r + 1))
    rw [gsum_sh f r, Nat.add_assoc]

/-- **wires_le**: the wires of weight not 0 mod 6 of the function circuit are at most the list wires. -/
theorem wires_le (n : Nat) : ∀ G : List (List Nat × Nat),
    LibAccW65Stmt.wiresM (fun g i => md 6 (wa (gat G g) i)) G.length n ≤ LibAccW67Stmt.wiresL G n
  | [] => Nat.le_refl 0
  | (ws, c) :: G => by
    show gsum (fun g => gsum (fun e => ind (!Nat.beq (md 6 (wa (gat ((ws, c) :: G) g) e)) 0)) n) (G.length + 1) ≤
      cnt (rd ws) (ups n) + LibAccW67Stmt.wiresL G n
    rw [gsum_sh]
    exact Nat.add_le_add (gate_wires ws n) (wires_le n G)

/-- **w67F_list**: the function-model wall W67F implies the list-model wall W67. -/
theorem w67F_list (h : W67F) : LibAccW67Stmt.W67 :=
  match h with
  | ⟨C, e, f, hfe, hw⟩ => ⟨C, e, f, hfe, fun n G psi hC => by
      have hb := hw n G.length (fun g => wa (gat G g)) (cst G) psi (fun x => by
        have q := hC (lstS n x) (len_lst n x)
        rw [cntGW_onC, cntB_lst, ← cntF, ← b2f_t] at q
        exact q)
      exact Nat.le_trans hb (Nat.mul_le_mul_left C (pw_mono _ _ (Nat.succ_le_succ (wires_le n G)) f))⟩

/-- **cube_W67**: the open cube statement CubeB2 implies the open wall W67 of AccW67Stmt. -/
theorem cube_W67 (h : CubeB2) : LibAccW67Stmt.W67 := w67F_list (cube_w67 h)

end LibAccW67Bridge

#print axioms LibAccW67Bridge.cst
#print axioms LibAccW67Bridge.onC_shift
#print axioms LibAccW67Bridge.gW_lst
#print axioms LibAccW67Bridge.cntGW_onC
#print axioms LibAccW67Bridge.b2t4
#print axioms LibAccW67Bridge.b2f_t
#print axioms LibAccW67Bridge.wAt_wa
#print axioms LibAccW67Bridge.ind_le
#print axioms LibAccW67Bridge.gate_wires
#print axioms LibAccW67Bridge.gsum_sh
#print axioms LibAccW67Bridge.wires_le
#print axioms LibAccW67Bridge.w67F_list
#print axioms LibAccW67Bridge.cube_W67
