/-
  T330 piece 312. found/Pnp312 -- the instance builder (route W, step W4d).

  RED A B = MOVE 13 2; the counting loop (Pnp311) at 5; EMIT 13 ([true, true] ++ [true, false]^B);
  MOVE 3 13. From the input registers inpR x it ends at its last instruction with exactly the
  input registers of the instance enc (tr (B + A |x|)) x = [false, true]^(B + A|x|) ++
  [true, true] ++ x (red_run), in redN A B |x| steps, linear in |x|.
    * dbl_tr, WB, o3, o4, RED, loop_len, red_len, redN, red_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp311

namespace Found.Pnp312

open Found.Pnp4 (enc dbl)
open Found.Pnp20 (Ins Cfg run upd selR nthI revApp move upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq shift emit pushAll frag_emit_run frag_move_run)
open Found.Pnp23 (tr)
open Found.Pnp59 (inpR inpR_13)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf130 (len_app map_len regs_of)
open Found.Owf137 (inp_other)
open Found.Pnp311 (ftP tfP rev_tf rev_ft ft_add loopAt loop_run emit_frag)

theorem dbl_tr : forall L : Nat, dbl (tr L) = ftP L
  | 0 => rfl
  | L + 1 => congrArg (fun u => false :: true :: u) (dbl_tr L)

def WB (B : Nat) : List Bool := [true, true] ++ tfP B

def o3 (A : Nat) : Nat := 5 + (loopAt 5 A).length
def o4 (A B : Nat) : Nat := o3 A + (emit 13 (WB B)).length

def RED (A B : Nat) : List Ins :=
  (move 13 2).map (shift 0) ++ (loopAt 5 A ++ (emit 13 (WB B) ++ (move 3 13).map (shift (o4 A B))))

theorem loop_len (o A : Nat) : (loopAt o A).length = 1 + (((ftP A).length + 2) + ((ftP A).length + 2)) := by
  unfold loopAt
  rw [len_app, len_app, len_app, len_app, len_app, len_app, Found.Pnp24.len_emit]
  show 1 + (1 + ((ftP A).length + (1 + (1 + ((ftP A).length + 1))))) = _
  generalize (ftP A).length = E
  lib_nat

theorem red_len (A B : Nat) : (RED A B).length = o4 A B + 5 := by
  unfold RED
  rw [len_app, len_app, len_app, map_len, map_len]
  show 5 + ((loopAt 5 A).length + ((emit 13 (WB B)).length + 5)) = 5 + (loopAt 5 A).length + (emit 13 (WB B)).length + 5
  rw [Nat.add_assoc 5, Nat.add_assoc 5, Nat.add_assoc (loopAt 5 A).length]

/-- The step count of RED on inputs of length n. -/
def redN (A B n : Nat) : Nat :=
  (3 * n + 1) + ((((ftP A).length + 3) * n + 1) + ((WB B).length + (3 * (tfP (A * n) ++ []).length + 1)))

theorem red_run (prog : List Ins) (A B : Nat) (hs : Sub prog 0 (RED A B)) (x : List Bool) :
    Runs prog (redN A B x.length) 0 (inpR x) (o4 A B + 5) (inpR (enc (tr (B + A * x.length)) x)) := by
  have s1 : Sub prog 0 ((move 13 2).map (shift 0)) := sub_app_l _ _ _ _ hs
  have r1 : Sub prog 5 (loopAt 5 A ++ (emit 13 (WB B) ++ (move 3 13).map (shift (o4 A B)))) := sub_app_r _ _ _ _ hs
  have s2 : Sub prog 5 (loopAt 5 A) := sub_app_l _ _ _ _ r1
  have r2 : Sub prog (o3 A) (emit 13 (WB B) ++ (move 3 13).map (shift (o4 A B))) := sub_app_r _ _ _ _ r1
  have s3 : Sub prog (o3 A) (emit 13 (WB B)) := sub_app_l _ _ _ _ r2
  have s4 : Sub prog (o4 A B) ((move 3 13).map (shift (o4 A B))) := sub_app_r _ _ _ _ r2
  -- phase 1: MOVE 13 2
  have ⟨y1, R1, y1_2, y1_13, y1O⟩ := Found.Owf148.mvR prog 0 13 2 (sub_frag _ _ _ s1) rfl x (inpR x)
    (inpR_13 x) (inp_other x 2 rfl)
  -- phase 2: the loop
  have ⟨y2, R2, y2_2, y2_13, y2_3, y2O⟩ := loop_run prog 5 A s2 (revApp x []) y1 y1_2
  have hx3 : 5 + 1 + (((ftP A).length + 2) + ((ftP A).length + 2)) = o3 A := by
    unfold o3
    rw [loop_len, Nat.add_assoc]
  rw [hx3] at R2
  -- phase 3: EMIT 13
  have R3 := frag_emit_run prog 13 (WB B) (o3 A) y2 (emit_frag _ _ _ _ s3)
  have hx4 : o3 A + (WB B).length = o4 A B := by
    unfold o4
    rw [Found.Pnp24.len_emit]
  rw [hx4] at R3
  -- phase 4: MOVE 3 13
  let y3 := pushAll y2 13 (WB B)
  have y3_3 : y3 3 = tfP (A * x.length) ++ [] := by
    show pushAll y2 13 (WB B) 3 = _
    rw [Found.Pnp24.pushAll_eq, upd_other _ 13 3 _ rfl, y2_3, y1O 3 rfl rfl, inp_other x 3 rfl,
      Found.Owf147.len_revApp_nil]
  have y3_13 : y3 13 = ftP B ++ (true :: true :: x) := by
    show pushAll y2 13 (WB B) 13 = _
    rw [Found.Pnp24.pushAll_eq, upd_same, y2_13, y1_13, Found.Pnp75.revApp_nil2]
    show revApp (tfP B) (revApp [true, true] x) = _
    exact rev_tf B _
  have m := frag_move_run prog (o4 A B) 3 13 (sub_frag _ _ _ s4) rfl _ _ y3 y3_3 y3_13
  have R4 := regs_of prog _ _ _ y3 m.1
  have R := runs_seq prog _ _ _ _ _ _ _ _ R1 (runs_seq prog _ _ _ _ _ _ _ _ R2
    (runs_seq prog _ _ _ _ _ _ _ _ R3 R4))
  rw [Found.Owf147.len_revApp_nil] at R
  refine And.intro R.1 (fun i => (R.2 i).trans ?_)
  show (run prog (3 * (tfP (A * x.length) ++ []).length + 1) (Cfg.mk (o4 A B) y3)).regs i =
    inpR (enc (tr (B + A * x.length)) x) i
  -- the final registers
  cases h13 : Nat.beq i 13 with
  | true =>
    have e := Found.Pnp2.beq_eq i 13 h13
    rw [e, m.2.2.1, inpR_13]
    show revApp (tfP (A * x.length) ++ []) (ftP B ++ (true :: true :: x)) = enc (tr (B + A * x.length)) x
    rw [Found.Owf125.app_nil', rev_tf, <- Found.Owf140.app_assoc', ft_add]
    show _ = dbl (tr (B + A * x.length)) ++ (true :: true :: x)
    rw [dbl_tr]
  | false =>
    rw [inp_other _ i h13]
    cases h3 : Nat.beq i 3 with
    | true =>
      have e := Found.Pnp2.beq_eq i 3 h3
      rw [e]
      exact m.2.1
    | false =>
      have hs3 : Nat.beq 3 13 = false := rfl
      rw [m.2.2.2 i h3 h13]
      show pushAll y2 13 (WB B) i = []
      rw [Found.Pnp24.pushAll_eq, upd_other _ 13 i _ h13]
      cases h2 : Nat.beq i 2 with
      | true =>
        have e := Found.Pnp2.beq_eq i 2 h2
        rw [e]
        exact y2_2
      | false =>
        rw [y2O i h2 h13 h3, y1O i h13 h2]
        exact inp_other x i h13

end Found.Pnp312

#print axioms Found.Pnp312.dbl_tr
#print axioms Found.Pnp312.loop_len
#print axioms Found.Pnp312.red_len
#print axioms Found.Pnp312.red_run
