/-
  T330 piece 2949. found/Pnp2949 -- cell 3, step C3-7 (s2d-1): padding by a chosen field.
  Pnp277's padP pads by 2^|z| for the whole input z, too large for the decider's time budget. padK (35 instructions)
  pads by 2^|u| for the first field u of the input enc u w only: UNENC 13 -> 3 puts u (reversed) in register 3 and leaves
  w in 13, register 4 := 1, the doubling loop of Pnp276 (offset 8) makes register 4 equal to 1^(2^|u|), then MOVE 13 2,
  MOVE 2 16 (giving w), PUSH 16 false and MOVE 4 16 leave 1^(2^|u|) 0 w in the output register. The run takes at most
  13 * 2^|u| + 8 |u| + 6 |w| + 8 steps (padK_runs), so every larger step budget gives the padded string (padK_res).
    * padK, padK_len, frag_un0, frag_dbl8, frag_mv19, frag_mv24, frag_mv30, push_run, e_padK, padK_runs, padK_res.
  CIC dependence: none.
-/
import found.Pnp277
namespace Found.Pnp2949
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp4 (enc)
open Found.Pnp20 (Ins Cfg run exec upd nthI move revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq frag_move_run shift)
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr revApp_tr)
open Found.Pnp59 (inpR)
open Found.Owf4 (resRM)
open Found.Owf147 (tr_len)
open Found.Pnp274 (dbl fo nbo)

def padK : List Ins :=
  Found.Pnp71.unencP 13 3 ++ ([.push 4 true] ++ ((dbl 3 4 5).map (shift 8) ++ ((move 13 2).map (shift 19) ++
    ((move 2 16).map (shift 24) ++ ([.push 16 false] ++ (move 4 16).map (shift 30))))))

theorem padK_len : padK.length = 35 := rfl

theorem frag_un0 : Frag padK 0 (Found.Pnp71.unencP 13 3) := fun i ins h =>
  match i, h with
  | 0, h => by cases h; rfl
  | 1, h => by cases h; rfl
  | 2, h => by cases h; rfl
  | 3, h => by cases h; rfl
  | 4, h => by cases h; rfl
  | 5, h => by cases h; rfl
  | 6, h => by cases h; rfl
  | _ + 7, h => by cases h

theorem frag_dbl8 : Frag padK 8 (dbl 3 4 5) := fun i ins h =>
  match i, h with
  | 0, h => by cases h; rfl
  | 1, h => by cases h; rfl
  | 2, h => by cases h; rfl
  | 3, h => by cases h; rfl
  | 4, h => by cases h; rfl
  | 5, h => by cases h; rfl
  | 6, h => by cases h; rfl
  | 7, h => by cases h; rfl
  | 8, h => by cases h; rfl
  | 9, h => by cases h; rfl
  | 10, h => by cases h; rfl
  | _ + 11, h => by cases h

theorem frag_mv19 : Frag padK 19 (move 13 2) := fun i ins h =>
  match i, h with
  | 0, h => by cases h; rfl
  | 1, h => by cases h; rfl
  | 2, h => by cases h; rfl
  | 3, h => by cases h; rfl
  | 4, h => by cases h; rfl
  | _ + 5, h => by cases h

theorem frag_mv24 : Frag padK 24 (move 2 16) := fun i ins h =>
  match i, h with
  | 0, h => by cases h; rfl
  | 1, h => by cases h; rfl
  | 2, h => by cases h; rfl
  | 3, h => by cases h; rfl
  | 4, h => by cases h; rfl
  | _ + 5, h => by cases h

theorem frag_mv30 : Frag padK 30 (move 4 16) := fun i ins h =>
  match i, h with
  | 0, h => by cases h; rfl
  | 1, h => by cases h; rfl
  | 2, h => by cases h; rfl
  | 3, h => by cases h; rfl
  | 4, h => by cases h; rfl
  | _ + 5, h => by cases h

theorem push_run (o r : Nat) (b : Bool) (x : Nat -> List Bool) (h : nthI padK o = some (.push r b)) :
    Runs padK 1 o x (o + 1) (upd x r (b :: x r)) := by
  show (exec (Cfg.mk o x) (nthI padK o)).pc = o + 1 /\ forall i, (exec (Cfg.mk o x) (nthI padK o)).regs i = _
  rw [h]
  exact And.intro rfl (fun _ => rfl)

theorem e_padK (u w P S : Nat) (hS : S <= 10 * (P * 1) + 4 * u + 1) :
    (4 * u + 2) + 1 + S + (3 * w + 1) + (3 * w + 1) + (1 + (3 * (P * 1) + 1)) <= 13 * P + 8 * u + 6 * w + 8 := by
  have e : (4 * u + 2) + 1 + (10 * (P * 1) + 4 * u + 1) + (3 * w + 1) + (3 * w + 1) + (1 + (3 * (P * 1) + 1)) =
      13 * P + 8 * u + 6 * w + 8 := by lib_nat
  rw [<- e]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hS _) _) _) _

/-- **The padding stage by a field:** enc u w |-> 1^(2^|u|) 0 w. -/
theorem padK_runs (u w : List Bool) : Exists fun N => Exists fun y =>
    N <= 13 * pow2 u.length + 8 * u.length + 6 * w.length + 8 /\ Runs padK N 0 (inpR (enc u w)) padK.length y /\
      y 16 = tr (pow2 u.length * 1) ++ false :: w := by
  let y0 := inpR (enc u w)
  have i13 : y0 13 = enc u w := Found.Pnp59.inpR_13 _
  have q : forall i, Nat.beq i 13 = false -> y0 i = [] := fun i h => Found.Owf137.inp_other _ i h
  have R1 := Found.Owf148.unR padK 0 3 frag_un0 rfl u w y0 i13
  let y1 := Found.Pnp71.unOut 13 3 y0 u w
  have y13 : y1 3 = revApp u [] := (Found.Owf140.uo_X 13 3 y0 u w).trans (congrArg (revApp u) (q 3 rfl))
  have y113 : y1 13 = w := Found.Owf140.uo_S 13 3 rfl y0 u w
  have y1O : forall i, Nat.beq i 3 = false -> Nat.beq i 13 = false -> y1 i = [] :=
    fun i h1 h2 => (Found.Owf140.uo_o 13 3 i h1 h2 y0 u w).trans (q i h2)
  -- register 4 := 1
  have R2 := push_run 7 4 true y1 rfl
  let y2 := upd y1 4 (true :: y1 4)
  have y24 : y2 4 = tr 1 := by
    show upd y1 4 (true :: y1 4) 4 = true :: []
    rw [upd_same, y1O 4 rfl rfl]
  have y25 : y2 5 = [] := (upd_other y1 4 5 _ rfl).trans (y1O 5 rfl rfl)
  have y23 : y2 3 = revApp u [] := (upd_other y1 4 3 _ rfl).trans y13
  -- doubling at offset 8
  have ⟨R3, y34, _, y3O⟩ := Found.Pnp276.dbl_runO 3 4 5 padK 8 frag_dbl8 rfl rfl rfl rfl rfl rfl
    (revApp u []) y2 1 y23 y24 y25
  let y3 := iter 3 (fo 4 5) (revApp u []) y2
  have y313 : y3 13 = w := (y3O 13 rfl rfl rfl).trans ((upd_other y1 4 13 _ rfl).trans y113)
  have y32 : y3 2 = [] := (y3O 2 rfl rfl rfl).trans ((upd_other y1 4 2 _ rfl).trans (y1O 2 rfl rfl))
  have y316 : y3 16 = [] := (y3O 16 rfl rfl rfl).trans ((upd_other y1 4 16 _ rfl).trans (y1O 16 rfl rfl))
  rw [Found.Owf147.len_revApp_nil] at y34
  -- MOVE 13 2
  have ⟨y4, R4, y42, _, y4O⟩ := Found.Owf148.mvR padK 19 13 2 frag_mv19 rfl w y3 y313 y32
  have y416 : y4 16 = [] := (y4O 16 rfl rfl).trans y316
  have y44 : y4 4 = tr (pow2 u.length * 1) := (y4O 4 rfl rfl).trans y34
  -- MOVE 2 16
  have ⟨y5, R5, y516, _, y5O⟩ := Found.Owf148.mvR padK 24 2 16 frag_mv24 rfl (revApp w []) y4 y42 y416
  rw [Found.Owf125.rev_rev] at y516
  have y54 : y5 4 = tr (pow2 u.length * 1) := (y5O 4 rfl rfl).trans y44
  -- PUSH 16 false
  have R6 := push_run 29 16 false y5 rfl
  let y6 := upd y5 16 (false :: y5 16)
  have y616 : y6 16 = false :: w := by
    show upd y5 16 (false :: y5 16) 16 = _
    rw [upd_same, y516]
  have y64 : y6 4 = tr (pow2 u.length * 1) := (upd_other y5 16 4 _ rfl).trans y54
  -- MOVE 4 16
  have mv := frag_move_run padK 30 4 16 frag_mv30 rfl (y6 4) (y6 16) y6 rfl rfl
  let n7 := 3 * (y6 4).length + 1
  let y7 := (run padK n7 (Cfg.mk 30 y6)).regs
  have R7 : Runs padK n7 30 y6 35 y7 := And.intro mv.1 (fun _ => rfl)
  have y716 : y7 16 = tr (pow2 u.length * 1) ++ false :: w := by
    show (run padK n7 (Cfg.mk 30 y6)).regs 16 = _
    rw [mv.2.2.1, y64, y616, revApp_tr]
  have R := runs_seq padK _ _ 0 29 35 y0 y5 y7
    (runs_seq padK _ _ 0 24 29 y0 y4 y5
      (runs_seq padK _ _ 0 19 24 y0 y3 y4
        (runs_seq padK _ _ 0 8 19 y0 y2 y3 (runs_seq padK _ _ 0 7 8 y0 y1 y2 R1 R2) R3) R4) R5)
    (runs_seq padK _ _ 29 30 35 y5 y6 y7 R6 R7)
  refine Exists.intro _ (Exists.intro y7 (And.intro ?_ (And.intro R y716)))
  have hS := Found.Pnp275.dbl_steps 3 4 5 rfl rfl rfl rfl (revApp u []) y2 1 y24 y25
  rw [Found.Owf147.len_revApp_nil] at hS
  have hl : (revApp w []).length = w.length := Found.Owf147.len_revApp_nil w
  show (4 * u.length + 2) + 1 + steps 3 (nbo 4 5) (fo 4 5) (revApp u []) y2 + (3 * w.length + 1) +
      (3 * (revApp w []).length + 1) + (1 + (3 * (y6 4).length + 1)) <= _
  rw [hl, y64, tr_len]
  exact e_padK u.length w.length (pow2 u.length) _ hS

theorem padK_res (u w : List Bool) (t : Nat) (ht : 13 * pow2 u.length + 8 * u.length + 6 * w.length + 8 <= t) :
    resRM padK t (enc u w) = some (tr (pow2 u.length) ++ false :: w) := by
  have ⟨N, y, hN, R, hy⟩ := padK_runs u w
  rw [Found.Owf125.res_of_runs padK N t (enc u w) y R (Nat.le_trans hN ht), hy, Nat.mul_one]

end Found.Pnp2949

#print axioms Found.Pnp2949.padK_len
#print axioms Found.Pnp2949.frag_un0
#print axioms Found.Pnp2949.frag_dbl8
#print axioms Found.Pnp2949.frag_mv19
#print axioms Found.Pnp2949.frag_mv24
#print axioms Found.Pnp2949.frag_mv30
#print axioms Found.Pnp2949.push_run
#print axioms Found.Pnp2949.e_padK
#print axioms Found.Pnp2949.padK_runs
#print axioms Found.Pnp2949.padK_res
