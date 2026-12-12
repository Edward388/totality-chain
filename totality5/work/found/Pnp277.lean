/-
  T330 piece 277. found/Pnp277 -- the padding stage: z |-> 1^(2^|z|) 0 z on the register machine
  (route W, step W4a).

  padP (30 instructions): a copy loop moves the input z (register 13) to register 2 (reversed) and
  a counter 1^|z| to register 3; register 4 := 1; the doubling program (Pnp276 at offset 8) makes
  register 4 equal to 1^(2^|z|); then MOVE 2 16 (giving z), PUSH 16 false and MOVE 4 16 leave
  1^(2^|z|) 0 z in the output register 16. The run takes at most 13 * 2^|z| + 11 |z| + 6 steps, so
  every step budget beyond that gives the padded string (pad_res).
    * padP, dup_run, frag_dbl8, frag_mv19, frag_mv25, pad_runs, pad_res.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp276

namespace Found.Pnp277

open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins Cfg run step exec upd selR nthI move revApp upd_same upd_other popTo)
open Found.Pnp21 (Frag Runs runs_seq frag_move_run shift)
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr revApp_tr)
open Found.Pnp59 (inpR)
open Found.Owf4 (resRM)
open Found.Owf147 (tr_len)
open Found.Pnp274 (dbl fo nbo)

def padP : List Ins :=
  [.pop 13 7 1 4, .push 2 false, .push 3 true, .jmp 0, .push 2 true, .push 3 true, .jmp 0, .push 4 true] ++
    ((dbl 3 4 5).map (shift 8) ++ ((move 2 16).map (shift 19) ++ ([.push 16 false] ++ (move 4 16).map (shift 25))))

theorem padP_len : padP.length = 30 := rfl

theorem e_dup (n : Nat) : 4 + (4 * n + 1) = 4 * (n + 1) + 1 := by lib_nat

/-- The copy loop: z goes reversed to register 2, a counter of its length to register 3. -/
theorem dup_run : forall (l : List Bool) (x : Nat -> List Bool), x 13 = l ->
    Exists fun y => Runs padP (4 * l.length + 1) 0 x 7 y /\ y 13 = [] /\ y 2 = revApp l (x 2) /\
      y 3 = tr l.length ++ x 3 /\
      (forall i, Nat.beq i 13 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> y i = x i)
  | [], x, hx => by
    refine Exists.intro x (And.intro ?_ (And.intro hx (And.intro rfl (And.intro rfl (fun _ _ _ _ => rfl)))))
    show (run padP 0 (exec (Cfg.mk 0 x) (nthI padP 0))).pc = 7 /\
      forall i, (run padP 0 (exec (Cfg.mk 0 x) (nthI padP 0))).regs i = x i
    show (popTo (Cfg.mk 0 x) 13 7 1 4 (x 13)).pc = 7 /\ forall i, (popTo (Cfg.mk 0 x) 13 7 1 4 (x 13)).regs i = x i
    rw [hx]
    exact And.intro rfl (fun _ => rfl)
  | b :: l, x, hx => by
    let x1 := upd x 13 l
    let x2 := upd x1 2 (b :: x1 2)
    let x3 := upd x2 3 (true :: x2 3)
    have h1 : x3 13 = l := (upd_other _ 3 13 _ rfl).trans ((upd_other _ 2 13 _ rfl).trans (upd_same x 13 l))
    have h2 : x3 2 = b :: x 2 := (upd_other _ 3 2 _ rfl).trans ((upd_same x1 2 _).trans
      (congrArg (b :: ·) (upd_other x 13 2 l rfl)))
    have h3 : x3 3 = true :: x 3 := (upd_same x2 3 _).trans (congrArg (true :: ·)
      ((upd_other _ 2 3 _ rfl).trans (upd_other x 13 3 l rfl)))
    have hO : forall i, Nat.beq i 13 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> x3 i = x i :=
      fun i a2 a3 a4 => (upd_other _ 3 i _ a4).trans ((upd_other _ 2 i _ a3).trans (upd_other x 13 i l a2))
    have R1 : Runs padP 4 0 x 0 x3 := by
      cases b with
      | false =>
        have e1 : step padP (Cfg.mk 0 x) = Cfg.mk 1 x1 := by
          show popTo (Cfg.mk 0 x) 13 7 1 4 (x 13) = _
          rw [hx]
          rfl
        rw [show (4 : Nat) = 1 + 3 from rfl]
        refine And.intro ?_ (fun i => ?_)
        · show (run padP 3 (step padP (Cfg.mk 0 x))).pc = 0
          rw [e1]
          rfl
        · show (run padP 3 (step padP (Cfg.mk 0 x))).regs i = x3 i
          rw [e1]
          rfl
      | true =>
        have e1 : step padP (Cfg.mk 0 x) = Cfg.mk 4 x1 := by
          show popTo (Cfg.mk 0 x) 13 7 1 4 (x 13) = _
          rw [hx]
          rfl
        rw [show (4 : Nat) = 1 + 3 from rfl]
        refine And.intro ?_ (fun i => ?_)
        · show (run padP 3 (step padP (Cfg.mk 0 x))).pc = 0
          rw [e1]
          rfl
        · show (run padP 3 (step padP (Cfg.mk 0 x))).regs i = x3 i
          rw [e1]
          rfl
    have ⟨y, R2, y13, y2, y3, yO⟩ := dup_run l x3 h1
    refine Exists.intro y (And.intro ?_ (And.intro y13 (And.intro ?_ (And.intro ?_ ?_))))
    · have R := runs_seq padP 4 _ 0 0 7 x x3 y R1 R2
      rw [e_dup] at R
      exact R
    · rw [y2, h2]
      rfl
    · rw [y3, h3, Found.Pnp253.tr_snoc]
      rfl
    · exact fun i a2 a3 a4 => (yO i a2 a3 a4).trans (hO i a2 a3 a4)

theorem frag_dbl8 : Frag padP 8 (dbl 3 4 5) := fun i ins h =>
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

theorem frag_mv19 : Frag padP 19 (move 2 16) := fun i ins h =>
  match i, h with
  | 0, h => by cases h; rfl
  | 1, h => by cases h; rfl
  | 2, h => by cases h; rfl
  | 3, h => by cases h; rfl
  | 4, h => by cases h; rfl
  | _ + 5, h => by cases h

theorem frag_mv25 : Frag padP 25 (move 4 16) := fun i ins h =>
  match i, h with
  | 0, h => by cases h; rfl
  | 1, h => by cases h; rfl
  | 2, h => by cases h; rfl
  | 3, h => by cases h; rfl
  | 4, h => by cases h; rfl
  | _ + 5, h => by cases h

theorem push_run (o r : Nat) (b : Bool) (x : Nat -> List Bool) (h : nthI padP o = some (.push r b)) :
    Runs padP 1 o x (o + 1) (upd x r (b :: x r)) := by
  show (exec (Cfg.mk o x) (nthI padP o)).pc = o + 1 /\ forall i, (exec (Cfg.mk o x) (nthI padP o)).regs i = _
  rw [h]
  exact And.intro rfl (fun _ => rfl)

theorem e_pad (n P S : Nat) (hS : S <= 10 * (P * 1) + 4 * n + 1) :
    (4 * n + 1) + 1 + S + (3 * n + 1) + 1 + (3 * (P * 1) + 1) <= 13 * P + 11 * n + 6 := by
  have e : (4 * n + 1) + 1 + (10 * (P * 1) + 4 * n + 1) + (3 * n + 1) + 1 + (3 * (P * 1) + 1) = 13 * P + 11 * n + 6 := by
    lib_nat
  rw [<- e]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left hS _) _) _) _

/-- The padding stage: z |-> 1^(2^|z|) 0 z within 13 * 2^|z| + 11 |z| + 6 steps. -/
theorem pad_runs (z : List Bool) : Exists fun N => Exists fun y =>
    N <= 13 * pow2 z.length + 11 * z.length + 6 /\ Runs padP N 0 (inpR z) padP.length y /\
      y 16 = tr (pow2 z.length * 1) ++ false :: z := by
  have i13 : inpR z 13 = z := Found.Pnp59.inpR_13 z
  have ⟨y1, R1, _, y12, y13, y1O⟩ := dup_run z (inpR z) i13
  have q : forall i, Nat.beq i 13 = false -> inpR z i = [] := fun i h => Found.Owf137.inp_other z i h
  -- register 4 := 1
  have R2 := push_run 7 4 true y1 rfl
  let y2 := upd y1 4 (true :: y1 4)
  have y24 : y2 4 = tr 1 := by
    show upd y1 4 (true :: y1 4) 4 = true :: []
    rw [upd_same, y1O 4 rfl rfl rfl, q 4 rfl]
  have y25 : y2 5 = [] := (upd_other y1 4 5 _ rfl).trans ((y1O 5 rfl rfl rfl).trans (q 5 rfl))
  have y23 : y2 3 = tr z.length := by
    rw [show y2 3 = y1 3 from upd_other y1 4 3 _ rfl, y13, q 3 rfl, Found.Owf125.app_nil']
  -- doubling at offset 8
  have ⟨R3, y34, _, y3O⟩ := Found.Pnp276.dbl_runO 3 4 5 padP 8 frag_dbl8 rfl rfl rfl rfl rfl rfl
    (tr z.length) y2 1 y23 y24 y25
  let y3 := iter 3 (fo 4 5) (tr z.length) y2
  have y32 : y3 2 = revApp z [] := by
    show iter 3 (fo 4 5) (tr z.length) y2 2 = _
    rw [y3O 2 rfl rfl rfl, show y2 2 = y1 2 from upd_other y1 4 2 _ rfl, y12, q 2 rfl]
  have y316 : y3 16 = [] := by
    show iter 3 (fo 4 5) (tr z.length) y2 16 = _
    rw [y3O 16 rfl rfl rfl, show y2 16 = y1 16 from upd_other y1 4 16 _ rfl, y1O 16 rfl rfl rfl, q 16 rfl]
  rw [tr_len] at y34
  -- MOVE 2 16
  have ⟨y4, R4, y416, _, y4O⟩ := Found.Owf148.mvR padP 19 2 16 frag_mv19 rfl (revApp z []) y3 y32 y316
  rw [Found.Owf125.rev_rev] at y416
  have y44 : y4 4 = tr (pow2 z.length * 1) := (y4O 4 rfl rfl).trans y34
  -- PUSH 16 false
  have R5 := push_run 24 16 false y4 rfl
  let y5 := upd y4 16 (false :: y4 16)
  have y516 : y5 16 = false :: z := by
    show upd y4 16 (false :: y4 16) 16 = _
    rw [upd_same, y416]
  have y54 : y5 4 = tr (pow2 z.length * 1) := (upd_other y4 16 4 _ rfl).trans y44
  -- MOVE 4 16
  have mv := frag_move_run padP 25 4 16 frag_mv25 rfl (y5 4) (y5 16) y5 rfl rfl
  let n6 := 3 * (y5 4).length + 1
  let y6 := (run padP n6 (Cfg.mk 25 y5)).regs
  have R6 : Runs padP n6 25 y5 30 y6 := And.intro mv.1 (fun _ => rfl)
  have y616 : y6 16 = tr (pow2 z.length * 1) ++ false :: z := by
    show (run padP n6 (Cfg.mk 25 y5)).regs 16 = _
    rw [mv.2.2.1, y54, y516, revApp_tr]
  have R := runs_seq padP _ _ 0 24 30 (inpR z) y4 y6
    (runs_seq padP _ _ 0 19 24 (inpR z) y3 y4
      (runs_seq padP _ _ 0 8 19 (inpR z) y2 y3 (runs_seq padP _ _ 0 7 8 (inpR z) y1 y2 R1 R2) R3) R4)
    (runs_seq padP _ _ 24 25 30 y4 y5 y6 R5 R6)
  refine Exists.intro _ (Exists.intro y6 (And.intro ?_ (And.intro R y616)))
  have hS := Found.Pnp275.dbl_steps 3 4 5 rfl rfl rfl rfl (tr z.length) y2 1 y24 y25
  rw [tr_len] at hS
  have hl : (revApp z []).length = z.length := Found.Owf147.len_revApp_nil z
  show (4 * z.length + 1) + 1 + steps 3 (nbo 4 5) (fo 4 5) (tr z.length) y2 + (3 * (revApp z []).length + 1) +
      (1 + (3 * (y5 4).length + 1)) <= _
  rw [hl, y54, tr_len, <- Nat.add_assoc]
  exact e_pad z.length (pow2 z.length) _ hS

theorem pad_res (z : List Bool) (t : Nat) (ht : 13 * pow2 z.length + 11 * z.length + 6 <= t) :
    resRM padP t z = some (tr (pow2 z.length) ++ false :: z) := by
  have ⟨N, y, hN, R, hy⟩ := pad_runs z
  rw [Found.Owf125.res_of_runs padP N t z y R (Nat.le_trans hN ht), hy, Nat.mul_one]

end Found.Pnp277

#print axioms Found.Pnp277.padP_len
#print axioms Found.Pnp277.e_dup
#print axioms Found.Pnp277.dup_run
#print axioms Found.Pnp277.frag_dbl8
#print axioms Found.Pnp277.frag_mv19
#print axioms Found.Pnp277.frag_mv25
#print axioms Found.Pnp277.push_run
#print axioms Found.Pnp277.e_pad
#print axioms Found.Pnp277.pad_runs
#print axioms Found.Pnp277.pad_res
