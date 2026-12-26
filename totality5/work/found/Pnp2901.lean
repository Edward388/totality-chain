/-
  T330 piece 2901. found/Pnp2901 -- cell 3, step C2c-4c: the table split pass, reversal loop and whole pass.
  From 93 the reversal loop pops each tagged block of register 10 and moves it onto register 9 as a tagged block with
  its words reversed (rev_blk, rev_loop): register 9 gets revOut C _, and revOut C (tblM A R) = tblM (revB (rvB C) A) R
  (revOut_eq). tp_run: the whole pass from 0 to 117 turns tblM bs R on register 9 into tblM (rvB (msp bs)) R, the split
  of every block with every block reversed (Pnp2899), and leaves registers 0, 1, 2, 10 and all above 10 as they were.
    * revN1, rev_blk, revOut, revT, rev_loop, revOut_eq, rvB_revB, revB_twice, tpT, tp_run.
  CIC dependence: none.
-/
import found.Pnp2900
namespace Found.Pnp2901
set_option autoImplicit false
open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_push)
open Found.Pnp2883 (runsI_fragI)
open Found.Pnp2876 (endB)
open Found.Pnp2885 (catR rcat)
open Found.Pnp2886 (bmvN bmv_run)
open Found.Pnp2887 (revAppL)
open Found.Pnp2888 (rcat_eq)
open Found.Pnp2897 (msp)
open Found.Pnp2899 (tblM rvB)
open Found.Pnp2900 (tP fM3 pushB up2 AllNE fwdT fwd_run revB outF_eq)

def revN1 (B : List (List Bool)) : Nat := 1 + 1 + 1 + bmvN B + 1 + 1

/-- **One block of the reversal loop.** -/
theorem rev_blk (B : List (List Bool)) (t : List Bool) (x : Nat -> List Bool) (h10 : x 10 = pushB B t) (h0 : x 0 = []) :
    Exists fun y : Nat -> List Bool => RunsI tP (revN1 B) 93 x 93 y /\ y 10 = t /\ y 0 = [] /\
      y 9 = pushB (revAppL B []) (x 9) /\ (forall i, Nat.beq i 9 = false -> Nat.beq i 10 = false -> y i = x i) := by
  have q1 := run1I_pop1 tP 93 10 117 117 94 rfl x (catR B (endB ++ t)) h10
  let xa := upd x 10 (catR B (endB ++ t))
  have q2 := run1I_push tP 94 9 true rfl xa
  let xb := upd xa 9 (true :: xa 9)
  have q3 := run1I_push tP 95 9 false rfl xb
  let xc := upd xb 9 (false :: xb 9)
  have co : forall i, Nat.beq i 9 = false -> Nat.beq i 10 = false -> xc i = x i := fun i i9 i10 => by
    show upd (upd xa 9 _) 9 _ i = _
    rw [up2 xa 9 i _ _ i9]
    exact upd_other x 10 i _ i10
  have c10 : xc 10 = catR B (endB ++ t) := by
    show upd (upd xa 9 _) 9 _ 10 = _
    rw [up2 xa 9 10 _ _ rfl]
    exact upd_same x 10 _
  have c9 : xc 9 = endB ++ x 9 := by
    show upd xb 9 _ 9 = _
    rw [upd_same]
    show false :: upd xa 9 (true :: xa 9) 9 = _
    rw [upd_same]
    show false :: true :: upd x 10 _ 9 = _
    rw [upd_other _ 10 9 _ rfl]; rfl
  have ⟨yB, q4r, b10, b0, b9, bo⟩ := bmv_run 10 0 9 rfl rfl rfl B t xc c10 ((co 0 rfl rfl).trans h0)
  have q4 : RunsI tP (bmvN B) 96 xc 115 yB := runsI_fragI tP 96 _ fM3 _ 0 19 xc yB q4r
  have q5 := run1I_push tP 115 9 true rfl yB
  let xd := upd yB 9 (true :: yB 9)
  have q6 := run1I_jmp tP 116 93 rfl xd
  have all := runsI_seq _ _ _ 93 116 93 x xd xd (runsI_seq _ _ _ 93 115 116 x yB xd (runsI_seq _ _ _ 93 96 115 x xc yB
    (runsI_seq _ _ _ 93 95 96 x xb xc (runsI_seq _ _ _ 93 94 95 x xa xb q1 q2) q3) q4) q5) q6
  have dO : forall i, Nat.beq i 9 = false -> xd i = yB i := fun i hi => upd_other yB 9 i _ hi
  refine ⟨xd, all, (dO 10 rfl).trans b10, (dO 0 rfl).trans b0, ?_, fun i i9 i10 => ?_⟩
  · show upd yB 9 _ 9 = _
    rw [upd_same, b9, c9, rcat_eq]
    rfl
  · cases h0' : Nat.beq i 0 with
    | false => rw [dO i i9, bo i i10 h0' i9, co i i9 i10]
    | true =>
      have e : i = 0 := Nat.eq_of_beq_eq_true h0'
      rw [e, dO 0 rfl, b0, h0]

def revOut : List (List (List Bool)) -> List Bool -> List Bool
  | [], t => t
  | B :: C, t => revOut C (pushB (revAppL B []) t)

def revT : List (List (List Bool)) -> Nat
  | [] => 1
  | B :: C => revN1 B + revT C

/-- **The reversal loop.** -/
theorem rev_loop : forall (C : List (List (List Bool))) (t : List Bool) (x : Nat -> List Bool),
    x 10 = tblM C t -> x 0 = [] ->
    Exists fun y : Nat -> List Bool => RunsI tP (revT C) 93 x 117 y /\ y 10 = t /\ y 0 = [] /\
      y 9 = revOut C (x 9) /\ (forall i, Nat.beq i 9 = false -> Nat.beq i 10 = false -> y i = x i)
  | [], t, x, h10, h0 => by
    have q := run1I_pop0 tP 93 10 117 117 94 rfl x t h10
    exact ⟨_, q, upd_same x 10 t, (upd_other x 10 0 t rfl).trans h0, upd_other x 10 9 t rfl,
      fun i _ i10 => upd_other x 10 i t i10⟩
  | B :: C, t, x, h10, h0 => by
    have ⟨y1, q1, a10, a0, a9, ao⟩ := rev_blk B (tblM C t) x h10 h0
    have ⟨y, q, b10, b0, b9, bo⟩ := rev_loop C t y1 a10 a0
    refine ⟨y, runsI_seq _ _ _ 93 93 117 x y1 y q1 q, b10, b0, ?_, fun i i9 i10 => (bo i i9 i10).trans (ao i i9 i10)⟩
    rw [b9, a9]
    rfl

theorem revOut_eq : forall (C A : List (List (List Bool))) (R : List Bool), revOut C (tblM A R) = tblM (revB (rvB C) A) R
  | [], _, _ => rfl
  | B :: C, A, R => revOut_eq C (revAppL B [] :: A) R

theorem rvB_revB : forall (X Y : List (List (List Bool))), rvB (revB X Y) = revB (rvB X) (rvB Y)
  | [], _ => rfl
  | B :: X, Y => rvB_revB X (B :: Y)

theorem revB_twice : forall (X Y : List (List (List Bool))), revB (revB X Y) [] = revB Y X
  | [], _ => rfl
  | B :: X, Y => revB_twice X (B :: Y)

def tpT (bs : List (List (List Bool))) : Nat := 1 + fwdT bs + 1 + revT (revB (msp bs) [])

/-- **One whole split pass on the table.** -/
theorem tp_run (bs : List (List (List Bool))) (R : List Bool) (x : Nat -> List Bool) (hn : AllNE bs)
    (h9 : x 9 = tblM bs R) (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = []) :
    Exists fun y : Nat -> List Bool => RunsI tP (tpT bs) 0 x 117 y /\ y 9 = tblM (rvB (msp bs)) R /\
      y 10 = x 10 /\ y 0 = [] /\ y 1 = [] /\ y 2 = [] /\ (forall i, 10 < i -> y i = x i) := by
  have q1 := run1I_push tP 0 10 false rfl x
  let xa := upd x 10 (false :: x 10)
  have ao : forall i, Nat.beq i 10 = false -> xa i = x i := fun i hi => upd_other x 10 i _ hi
  have ⟨y1, q2, b9, b0, b1, b2, b10, bo⟩ := fwd_run bs R xa hn ((ao 9 rfl).trans h9) ((ao 0 rfl).trans h0)
    ((ao 1 rfl).trans h1) ((ao 2 rfl).trans h2)
  have q3 := run1I_push tP 92 9 false rfl y1
  let xc := upd y1 9 (false :: y1 9)
  have c10 : xc 10 = tblM (revB (msp bs) []) (x 10) := by
    show upd y1 9 _ 10 = _
    rw [upd_other _ 9 10 _ rfl, b10]
    show Found.Pnp2900.outF bs (upd x 10 (false :: x 10) 10) = _
    rw [upd_same]
    exact outF_eq bs [] (x 10)
  have ⟨y, q4, d10, d0, d9, dO⟩ := rev_loop (revB (msp bs) []) (x 10) xc c10 ((upd_other y1 9 0 _ rfl).trans b0)
  have all := runsI_seq _ _ _ 0 93 117 x xc y (runsI_seq _ _ _ 0 92 93 x y1 xc (runsI_seq _ _ _ 0 1 92 x xa y1 q1 q2) q3) q4
  have co : forall i, Nat.beq i 9 = false -> xc i = y1 i := fun i hi => upd_other y1 9 i _ hi
  refine ⟨y, all, ?_, d10, d0, ?_, ?_, ?_⟩
  · rw [d9]
    show revOut (revB (msp bs) []) (upd y1 9 (false :: y1 9) 9) = _
    rw [upd_same, b9]
    show revOut (revB (msp bs) []) (tblM [] R) = _
    rw [revOut_eq, rvB_revB, revB_twice]
    rfl
  · rw [dO 1 rfl rfl, co 1 rfl, b1]
  · rw [dO 2 rfl rfl, co 2 rfl, b2]
  · intro i hi
    have ⟨j, hj⟩ := Nat.le.dest hi
    rw [Nat.add_comm] at hj
    rw [← hj]
    rw [dO _ rfl rfl, co _ rfl, bo _ (Nat.le_add_left 11 j), ao _ rfl]

end Found.Pnp2901

#print axioms Found.Pnp2901.rev_blk
#print axioms Found.Pnp2901.rev_loop
#print axioms Found.Pnp2901.revOut_eq
#print axioms Found.Pnp2901.rvB_revB
#print axioms Found.Pnp2901.revB_twice
#print axioms Found.Pnp2901.tp_run
