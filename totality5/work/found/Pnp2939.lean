/-
  T330 piece 2939. found/Pnp2939 -- cell 3, step C3-6a: the output step and three pieces in a row.
  outP (5 instructions) reads register 15 and pushes isNe (register 15) onto register 16, so that outBit of register 16
  (the output convention of DecRMT, Pnp2290) is the answer of the scan (out_run, 3 steps). D3 A B C lays three
  programs one after another (each shifted to its place); d3_run: runs of A, B and C to their ends give a run of D3
  to its end, in the sum of the step counts.
    * outP, out_run, D3, len_D3, frA, frB, frC, d3_run.
  CIC dependence: none.
-/
import found.Pnp2915
import found.Owf4
namespace Found.Pnp2939
set_option autoImplicit false
open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp21 (Frag)
open Found.Pnp2879 (RunsI runsI_seq run1I_pop0 run1I_pop1 run1I_popE run1I_push run1I_jmp)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI)
open Found.Pnp2913 (isNe len_shiftL)
open Found.Owf4 (outBit)

/-- the output step: register 16 gets isNe of register 15 on top. -/
def outP : List Ins := [.pop 15 1 3 3, .push 16 false, .jmp 5, .push 16 true, .jmp 5]

/-- **The output step.** -/
theorem out_run (x : Nat -> List Bool) :
    Exists fun y : Nat -> List Bool => RunsI outP 3 0 x 5 y /\ outBit (y 16) = isNe (x 15) := by
  cases h : x 15 with
  | nil =>
    have s1 := run1I_popE outP 0 15 1 3 3 rfl x h
    have s2 := run1I_push outP 1 16 false rfl x
    have s3 := run1I_jmp outP 2 5 rfl (upd x 16 (false :: x 16))
    refine ⟨_, runsI_seq _ 2 1 0 2 5 x _ _ (runsI_seq _ 1 1 0 1 2 x x _ s1 s2) s3, ?_⟩
    rw [upd_same]; rfl
  | cons b l =>
    cases b with
    | true =>
      have s1 := run1I_pop1 outP 0 15 1 3 3 rfl x l h
      have s2 := run1I_push outP 3 16 true rfl (upd x 15 l)
      have s3 := run1I_jmp outP 4 5 rfl (upd (upd x 15 l) 16 (true :: upd x 15 l 16))
      refine ⟨_, runsI_seq _ 2 1 0 4 5 x _ _ (runsI_seq _ 1 1 0 3 4 x _ _ s1 s2) s3, ?_⟩
      rw [upd_same]; rfl
    | false =>
      have s1 := run1I_pop0 outP 0 15 1 3 3 rfl x l h
      have s2 := run1I_push outP 3 16 true rfl (upd x 15 l)
      have s3 := run1I_jmp outP 4 5 rfl (upd (upd x 15 l) 16 (true :: upd x 15 l 16))
      refine ⟨_, runsI_seq _ 2 1 0 4 5 x _ _ (runsI_seq _ 1 1 0 3 4 x _ _ s1 s2) s3, ?_⟩
      rw [upd_same]; rfl

/-- three programs in a row. -/
def D3 (A B C : List Ins) : List Ins :=
  shiftL 0 A ++ (shiftL A.length B ++ (shiftL (A.length + B.length) C ++ []))

theorem len_app' : forall (a b : List Ins), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add b.length).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_app' a b, Nat.add_right_comm]

theorem len_D3 (A B C : List Ins) : (D3 A B C).length = A.length + B.length + C.length := by
  show (shiftL 0 A ++ (shiftL A.length B ++ (shiftL (A.length + B.length) C ++ []))).length = _
  rw [len_app', len_app', len_app', len_shiftL, len_shiftL, len_shiftL]
  show A.length + (B.length + (C.length + 0)) = _
  rw [Nat.add_zero, Nat.add_assoc]

theorem frA (A B C : List Ins) : Frag (D3 A B C) 0 A := (fragAt_head 0 A _ : FragAt (D3 A B C) 0 0 A)

theorem frB (A B C : List Ins) : Frag (D3 A B C) A.length B := by
  have f := fragAt_skip (shiftL 0 A) _ 0 A.length B (fragAt_head A.length B (shiftL (A.length + B.length) C ++ []))
  rw [len_shiftL, Nat.add_zero] at f
  exact f

theorem frC (A B C : List Ins) : Frag (D3 A B C) (A.length + B.length) C := by
  have f0 := fragAt_head (A.length + B.length) C ([] : List Ins)
  have f1 := fragAt_skip (shiftL A.length B) _ 0 (A.length + B.length) C f0
  have f := fragAt_skip (shiftL 0 A) _ _ (A.length + B.length) C f1
  rw [len_shiftL, len_shiftL, Nat.add_zero] at f
  exact f

/-- **Three runs to the ends of their programs make a run of D3 to its end.** -/
theorem d3_run (A B C : List Ins) (n1 n2 n3 : Nat) (x y z w : Nat -> List Bool)
    (h1 : RunsI A n1 0 x A.length y) (h2 : RunsI B n2 0 y B.length z) (h3 : RunsI C n3 0 z C.length w) :
    RunsI (D3 A B C) (n1 + n2 + n3) 0 x (D3 A B C).length w := by
  have q1 : RunsI (D3 A B C) n1 (0 + 0) x (0 + A.length) y := runsI_fragI _ 0 A (frA A B C) n1 0 _ x y h1
  have q2 : RunsI (D3 A B C) n2 (A.length + 0) y (A.length + B.length) z :=
    runsI_fragI _ A.length B (frB A B C) n2 0 _ y z h2
  have q3 : RunsI (D3 A B C) n3 (A.length + B.length + 0) z (A.length + B.length + C.length) w :=
    runsI_fragI _ _ C (frC A B C) n3 0 _ z w h3
  rw [Nat.zero_add, Nat.zero_add] at q1
  rw [len_D3]
  exact runsI_seq _ _ _ 0 _ _ x z w (runsI_seq _ _ _ 0 A.length _ x y z q1 q2) q3

end Found.Pnp2939

#print axioms Found.Pnp2939.out_run
#print axioms Found.Pnp2939.len_app'
#print axioms Found.Pnp2939.len_D3
#print axioms Found.Pnp2939.frA
#print axioms Found.Pnp2939.frB
#print axioms Found.Pnp2939.frC
#print axioms Found.Pnp2939.d3_run
