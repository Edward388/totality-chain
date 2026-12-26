/-
  T330 piece 2904. found/Pnp2904 -- cell 3, step C2c-6b: the conversion program and its inner loops.
  After the split passes every block of the table on register 9 holds only empty masks (encW [] = [false, false]); the
  number of them is the leaf value. cvP turns each block into one word of w + 1 bits holding that number: it makes a zero
  counter of the width of the template register 3 (rep W true) on register 1 (zero_cnt: copy the template as zeros onto
  1 through 4 and back, 7 W + 2 steps), then increments the counter (incP 1 2, Pnp2903) for every empty mask until the
  block end (cnt_loop), then writes the counter as a word onto register 10. A reversal loop (from 32) puts the blocks
  back in order on register 9 (next piece).
    * cvP, fI, fE, fP, fV, zA, zB, zero_cnt, emp, incSt, cntN, cnt_loop.
  CIC dependence: none.
-/
import found.Pnp2903
import found.Pnp2902
namespace Found.Pnp2904
set_option autoImplicit false
open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp21 (Frag)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_popE run1I_push)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI)
open Found.Pnp2876 (encW endB)
open Found.Pnp2878 (wencP)
open Found.Pnp2885 (catR)
open Found.Pnp2886 (bmvP)
open Found.Pnp2887 (peekP)
open Found.Pnp2869 (incB aK rep incP)
open Found.Pnp2903 (inc_run incN)
open Found.Pnp2900 (up2)

def cvP : List Ins :=
  [.push 10 true, .push 10 false, .pop 9 32 32 3,
   .pop 3 7 7 4, .push 1 false, .push 4 true, .jmp 3,
   .pop 4 10 10 8, .push 3 true, .jmp 7,
   .pop 9 11 11 11, .pop 9 20 12 20] ++ (shiftL 12 (incP 1 2) ++ ([.jmp 10, .push 10 true, .push 10 false] ++
  (shiftL 22 (wencP 1 10) ++ ([.jmp 2, .push 9 true, .push 9 false] ++ (shiftL 34 (peekP 10) ++
  ([.jmp 39, .jmp 61, .push 9 true, .push 9 false] ++ (shiftL 41 (bmvP 10 0 9) ++ [.jmp 34])))))))

theorem fI : Frag cvP 12 (incP 1 2) := (fragAt_skip _ _ 0 12 _ (fragAt_head 12 (incP 1 2) _) : FragAt cvP 12 12 _)
theorem fE : Frag cvP 22 (wencP 1 10) :=
  (fragAt_skip _ _ _ 22 _ (fragAt_skip _ _ _ 22 _ (fragAt_skip [.jmp 10, .push 10 true, .push 10 false] _ 0 22 _
    (fragAt_head 22 (wencP 1 10) _))) : FragAt cvP 22 22 _)
theorem fP : Frag cvP 34 (peekP 10) :=
  (fragAt_skip _ _ _ 34 _ (fragAt_skip _ _ _ 34 _ (fragAt_skip [.jmp 10, .push 10 true, .push 10 false] _ _ 34 _
    (fragAt_skip _ _ _ 34 _ (fragAt_skip [.jmp 2, .push 9 true, .push 9 false] _ 0 34 _
    (fragAt_head 34 (peekP 10) _))))) : FragAt cvP 34 34 _)
theorem fV : Frag cvP 41 (bmvP 10 0 9) :=
  (fragAt_skip _ _ _ 41 _ (fragAt_skip _ _ _ 41 _ (fragAt_skip [.jmp 10, .push 10 true, .push 10 false] _ _ 41 _
    (fragAt_skip _ _ _ 41 _ (fragAt_skip [.jmp 2, .push 9 true, .push 9 false] _ _ 41 _
    (fragAt_skip _ _ _ 41 _ (fragAt_skip [.jmp 39, .jmp 61, .push 9 true, .push 9 false] _ 0 41 _
    (fragAt_head 41 (bmvP 10 0 9) _))))))) : FragAt cvP 41 41 _)

theorem rep_succ (b : Bool) (k a : Nat) : rep (k + (a + 1)) b = rep ((k + 1) + a) b :=
  congrArg (fun t => rep t b) (Nat.add_right_comm k 1 a ▸ Nat.add_assoc k 1 a ▸ rfl)

/-- copy the template onto 1 (as zeros) and 4; ends at 7. -/
theorem zA : forall (k a b : Nat) (x : Nat -> List Bool), x 3 = rep k true -> x 1 = rep a false -> x 4 = rep b true ->
    Exists fun y : Nat -> List Bool => RunsI cvP (4 * k + 1) 3 x 7 y /\ y 3 = [] /\ y 1 = rep (k + a) false /\
      y 4 = rep (k + b) true /\ (forall i, Nat.beq i 1 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false -> y i = x i)
  | 0, a, b, x, h3, h1, h4 => ⟨x, run1I_popE cvP 3 3 7 7 4 rfl x h3, h3,
      (congrArg (fun t => rep t false) (Nat.zero_add a)).symm ▸ h1 |>.trans rfl,
      ((congrArg (fun t => rep t true) (Nat.zero_add b)).symm ▸ h4 |>.trans rfl), fun _ _ _ _ => rfl⟩
  | k + 1, a, b, x, h3, h1, h4 => by
    have s1 := run1I_pop1 cvP 3 3 7 7 4 rfl x (rep k true) h3
    let x1 := upd x 3 (rep k true)
    have s2 := run1I_push cvP 4 1 false rfl x1
    let x2 := upd x1 1 (false :: x1 1)
    have s3 := run1I_push cvP 5 4 true rfl x2
    let x3 := upd x2 4 (true :: x2 4)
    have s4 := run1I_jmp cvP 6 3 rfl x3
    have c3 : x3 3 = rep k true := by
      show upd x2 4 _ 3 = _
      rw [upd_other _ 4 3 _ rfl]
      show upd x1 1 _ 3 = _
      rw [upd_other _ 1 3 _ rfl]
      exact upd_same x 3 _
    have c1 : x3 1 = rep (a + 1) false := by
      show upd x2 4 _ 1 = _
      rw [upd_other _ 4 1 _ rfl]
      show upd x1 1 _ 1 = _
      rw [upd_same]
      show false :: upd x 3 _ 1 = _
      rw [upd_other _ 3 1 _ rfl, h1]; rfl
    have c4 : x3 4 = rep (b + 1) true := by
      show upd x2 4 _ 4 = _
      rw [upd_same]
      show true :: upd x1 1 _ 4 = _
      rw [upd_other _ 1 4 _ rfl]
      show true :: upd x 3 _ 4 = _
      rw [upd_other _ 3 4 _ rfl, h4]; rfl
    have ⟨y, r, y3, y1, y4, yo⟩ := zA k (a + 1) (b + 1) x3 c3 c1 c4
    have all := runsI_seq _ _ _ 3 3 7 x x3 y (runsI_seq _ _ _ 3 6 3 x x3 x3 (runsI_seq _ _ _ 3 5 6 x x2 x3
      (runsI_seq _ _ _ 3 4 5 x x1 x2 s1 s2) s3) s4) r
    have e : 1 + 1 + 1 + 1 + (4 * k + 1) = 4 * (k + 1) + 1 := by
      rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm (4 * k) 4, ← Nat.add_assoc]
    rw [e] at all
    refine ⟨y, all, y3, ?_, ?_, fun i i1 i3 i4 => ?_⟩
    · rw [y1]; exact rep_succ false k a
    · rw [y4]; exact rep_succ true k b
    · rw [yo i i1 i3 i4]
      show upd x2 4 _ i = _
      rw [upd_other _ 4 i _ i4]
      show upd x1 1 _ i = _
      rw [upd_other _ 1 i _ i1]
      exact upd_other x 3 i _ i3

/-- move 4 back onto 3; ends at 10. -/
theorem zB : forall (k b : Nat) (x : Nat -> List Bool), x 4 = rep k true -> x 3 = rep b true ->
    Exists fun y : Nat -> List Bool => RunsI cvP (3 * k + 1) 7 x 10 y /\ y 4 = [] /\ y 3 = rep (k + b) true /\
      (forall i, Nat.beq i 3 = false -> Nat.beq i 4 = false -> y i = x i)
  | 0, b, x, h4, h3 => ⟨x, run1I_popE cvP 7 4 10 10 8 rfl x h4, h4,
      ((congrArg (fun t => rep t true) (Nat.zero_add b)).symm ▸ h3 |>.trans rfl), fun _ _ _ => rfl⟩
  | k + 1, b, x, h4, h3 => by
    have s1 := run1I_pop1 cvP 7 4 10 10 8 rfl x (rep k true) h4
    let x1 := upd x 4 (rep k true)
    have s2 := run1I_push cvP 8 3 true rfl x1
    let x2 := upd x1 3 (true :: x1 3)
    have s3 := run1I_jmp cvP 9 7 rfl x2
    have c4 : x2 4 = rep k true := by
      show upd x1 3 _ 4 = _
      rw [upd_other _ 3 4 _ rfl]
      exact upd_same x 4 _
    have c3 : x2 3 = rep (b + 1) true := by
      show upd x1 3 _ 3 = _
      rw [upd_same]
      show true :: upd x 4 _ 3 = _
      rw [upd_other _ 4 3 _ rfl, h3]; rfl
    have ⟨y, r, y4, y3, yo⟩ := zB k (b + 1) x2 c4 c3
    have all := runsI_seq _ _ _ 7 7 10 x x2 y (runsI_seq _ _ _ 7 9 7 x x2 x2 (runsI_seq _ _ _ 7 8 9 x x1 x2 s1 s2) s3) r
    have e : 1 + 1 + 1 + (3 * k + 1) = 3 * (k + 1) + 1 := by
      rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm (3 * k) 3, ← Nat.add_assoc]
    rw [e] at all
    refine ⟨y, all, y4, ?_, fun i i3 i4 => ?_⟩
    · rw [y3]; exact rep_succ true k b
    · rw [yo i i3 i4]
      show upd x1 3 _ i = _
      rw [upd_other _ 3 i _ i3]
      exact upd_other x 4 i _ i4

/-- **A zero counter of the template width.** -/
theorem zero_cnt (W : Nat) (x : Nat -> List Bool) (h3 : x 3 = rep W true) (h1 : x 1 = []) (h4 : x 4 = []) :
    Exists fun y : Nat -> List Bool => RunsI cvP ((4 * W + 1) + (3 * W + 1)) 3 x 10 y /\ y 3 = rep W true /\
      y 1 = rep W false /\ y 4 = [] /\
      (forall i, Nat.beq i 1 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false -> y i = x i) := by
  have ⟨y1, r1, a3, a1, a4, ao⟩ := zA W 0 0 x h3 h1 h4
  have ⟨y, r2, b4, b3, bo⟩ := zB W 0 y1 a4 a3
  refine ⟨y, runsI_seq _ _ _ 3 7 10 x y1 y r1 r2, b3, ?_, b4, fun i i1 i3 i4 => (bo i i3 i4).trans (ao i i1 i3 i4)⟩
  rw [bo 1 rfl rfl, a1]
  rfl

/-- n empty masks. -/
def emp : Nat -> List (List Bool)
  | 0 => []
  | n + 1 => [] :: emp n

/-- steps of one increment. -/
def incSt (l : List Bool) : Nat := (3 * aK l + 2) + (3 * aK l + 1)

/-- steps of the mask loop: n increments from c, then the block end. -/
def cntN : Nat -> List Bool -> Nat
  | 0, _ => 2
  | n + 1, c => 1 + 1 + incSt c + 1 + cntN n (incB c)

theorem incN_succ : forall (n : Nat) (c : List Bool), incN n (incB c) = incN (n + 1) c
  | 0, _ => rfl
  | n + 1, c => congrArg incB (incN_succ n c)

/-- **The mask loop: one increment per empty mask, until the block end.** -/
theorem cnt_loop : forall (n : Nat) (c rest : List Bool) (x : Nat -> List Bool),
    x 9 = catR (emp n) (endB ++ rest) -> x 1 = c -> x 2 = [] ->
    Exists fun y : Nat -> List Bool => RunsI cvP (cntN n c) 10 x 20 y /\ y 9 = rest /\ y 1 = incN n c /\ y 2 = [] /\
      (forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 9 = false -> y i = x i)
  | 0, c, rest, x, h9, h1, h2 => by
    have s1 := run1I_pop0 cvP 10 9 11 11 11 rfl x (true :: rest) h9
    have s2 := run1I_pop1 cvP 11 9 20 12 20 rfl _ rest (upd_same x 9 (true :: rest))
    have o : forall i, Nat.beq i 9 = false -> upd (upd x 9 (true :: rest)) 9 rest i = x i := fun i hi => up2 x 9 i _ _ hi
    exact ⟨_, runsI_seq _ 1 1 10 11 20 x _ _ s1 s2, upd_same _ 9 rest, (o 1 rfl).trans h1, (o 2 rfl).trans h2,
      fun i _ _ i9 => o i i9⟩
  | n + 1, c, rest, x, h9, h1, h2 => by
    have s1 := run1I_pop0 cvP 10 9 11 11 11 rfl x (false :: catR (emp n) (endB ++ rest)) h9
    have s2 := run1I_pop0 cvP 11 9 20 12 20 rfl _ (catR (emp n) (endB ++ rest)) (upd_same x 9 _)
    let x2 := upd (upd x 9 (false :: catR (emp n) (endB ++ rest))) 9 (catR (emp n) (endB ++ rest))
    have o2 : forall i, Nat.beq i 9 = false -> x2 i = x i := fun i hi => up2 x 9 i _ _ hi
    have ⟨y1, r1, a1, a2, ao⟩ := inc_run 1 2 rfl c x2 ((o2 1 rfl).trans h1) ((o2 2 rfl).trans h2)
    have s3 : RunsI cvP (incSt c) 12 x2 19 y1 := runsI_fragI cvP 12 _ fI _ 0 7 x2 y1 r1
    have s4 := run1I_jmp cvP 19 10 rfl y1
    have b9 : y1 9 = catR (emp n) (endB ++ rest) := (ao 9 rfl rfl).trans (upd_same _ 9 _)
    have ⟨y, r, c9, c1, c2, co⟩ := cnt_loop n (incB c) rest y1 b9 a1 a2
    have all := runsI_seq _ _ _ 10 10 20 x y1 y (runsI_seq _ _ _ 10 19 10 x y1 y1 (runsI_seq _ _ _ 10 12 19 x x2 y1
      (runsI_seq _ 1 1 10 11 12 x _ _ s1 s2) s3) s4) r
    refine ⟨y, all, c9, ?_, c2, fun i i1 i2 i9 => (co i i1 i2 i9).trans ((ao i i1 i2).trans (o2 i i9))⟩
    rw [c1, incN_succ]

end Found.Pnp2904

#print axioms Found.Pnp2904.fI
#print axioms Found.Pnp2904.fE
#print axioms Found.Pnp2904.fP
#print axioms Found.Pnp2904.fV
#print axioms Found.Pnp2904.rep_succ
#print axioms Found.Pnp2904.zA
#print axioms Found.Pnp2904.zB
#print axioms Found.Pnp2904.zero_cnt
#print axioms Found.Pnp2904.incN_succ
#print axioms Found.Pnp2904.cnt_loop
