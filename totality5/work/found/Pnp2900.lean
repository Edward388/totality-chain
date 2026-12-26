/-
  T330 piece 2900. found/Pnp2900 -- cell 3, step C2c-4b: the table split pass, forward loop.
  tP takes the table tblM bs on register 9 (Pnp2899). Forward loop (from 1): pop the tag; for a block M make endB on
  registers 1 and 2, split M with splP 9 0 1 2 (Pnp2898), then move the two halves onto register 10 with bmvP
  (Pnp2886), each as a tagged block. tp_blk: one block, from 1 back to 1, register 10 gets
  pushB (hd1 M) (pushB (hd0 M) _). fwd_run: the whole table, from 1 to 92, register 10 gets outF bs _, and
  outF bs (tblM A t) = tblM (revB (msp bs) A) t (outF_eq): the split blocks in reverse block order.
    * tP, fS, fM1, fM2, fM3, pushB, tpN, tp_blk, AllNE, outF, fwdT, fwd_run, revB, outF_eq.
  CIC dependence: none.
-/
import found.Pnp2899
namespace Found.Pnp2900
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (Frag)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_push)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI)
open Found.Pnp2876 (encW endB)
open Found.Pnp2885 (catR rcat)
open Found.Pnp2886 (bmvP bmvN bmv_run)
open Found.Pnp2887 (revAppL rcat_rev)
open Found.Pnp2888 (rcat_eq)
open Found.Pnp2897 (hd0 hd1 msp)
open Found.Pnp2898 (splP NE splN spl_run)
open Found.Pnp2899 (tblM)

def tP : List Ins :=
  [.push 10 false, .pop 9 92 92 2, .push 1 true, .push 1 false, .push 2 true, .push 2 false] ++
  (shiftL 6 (splP 9 0 1 2) ++
  ([.push 10 true, .push 10 false] ++ (shiftL 49 (bmvP 1 0 10) ++
  ([.push 10 true, .push 10 true, .push 10 false] ++ (shiftL 71 (bmvP 2 0 10) ++
  ([.push 10 true, .jmp 1, .push 9 false, .pop 10 117 117 94, .push 9 true, .push 9 false] ++
  (shiftL 96 (bmvP 10 0 9) ++ [.push 9 true, .jmp 93])))))))

theorem fS : Frag tP 6 (splP 9 0 1 2) :=
  (fragAt_skip _ _ 0 6 _ (fragAt_head 6 (splP 9 0 1 2) _) : FragAt tP 6 6 _)
theorem fM1 : Frag tP 49 (bmvP 1 0 10) :=
  (fragAt_skip _ _ _ 49 _ (fragAt_skip _ _ _ 49 _ (fragAt_skip [.push 10 true, .push 10 false] _ 0 49 _
    (fragAt_head 49 (bmvP 1 0 10) _))) : FragAt tP 49 49 _)
theorem fM2 : Frag tP 71 (bmvP 2 0 10) :=
  (fragAt_skip _ _ _ 71 _ (fragAt_skip _ _ _ 71 _ (fragAt_skip [.push 10 true, .push 10 false] _ _ 71 _
    (fragAt_skip _ _ _ 71 _ (fragAt_skip [.push 10 true, .push 10 true, .push 10 false] _ 0 71 _
    (fragAt_head 71 (bmvP 2 0 10) _))))) : FragAt tP 71 71 _)
theorem fM3 : Frag tP 96 (bmvP 10 0 9) :=
  (fragAt_skip _ _ _ 96 _ (fragAt_skip _ _ _ 96 _ (fragAt_skip [.push 10 true, .push 10 false] _ _ 96 _
    (fragAt_skip _ _ _ 96 _ (fragAt_skip [.push 10 true, .push 10 true, .push 10 false] _ _ 96 _
    (fragAt_skip _ _ _ 96 _ (fragAt_skip [.push 10 true, .jmp 1, .push 9 false, .pop 10 117 117 94, .push 9 true,
      .push 9 false] _ 0 96 _ (fragAt_head 96 (bmvP 10 0 9) _))))))) : FragAt tP 96 96 _)

/-- a tagged block in front of t. -/
def pushB (B : List (List Bool)) (t : List Bool) : List Bool := true :: catR B (endB ++ t)

def tpN (M : List (List Bool)) : Nat :=
  1 + 1 + 1 + 1 + 1 + splN M + 1 + 1 + bmvN (revAppL (hd0 M) []) + 1 + 1 + 1 + bmvN (revAppL (hd1 M) []) + 1 + 1

theorem up2 (x : Nat -> List Bool) (r i : Nat) (a b : List Bool) (h : Nat.beq i r = false) :
    upd (upd x r a) r b i = x i := by
  rw [upd_other _ r i _ h]; exact upd_other x r i _ h

/-- **One block of the forward loop.** -/
theorem tp_blk (M : List (List Bool)) (R : List Bool) (x : Nat -> List Bool) (hn : NE M)
    (h9 : x 9 = true :: catR M (endB ++ R)) (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = []) :
    Exists fun y : Nat -> List Bool => RunsI tP (tpN M) 1 x 1 y /\ y 9 = R /\ y 0 = [] /\ y 1 = [] /\ y 2 = [] /\
      y 10 = pushB (hd1 M) (pushB (hd0 M) (x 10)) /\ (forall i, 10 < i -> y i = x i) := by
  have q1 := run1I_pop1 tP 1 9 92 92 2 rfl x (catR M (endB ++ R)) h9
  let xa := upd x 9 (catR M (endB ++ R))
  have q2 := run1I_push tP 2 1 true rfl xa
  let xb := upd xa 1 (true :: xa 1)
  have q3 := run1I_push tP 3 1 false rfl xb
  let xc := upd xb 1 (false :: xb 1)
  have q4 := run1I_push tP 4 2 true rfl xc
  let xd := upd xc 2 (true :: xc 2)
  have q5 := run1I_push tP 5 2 false rfl xd
  let xe := upd xd 2 (false :: xd 2)
  have eo : forall i, Nat.beq i 9 = false -> Nat.beq i 1 = false -> Nat.beq i 2 = false -> xe i = x i :=
    fun i i9 i1 i2 => by
      show upd (upd xc 2 _) 2 _ i = _
      rw [up2 xc 2 i _ _ i2]
      show upd (upd xa 1 _) 1 _ i = _
      rw [up2 xa 1 i _ _ i1]
      exact upd_other x 9 i _ i9
  have e9 : xe 9 = catR M (endB ++ R) := by
    show upd (upd xc 2 _) 2 _ 9 = _
    rw [up2 xc 2 9 _ _ rfl]
    show upd (upd xa 1 _) 1 _ 9 = _
    rw [up2 xa 1 9 _ _ rfl]
    exact upd_same x 9 _
  have e1 : xe 1 = endB := by
    show upd (upd xc 2 _) 2 _ 1 = _
    rw [up2 xc 2 1 _ _ rfl]
    show upd xb 1 _ 1 = _
    rw [upd_same]
    show false :: upd xa 1 (true :: xa 1) 1 = _
    rw [upd_same]
    show false :: true :: upd x 9 _ 1 = _
    rw [upd_other _ 9 1 _ rfl, h1]; rfl
  have e2 : xe 2 = endB := by
    show upd xd 2 _ 2 = _
    rw [upd_same]
    show false :: upd xc 2 (true :: xc 2) 2 = _
    rw [upd_same]
    show false :: true :: upd (upd xa 1 _) 1 _ 2 = _
    rw [up2 xa 1 2 _ _ rfl]
    show false :: true :: upd x 9 _ 2 = _
    rw [upd_other _ 9 2 _ rfl, h2]; rfl
  have ⟨yS, q6r, s9, s0, s1, s2, so⟩ := spl_run 9 0 1 2 rfl rfl rfl rfl rfl rfl M R xe hn e9 ((eo 0 rfl rfl rfl).trans h0)
  have q6 : RunsI tP (splN M) 6 xe 47 yS := runsI_fragI tP 6 _ fS _ 0 41 xe yS q6r
  have q7 := run1I_push tP 47 10 true rfl yS
  let xf := upd yS 10 (true :: yS 10)
  have q8 := run1I_push tP 48 10 false rfl xf
  let xg := upd xf 10 (false :: xf 10)
  have go : forall i, Nat.beq i 10 = false -> xg i = yS i := fun i hi => up2 yS 10 i _ _ hi
  have s10 : yS 10 = x 10 := (so 10 rfl rfl rfl rfl).trans (eo 10 rfl rfl rfl)
  have g10 : xg 10 = endB ++ x 10 := by
    show upd xf 10 _ 10 = _
    rw [upd_same]
    show false :: upd yS 10 (true :: yS 10) 10 = _
    rw [upd_same, s10]; rfl
  have g1 : xg 1 = catR (revAppL (hd0 M) []) (endB ++ []) := by
    rw [go 1 rfl, s1, e1, rcat_eq]; rfl
  have ⟨yA, q9r, a1, a0, a10, ao⟩ := bmv_run 1 0 10 rfl rfl rfl (revAppL (hd0 M) []) [] xg g1 ((go 0 rfl).trans s0)
  have q9 : RunsI tP (bmvN (revAppL (hd0 M) [])) 49 xg 68 yA := runsI_fragI tP 49 _ fM1 _ 0 19 xg yA q9r
  have q10 := run1I_push tP 68 10 true rfl yA
  let xh := upd yA 10 (true :: yA 10)
  have q11 := run1I_push tP 69 10 true rfl xh
  let xi := upd xh 10 (true :: xh 10)
  have q12 := run1I_push tP 70 10 false rfl xi
  let xj := upd xi 10 (false :: xi 10)
  have jo : forall i, Nat.beq i 10 = false -> xj i = yA i := fun i hi => by
    show upd (upd xh 10 _) 10 _ i = _
    rw [up2 xh 10 i _ _ hi]
    exact upd_other yA 10 i _ hi
  have j10 : xj 10 = endB ++ pushB (hd0 M) (x 10) := by
    show upd xi 10 _ 10 = _
    rw [upd_same]
    show false :: upd xh 10 (true :: xh 10) 10 = _
    rw [upd_same]
    show false :: true :: upd yA 10 (true :: yA 10) 10 = _
    rw [upd_same, a10, g10, rcat_rev]
    rfl
  have j2 : xj 2 = catR (revAppL (hd1 M) []) (endB ++ []) := by
    rw [jo 2 rfl, ao 2 rfl rfl rfl, go 2 rfl, s2, e2, rcat_eq]; rfl
  have ⟨yB, q13r, b2, b0, b10, bo⟩ := bmv_run 2 0 10 rfl rfl rfl (revAppL (hd1 M) []) [] xj j2 ((jo 0 rfl).trans a0)
  have q13 : RunsI tP (bmvN (revAppL (hd1 M) [])) 71 xj 90 yB := runsI_fragI tP 71 _ fM2 _ 0 19 xj yB q13r
  have q14 := run1I_push tP 90 10 true rfl yB
  let xk := upd yB 10 (true :: yB 10)
  have q15 := run1I_jmp tP 91 1 rfl xk
  have all := runsI_seq _ _ _ 1 91 1 x xk xk (runsI_seq _ _ _ 1 90 91 x yB xk (runsI_seq _ _ _ 1 71 90 x xj yB
    (runsI_seq _ _ _ 1 70 71 x xi xj (runsI_seq _ _ _ 1 69 70 x xh xi (runsI_seq _ _ _ 1 68 69 x yA xh
    (runsI_seq _ _ _ 1 49 68 x xg yA (runsI_seq _ _ _ 1 48 49 x xf xg (runsI_seq _ _ _ 1 47 48 x yS xf
    (runsI_seq _ _ _ 1 6 47 x xe yS (runsI_seq _ _ _ 1 5 6 x xd xe (runsI_seq _ _ _ 1 4 5 x xc xd
    (runsI_seq _ _ _ 1 3 4 x xb xc (runsI_seq _ _ _ 1 2 3 x xa xb q1 q2) q3) q4) q5) q6) q7) q8) q9) q10) q11) q12) q13)
    q14) q15
  have ko : forall i, Nat.beq i 10 = false -> xk i = yB i := fun i hi => upd_other yB 10 i _ hi
  refine ⟨xk, all, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ko 9 rfl, bo 9 rfl rfl rfl, jo 9 rfl, ao 9 rfl rfl rfl, go 9 rfl, s9]
  · rw [ko 0 rfl, b0]
  · rw [ko 1 rfl, bo 1 rfl rfl rfl, jo 1 rfl, a1]
  · rw [ko 2 rfl, b2]
  · show upd yB 10 _ 10 = _
    rw [upd_same, b10, j10, rcat_rev]
    rfl
  · intro i hi
    have ⟨j, hj⟩ := Nat.le.dest hi
    rw [Nat.add_comm] at hj
    rw [← hj]
    rw [ko _ rfl, bo _ rfl rfl rfl, jo _ rfl, ao _ rfl rfl rfl, go _ rfl, so _ rfl rfl rfl rfl, eo _ rfl rfl rfl]

/-- every block has non-empty masks. -/
def AllNE : List (List (List Bool)) -> Prop
  | [] => True
  | M :: bs => NE M /\ AllNE bs

def outF : List (List (List Bool)) -> List Bool -> List Bool
  | [], t => t
  | M :: bs, t => outF bs (pushB (hd1 M) (pushB (hd0 M) t))

def fwdT : List (List (List Bool)) -> Nat
  | [] => 1
  | M :: bs => tpN M + fwdT bs

/-- **The forward loop over the whole table.** -/
theorem fwd_run : forall (bs : List (List (List Bool))) (R : List Bool) (x : Nat -> List Bool), AllNE bs ->
    x 9 = tblM bs R -> x 0 = [] -> x 1 = [] -> x 2 = [] ->
    Exists fun y : Nat -> List Bool => RunsI tP (fwdT bs) 1 x 92 y /\ y 9 = R /\ y 0 = [] /\ y 1 = [] /\ y 2 = [] /\
      y 10 = outF bs (x 10) /\ (forall i, 10 < i -> y i = x i)
  | [], R, x, _, h9, h0, h1, h2 => by
    have q := run1I_pop0 tP 1 9 92 92 2 rfl x R h9
    refine ⟨_, q, upd_same x 9 R, (upd_other x 9 0 R rfl).trans h0, (upd_other x 9 1 R rfl).trans h1,
      (upd_other x 9 2 R rfl).trans h2, upd_other x 9 10 R rfl, fun i hi => ?_⟩
    have ⟨j, hj⟩ := Nat.le.dest hi
    rw [Nat.add_comm] at hj
    rw [← hj]
    exact upd_other x 9 _ R rfl
  | M :: bs, R, x, hn, h9, h0, h1, h2 => by
    have ⟨y1, q1, a9, a0, a1, a2, a10, ao⟩ := tp_blk M (tblM bs R) x hn.1 h9 h0 h1 h2
    have ⟨y, q, b9, b0, b1, b2, b10, bo⟩ := fwd_run bs R y1 hn.2 a9 a0 a1 a2
    refine ⟨y, runsI_seq _ _ _ 1 1 92 x y1 y q1 q, b9, b0, b1, b2, ?_, fun i hi => (bo i hi).trans (ao i hi)⟩
    rw [b10, a10]
    rfl

/-- reverse a list of blocks onto another. -/
def revB : List (List (List Bool)) -> List (List (List Bool)) -> List (List (List Bool))
  | [], A => A
  | B :: bs, A => revB bs (B :: A)

/-- **The forward loop writes the split blocks in reverse block order.** -/
theorem outF_eq : forall (bs A : List (List (List Bool))) (t : List Bool), outF bs (tblM A t) = tblM (revB (msp bs) A) t
  | [], _, _ => rfl
  | M :: bs, A, t => outF_eq bs (hd1 M :: hd0 M :: A) t

end Found.Pnp2900

#print axioms Found.Pnp2900.fS
#print axioms Found.Pnp2900.fM1
#print axioms Found.Pnp2900.fM2
#print axioms Found.Pnp2900.fM3
#print axioms Found.Pnp2900.up2
#print axioms Found.Pnp2900.tp_blk
#print axioms Found.Pnp2900.fwd_run
#print axioms Found.Pnp2900.outF_eq
