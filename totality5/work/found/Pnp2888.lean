/-
  T330 piece 2888. found/Pnp2888 -- cell 3, step C2b-3e-13: the pass program and one pair of blocks.
  passP runs one zeta level over a table in register 9 and writes the next table back into 9; register 10 holds the
  new table while it is built, registers 0-8 are those of pairP (Pnp2884) and 4 is also the scratch of the block
  mover (Pnp2886). Layout: 0 mark the bottom of 10; 2 peek at 9 (Pnp2887); 7 mark 0, move a block of 9 into 0 and
  the next block into 1, mark 2 and 3; 51 pairP; 115 mark 10, move 2 and 3 onto 10; 155 jump back to 2; from 156 the
  blocks of 10 are moved back onto 9 (reversal); 185 is the end.
  pair_body: from 2 with two blocks A, B (nonempty words, equal widths) on top of 9 and registers 0-8 empty, the
  run returns to 2 in pairN A B steps with both blocks removed from 9, the block A ++ sumL A B pushed onto 10 in
  reverse word order above a new end mark, registers 0-8 empty again and registers above 10 unchanged.
    * passP, fPk1 ... fB5, rcat_eq, sameL_revApp, pairN, pair_body.
  CIC dependence: none.
-/
import found.Pnp2886
import found.Pnp2887
namespace Found.Pnp2888
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (Frag)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_push)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI)
open Found.Pnp2876 (encW endB)
open Found.Pnp2884 (pairP)
open Found.Pnp2885 (catR rcat sumL SameL blkN block_run)
open Found.Pnp2886 (bmvP bmvN bmv_run)
open Found.Pnp2887 (peekP peek_word peek_end revAppL rcat_rev rcat_app sumL_rev)

def passP : List Ins :=
  [.push 10 true, .push 10 false] ++ (shiftL 2 (peekP 9) ++ ([.jmp 7, .jmp 156] ++ ([.push 0 true, .push 0 false] ++ (shiftL 9 (bmvP 9 4 0) ++ (shiftL 28 (bmvP 9 4 1) ++ ([.push 2 true, .push 2 false, .push 3 true, .push 3 false] ++ (shiftL 51 pairP ++ ([.push 10 true, .push 10 false] ++ (shiftL 117 (bmvP 2 4 10) ++ (shiftL 136 (bmvP 3 4 10) ++ ([.jmp 2] ++ ([.push 9 true, .push 9 false] ++ (shiftL 158 (peekP 10) ++ ([.jmp 163, .jmp 185] ++ ([.push 9 true, .push 9 false] ++ (shiftL 165 (bmvP 10 4 9) ++ ([.jmp 158])))))))))))))))))

theorem fPk1 : Frag passP 2 (peekP 9) :=
  (fragAt_skip ([.push 10 true, .push 10 false]) _ _ 2 _ (fragAt_head 2 (peekP 9) _) : FragAt passP 2 2 _)
theorem fB1 : Frag passP 9 (bmvP 9 4 0) :=
  (fragAt_skip ([.push 10 true, .push 10 false]) _ _ 9 _ (fragAt_skip (shiftL 2 (peekP 9)) _ _ 9 _ (fragAt_skip ([.jmp 7, .jmp 156]) _ _ 9 _ (fragAt_skip ([.push 0 true, .push 0 false]) _ _ 9 _ (fragAt_head 9 (bmvP 9 4 0) _)))) : FragAt passP 9 9 _)
theorem fB2 : Frag passP 28 (bmvP 9 4 1) :=
  (fragAt_skip ([.push 10 true, .push 10 false]) _ _ 28 _ (fragAt_skip (shiftL 2 (peekP 9)) _ _ 28 _ (fragAt_skip ([.jmp 7, .jmp 156]) _ _ 28 _ (fragAt_skip ([.push 0 true, .push 0 false]) _ _ 28 _ (fragAt_skip (shiftL 9 (bmvP 9 4 0)) _ _ 28 _ (fragAt_head 28 (bmvP 9 4 1) _))))) : FragAt passP 28 28 _)
theorem fPr : Frag passP 51 (pairP) :=
  (fragAt_skip ([.push 10 true, .push 10 false]) _ _ 51 _ (fragAt_skip (shiftL 2 (peekP 9)) _ _ 51 _ (fragAt_skip ([.jmp 7, .jmp 156]) _ _ 51 _ (fragAt_skip ([.push 0 true, .push 0 false]) _ _ 51 _ (fragAt_skip (shiftL 9 (bmvP 9 4 0)) _ _ 51 _ (fragAt_skip (shiftL 28 (bmvP 9 4 1)) _ _ 51 _ (fragAt_skip ([.push 2 true, .push 2 false, .push 3 true, .push 3 false]) _ _ 51 _ (fragAt_head 51 (pairP) _))))))) : FragAt passP 51 51 _)
theorem fB3 : Frag passP 117 (bmvP 2 4 10) :=
  (fragAt_skip ([.push 10 true, .push 10 false]) _ _ 117 _ (fragAt_skip (shiftL 2 (peekP 9)) _ _ 117 _ (fragAt_skip ([.jmp 7, .jmp 156]) _ _ 117 _ (fragAt_skip ([.push 0 true, .push 0 false]) _ _ 117 _ (fragAt_skip (shiftL 9 (bmvP 9 4 0)) _ _ 117 _ (fragAt_skip (shiftL 28 (bmvP 9 4 1)) _ _ 117 _ (fragAt_skip ([.push 2 true, .push 2 false, .push 3 true, .push 3 false]) _ _ 117 _ (fragAt_skip (shiftL 51 pairP) _ _ 117 _ (fragAt_skip ([.push 10 true, .push 10 false]) _ _ 117 _ (fragAt_head 117 (bmvP 2 4 10) _))))))))) : FragAt passP 117 117 _)
theorem fB4 : Frag passP 136 (bmvP 3 4 10) :=
  (fragAt_skip ([.push 10 true, .push 10 false]) _ _ 136 _ (fragAt_skip (shiftL 2 (peekP 9)) _ _ 136 _ (fragAt_skip ([.jmp 7, .jmp 156]) _ _ 136 _ (fragAt_skip ([.push 0 true, .push 0 false]) _ _ 136 _ (fragAt_skip (shiftL 9 (bmvP 9 4 0)) _ _ 136 _ (fragAt_skip (shiftL 28 (bmvP 9 4 1)) _ _ 136 _ (fragAt_skip ([.push 2 true, .push 2 false, .push 3 true, .push 3 false]) _ _ 136 _ (fragAt_skip (shiftL 51 pairP) _ _ 136 _ (fragAt_skip ([.push 10 true, .push 10 false]) _ _ 136 _ (fragAt_skip (shiftL 117 (bmvP 2 4 10)) _ _ 136 _ (fragAt_head 136 (bmvP 3 4 10) _)))))))))) : FragAt passP 136 136 _)
theorem fPk2 : Frag passP 158 (peekP 10) :=
  (fragAt_skip ([.push 10 true, .push 10 false]) _ _ 158 _ (fragAt_skip (shiftL 2 (peekP 9)) _ _ 158 _ (fragAt_skip ([.jmp 7, .jmp 156]) _ _ 158 _ (fragAt_skip ([.push 0 true, .push 0 false]) _ _ 158 _ (fragAt_skip (shiftL 9 (bmvP 9 4 0)) _ _ 158 _ (fragAt_skip (shiftL 28 (bmvP 9 4 1)) _ _ 158 _ (fragAt_skip ([.push 2 true, .push 2 false, .push 3 true, .push 3 false]) _ _ 158 _ (fragAt_skip (shiftL 51 pairP) _ _ 158 _ (fragAt_skip ([.push 10 true, .push 10 false]) _ _ 158 _ (fragAt_skip (shiftL 117 (bmvP 2 4 10)) _ _ 158 _ (fragAt_skip (shiftL 136 (bmvP 3 4 10)) _ _ 158 _ (fragAt_skip ([.jmp 2]) _ _ 158 _ (fragAt_skip ([.push 9 true, .push 9 false]) _ _ 158 _ (fragAt_head 158 (peekP 10) _))))))))))))) : FragAt passP 158 158 _)
theorem fB5 : Frag passP 165 (bmvP 10 4 9) :=
  (fragAt_skip ([.push 10 true, .push 10 false]) _ _ 165 _ (fragAt_skip (shiftL 2 (peekP 9)) _ _ 165 _ (fragAt_skip ([.jmp 7, .jmp 156]) _ _ 165 _ (fragAt_skip ([.push 0 true, .push 0 false]) _ _ 165 _ (fragAt_skip (shiftL 9 (bmvP 9 4 0)) _ _ 165 _ (fragAt_skip (shiftL 28 (bmvP 9 4 1)) _ _ 165 _ (fragAt_skip ([.push 2 true, .push 2 false, .push 3 true, .push 3 false]) _ _ 165 _ (fragAt_skip (shiftL 51 pairP) _ _ 165 _ (fragAt_skip ([.push 10 true, .push 10 false]) _ _ 165 _ (fragAt_skip (shiftL 117 (bmvP 2 4 10)) _ _ 165 _ (fragAt_skip (shiftL 136 (bmvP 3 4 10)) _ _ 165 _ (fragAt_skip ([.jmp 2]) _ _ 165 _ (fragAt_skip ([.push 9 true, .push 9 false]) _ _ 165 _ (fragAt_skip (shiftL 158 (peekP 10)) _ _ 165 _ (fragAt_skip ([.jmp 163, .jmp 185]) _ _ 165 _ (fragAt_skip ([.push 9 true, .push 9 false]) _ _ 165 _ (fragAt_head 165 (bmvP 10 4 9) _)))))))))))))))) : FragAt passP 165 165 _)

theorem rcat_gen : forall (A M : List (List Bool)) (acc : List Bool), rcat A (catR M acc) = catR (revAppL A M) acc
  | [], _, _ => rfl
  | a :: A, M, acc => rcat_gen A (a :: M) acc

/-- rcat is catR of the reversed list. -/
theorem rcat_eq (A : List (List Bool)) (acc : List Bool) : rcat A acc = catR (revAppL A []) acc :=
  rcat_gen A [] acc

theorem sameL_revApp : forall (A B M N : List (List Bool)), SameL A B -> SameL M N ->
    SameL (revAppL A M) (revAppL B N)
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, h, _ => nomatch h
  | a :: A, b :: B, M, N, h, hm => sameL_revApp A B (a :: M) (b :: N) h.2 (And.intro h.1 hm)

def pairN (A B : List (List Bool)) : Nat :=
  2 + 1 + 1 + 1 + bmvN A + bmvN B + 1 + 1 + 1 + 1 + blkN (revAppL A []) + 1 + 1 + bmvN A + bmvN (sumL A B) + 1

/-- **One pair of blocks.** -/
theorem pair_body (b : Bool) (l : List Bool) (A' B : List (List Bool)) (restT : List Bool) (x : Nat -> List Bool)
    (hs : SameL ((b :: l) :: A') B)
    (hT : x 9 = catR ((b :: l) :: A') (endB ++ catR B (endB ++ restT)))
    (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) :
    Exists fun y : Nat -> List Bool => RunsI passP (pairN ((b :: l) :: A') B) 2 x 2 y /\ y 9 = restT /\
      y 10 = rcat (((b :: l) :: A') ++ sumL ((b :: l) :: A') B) (endB ++ x 10) /\
      y 0 = [] /\ y 1 = [] /\ y 2 = [] /\ y 3 = [] /\ y 4 = [] /\ y 5 = [] /\ y 6 = [] /\ y 7 = [] /\ y 8 = [] /\
      (forall i, 10 < i -> y i = x i) := by
  -- peek and jump
  have q1 : RunsI passP 2 2 x 5 x := runsI_fragI passP 2 _ fPk1 2 0 3 x x (peek_word 9 _ x hT)
  have q2 := run1I_jmp passP 5 7 rfl x
  -- mark register 0
  have q3 := run1I_push passP 7 0 true rfl x
  let xa := upd x 0 (true :: x 0)
  have q4 := run1I_push passP 8 0 false rfl xa
  let xb := upd xa 0 (false :: xa 0)
  have xb0 : xb 0 = endB ++ [] := by
    show upd xa 0 _ 0 = _
    rw [upd_same]
    show false :: upd x 0 (true :: x 0) 0 = _
    rw [upd_same, h0]; rfl
  have xbo : forall i, Nat.beq i 0 = false -> xb i = x i := fun i hi => by
    show upd xa 0 _ i = x i
    rw [upd_other _ 0 i _ hi]; exact upd_other x 0 i _ hi
  -- move block A of 9 onto 0, block B of 9 onto 1
  let A := (b :: l) :: A'
  have ⟨xc, q5r, c9, c4, c0, co⟩ := bmv_run 9 4 0 rfl rfl rfl A (catR B (endB ++ restT)) xb
    ((xbo 9 rfl).trans hT) ((xbo 4 rfl).trans h4)
  have q5 : RunsI passP (bmvN A) 9 xb 28 xc := runsI_fragI passP 9 _ fB1 _ 0 19 xb xc q5r
  have ⟨xd, q6r, d9, d4, d1, dO⟩ := bmv_run 9 4 1 rfl rfl rfl B restT xc c9 c4
  have q6 : RunsI passP (bmvN B) 28 xc 47 xd := runsI_fragI passP 28 _ fB2 _ 0 19 xc xd q6r
  -- mark registers 2 and 3
  have q7 := run1I_push passP 47 2 true rfl xd
  let xe := upd xd 2 (true :: xd 2)
  have q8 := run1I_push passP 48 2 false rfl xe
  let xf := upd xe 2 (false :: xe 2)
  have q9 := run1I_push passP 49 3 true rfl xf
  let xg := upd xf 3 (true :: xf 3)
  have q10 := run1I_push passP 50 3 false rfl xg
  let xh := upd xg 3 (false :: xg 3)
  have xho : forall i, Nat.beq i 2 = false -> Nat.beq i 3 = false -> xh i = xd i := fun i h2' h3' => by
    show upd xg 3 _ i = _
    rw [upd_other _ 3 i _ h3']
    show upd xf 3 _ i = _
    rw [upd_other _ 3 i _ h3']
    show upd xe 2 _ i = _
    rw [upd_other _ 2 i _ h2']
    exact upd_other xd 2 i _ h2'
  have xd2 : xd 2 = [] := (dO 2 rfl rfl rfl).trans ((co 2 rfl rfl rfl).trans ((xbo 2 rfl).trans h2))
  have xd3 : xd 3 = [] := (dO 3 rfl rfl rfl).trans ((co 3 rfl rfl rfl).trans ((xbo 3 rfl).trans h3))
  have xh2 : xh 2 = endB ++ [] := by
    show upd xg 3 _ 2 = _
    rw [upd_other _ 3 2 _ rfl]
    show upd xf 3 _ 2 = _
    rw [upd_other _ 3 2 _ rfl]
    show upd xe 2 _ 2 = _
    rw [upd_same]
    show false :: upd xd 2 (true :: xd 2) 2 = _
    rw [upd_same, xd2]; rfl
  have xh3 : xh 3 = endB ++ [] := by
    show upd xg 3 _ 3 = _
    rw [upd_same]
    show false :: upd xf 3 (true :: xf 3) 3 = _
    rw [upd_same]
    show false :: true :: upd xe 2 _ 3 = _
    rw [upd_other _ 2 3 _ rfl]
    show false :: true :: upd xd 2 _ 3 = _
    rw [upd_other _ 2 3 _ rfl, xd3]; rfl
  -- pairP on the reversed blocks
  have hsr : SameL (revAppL A []) (revAppL B []) := sameL_revApp A B [] [] hs True.intro
  have xh0 : xh 0 = catR (revAppL A []) (endB ++ []) := by
    rw [xho 0 rfl rfl, dO 0 rfl rfl rfl, c0, xb0, rcat_eq]
  have xh1 : xh 1 = catR (revAppL B []) [] := by
    rw [xho 1 rfl rfl, d1, (co 1 rfl rfl rfl), xbo 1 rfl, h1, rcat_eq]
  have zz : forall k, Nat.beq k 0 = false -> Nat.beq k 1 = false -> Nat.beq k 2 = false -> Nat.beq k 3 = false ->
      Nat.beq k 4 = false -> Nat.beq k 9 = false -> x k = [] -> xh k = [] := fun k k0 k1 k2 k3 k4 k9 hk => by
    rw [xho k k2 k3, dO k k9 k4 k1, co k k9 k4 k0, xbo k k0, hk]
  have xh4 : xh 4 = [] := (xho 4 rfl rfl).trans d4
  have ⟨xi, q11r, i0, i1, i2, i3, i4, i5, i6, i7, i8, io⟩ := block_run (revAppL A []) (revAppL B []) [] [] xh hsr
    xh0 xh1 xh4 (zz 5 rfl rfl rfl rfl rfl rfl h5) (zz 6 rfl rfl rfl rfl rfl rfl h6)
    (zz 7 rfl rfl rfl rfl rfl rfl h7) (zz 8 rfl rfl rfl rfl rfl rfl h8)
  have q11 : RunsI passP (blkN (revAppL A [])) 51 xh 115 xi := runsI_fragI passP 51 _ fPr _ 0 64 xh xi q11r
  -- mark register 10, move 2 and 3 onto 10
  have q12 := run1I_push passP 115 10 true rfl xi
  let xj := upd xi 10 (true :: xi 10)
  have q13 := run1I_push passP 116 10 false rfl xj
  let xk := upd xj 10 (false :: xj 10)
  have xko : forall i, Nat.beq i 10 = false -> xk i = xi i := fun i hi => by
    show upd xj 10 _ i = _
    rw [upd_other _ 10 i _ hi]; exact upd_other xi 10 i _ hi
  have xi10 : xi 10 = x 10 := (io 10 (Nat.lt_succ_of_le (Nat.le_succ 8))).trans
    ((xho 10 rfl rfl).trans ((dO 10 rfl rfl rfl).trans ((co 10 rfl rfl rfl).trans (xbo 10 rfl))))
  have xk10 : xk 10 = endB ++ x 10 := by
    show upd xj 10 _ 10 = _
    rw [upd_same]
    show false :: upd xi 10 (true :: xi 10) 10 = _
    rw [upd_same, xi10]; rfl
  have xk2 : xk 2 = catR A (endB ++ []) := by
    rw [xko 2 rfl, i2, xh2, rcat_rev]
  have ⟨xl, q14r, l2, l4, l10, lo⟩ := bmv_run 2 4 10 rfl rfl rfl A [] xk xk2 ((xko 4 rfl).trans i4)
  have q14 : RunsI passP (bmvN A) 117 xk 136 xl := runsI_fragI passP 117 _ fB3 _ 0 19 xk xl q14r
  have xl3 : xl 3 = catR (sumL A B) (endB ++ []) := by
    rw [lo 3 rfl rfl rfl, xko 3 rfl, i3, xh3, sumL_rev A B hs, rcat_rev]
  have ⟨xm, q15r, m3, m4, m10, mo⟩ := bmv_run 3 4 10 rfl rfl rfl (sumL A B) [] xl xl3 l4
  have q15 : RunsI passP (bmvN (sumL A B)) 136 xl 155 xm := runsI_fragI passP 136 _ fB4 _ 0 19 xl xm q15r
  have q16 := run1I_jmp passP 155 2 rfl xm
  have all := runsI_seq _ _ _ 2 155 2 x xm xm (runsI_seq _ _ _ 2 136 155 x xl xm (runsI_seq _ _ _ 2 117 136 x xk xl
    (runsI_seq _ _ _ 2 116 117 x xj xk (runsI_seq _ _ _ 2 115 116 x xi xj (runsI_seq _ _ _ 2 51 115 x xh xi
    (runsI_seq _ _ _ 2 50 51 x xg xh (runsI_seq _ _ _ 2 49 50 x xf xg (runsI_seq _ _ _ 2 48 49 x xe xf
    (runsI_seq _ _ _ 2 47 48 x xd xe (runsI_seq _ _ _ 2 28 47 x xc xd (runsI_seq _ _ _ 2 9 28 x xb xc
    (runsI_seq _ _ _ 2 8 9 x xa xb (runsI_seq _ _ _ 2 7 8 x x xa (runsI_seq _ _ _ 2 5 7 x x x q1 q2) q3) q4) q5) q6)
    q7) q8) q9) q10) q11) q12) q13) q14) q15) q16
  refine ⟨xm, all, ?_, ?_, ?_, ?_, ?_, ?_, m4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mo 9 rfl rfl rfl, lo 9 rfl rfl rfl, xko 9 rfl, io 9 (Nat.lt_succ_self 8), xho 9 rfl rfl, d9]
  · rw [m10, l10, xk10, rcat_app]
  · rw [mo 0 rfl rfl rfl, lo 0 rfl rfl rfl, xko 0 rfl, i0]
  · rw [mo 1 rfl rfl rfl, lo 1 rfl rfl rfl, xko 1 rfl, i1]
  · rw [mo 2 rfl rfl rfl, l2]
  · exact m3
  · rw [mo 5 rfl rfl rfl, lo 5 rfl rfl rfl, xko 5 rfl, i5]
  · rw [mo 6 rfl rfl rfl, lo 6 rfl rfl rfl, xko 6 rfl, i6]
  · rw [mo 7 rfl rfl rfl, lo 7 rfl rfl rfl, xko 7 rfl, i7]
  · rw [mo 8 rfl rfl rfl, lo 8 rfl rfl rfl, xko 8 rfl, i8]
  · intro i hi
    have ⟨j, hj⟩ := Nat.le.dest hi
    rw [Nat.add_comm] at hj
    rw [← hj]
    rw [mo _ rfl rfl rfl, lo _ rfl rfl rfl, xko _ rfl, io _ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 8)))
      (Nat.le_add_left 11 j)), xho _ rfl rfl, dO _ rfl rfl rfl, co _ rfl rfl rfl, xbo _ rfl]

end Found.Pnp2888

#print axioms Found.Pnp2888.fPk1
#print axioms Found.Pnp2888.fB1
#print axioms Found.Pnp2888.fB2
#print axioms Found.Pnp2888.fPr
#print axioms Found.Pnp2888.fB3
#print axioms Found.Pnp2888.fB4
#print axioms Found.Pnp2888.fPk2
#print axioms Found.Pnp2888.fB5
#print axioms Found.Pnp2888.rcat_gen
#print axioms Found.Pnp2888.rcat_eq
#print axioms Found.Pnp2888.sameL_revApp
#print axioms Found.Pnp2888.pair_body
