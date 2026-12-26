/-
  T330 piece 2884. found/Pnp2884 -- cell 3, step C2b-3e-9: one word of a block pair.
  pairP is the program for one pair of table blocks, with the left block in register 0, the right block in 1, the
  copied left block written to 2 and the sums to 3 (registers 4-8 are scratch, empty between words):
    0: copy a word of register 0 into 4 and 5 (Pnp2877); 9: jmp 11; 10: jmp 64 (end of block);
    11: move a word of register 1 into 6; 18: add 4 and 6 into 7 (Pnp2872); 40: move 7 into 8;
    45: write 8 back as a word onto 3; 54: write 5 back as a word onto 2; 63: jmp 0.
  A table word is encW of its bits, most significant first; word_step runs one word in wstep w steps from 0 back to
  0: the left word goes unchanged onto 2, the sum word onto 3, scratch is empty again, and registers above 8 are
  unchanged.
    * pairP, wstep, beq_lt, len_addBits, word_step.
  CIC dependence: none.
-/
import found.Pnp2880
import found.Pnp2881
import found.Pnp2883
namespace Found.Pnp2884
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp move)
open Found.Pnp21 (Frag)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp)
open Found.Pnp2882 (shiftL mv_run)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI revApp_twice len_revApp)
open Found.Pnp2876 (encW wmvP)
open Found.Pnp2877 (wcpP)
open Found.Pnp2878 (wencP)
open Found.Pnp2872 (addBits addP)
open Found.Pnp2880 (wmv_run wcp_run wenc_run)
open Found.Pnp2881 (add_run)

def pairP : List Ins :=
  shiftL 0 (wcpP 0 4 5) ++ ([.jmp 11, .jmp 64] ++ (shiftL 11 (wmvP 1 6) ++ (shiftL 18 (addP 4 6 7) ++
    (shiftL 40 (move 7 8) ++ (shiftL 45 (wencP 8 3) ++ (shiftL 54 (wencP 5 2) ++ [.jmp 0]))))))

def wstep (w : Nat) : Nat :=
  (5 * w + 2) + 1 + (4 * w + 2) + (4 * w + 1) + (3 * w + 1) + (2 + (4 * w + 1)) + (2 + (4 * w + 1)) + 1

theorem beq_lt : forall (i k : Nat), k < i -> Nat.beq i k = false
  | 0, _, h => nomatch h
  | _ + 1, 0, _ => rfl
  | i + 1, k + 1, h => beq_lt i k (Nat.lt_of_succ_lt_succ h)

theorem len_addBits : forall (c : Bool) (a b : List Bool), (addBits c a b).length = a.length
  | _, [], _ => rfl
  | c, x :: as, [] => congrArg Nat.succ (len_addBits (c && x) as [])
  | c, x :: as, y :: bs => congrArg Nat.succ (len_addBits ((x && y) || (c && xor x y)) as bs)

theorem fW : Frag pairP 0 (wcpP 0 4 5) := fragAt_head 0 _ _
theorem fM : Frag pairP 11 (wmvP 1 6) :=
  (fragAt_skip _ _ _ 11 _ (fragAt_skip [.jmp 11, .jmp 64] _ 0 11 _ (fragAt_head 11 (wmvP 1 6) _)) : FragAt pairP 11 11 _)
theorem fA : Frag pairP 18 (addP 4 6 7) :=
  (fragAt_skip _ _ _ 18 _ (fragAt_skip [.jmp 11, .jmp 64] _ _ 18 _ (fragAt_skip (shiftL 11 (wmvP 1 6)) _ 0 18 _
    (fragAt_head 18 (addP 4 6 7) _))) : FragAt pairP 18 18 _)
theorem fV : Frag pairP 40 (move 7 8) :=
  (fragAt_skip _ _ _ 40 _ (fragAt_skip [.jmp 11, .jmp 64] _ _ 40 _ (fragAt_skip (shiftL 11 (wmvP 1 6)) _ _ 40 _
    (fragAt_skip (shiftL 18 (addP 4 6 7)) _ 0 40 _ (fragAt_head 40 (move 7 8) _)))) : FragAt pairP 40 40 _)
theorem fE1 : Frag pairP 45 (wencP 8 3) :=
  (fragAt_skip _ _ _ 45 _ (fragAt_skip [.jmp 11, .jmp 64] _ _ 45 _ (fragAt_skip (shiftL 11 (wmvP 1 6)) _ _ 45 _
    (fragAt_skip (shiftL 18 (addP 4 6 7)) _ _ 45 _ (fragAt_skip (shiftL 40 (move 7 8)) _ 0 45 _
    (fragAt_head 45 (wencP 8 3) _))))) : FragAt pairP 45 45 _)
theorem fE2 : Frag pairP 54 (wencP 5 2) :=
  (fragAt_skip _ _ _ 54 _ (fragAt_skip [.jmp 11, .jmp 64] _ _ 54 _ (fragAt_skip (shiftL 11 (wmvP 1 6)) _ _ 54 _
    (fragAt_skip (shiftL 18 (addP 4 6 7)) _ _ 54 _ (fragAt_skip (shiftL 40 (move 7 8)) _ _ 54 _
    (fragAt_skip (shiftL 45 (wencP 8 3)) _ 0 54 _ (fragAt_head 54 (wencP 5 2) _)))))) : FragAt pairP 54 54 _)

/-- **One word of a block pair.** -/
theorem word_step (la lb ra rb : List Bool) (x : Nat -> List Bool) (hl : la.length = lb.length)
    (h0 : x 0 = encW la ++ ra) (h1 : x 1 = encW lb ++ rb) (h4 : x 4 = []) (h5 : x 5 = []) (h6 : x 6 = [])
    (h7 : x 7 = []) (h8 : x 8 = []) :
    Exists fun y : Nat -> List Bool => RunsI pairP (wstep la.length) 0 x 0 y /\ y 0 = ra /\ y 1 = rb /\
      y 2 = encW la ++ x 2 /\
      y 3 = encW (revApp (addBits false (revApp la []) (revApp lb [])) []) ++ x 3 /\
      y 4 = [] /\ y 5 = [] /\ y 6 = [] /\ y 7 = [] /\ y 8 = [] /\ (forall i, 8 < i -> y i = x i) := by
  -- stage 1: copy the left word into 4 and 5
  have ⟨y1, r1, a10, a14, a15, o1⟩ := wcp_run 0 4 5 rfl rfl rfl la ra [] [] x h0 h4 h5
  have s1 : RunsI pairP (5 * la.length + 2) 0 x 9 y1 := runsI_fragI pairP 0 _ fW _ 0 9 x y1 r1
  have sj1 : RunsI pairP 1 9 y1 11 y1 := run1I_jmp pairP 9 11 rfl y1
  -- stage 2: move the right word into 6
  have b11 : y1 1 = encW lb ++ rb := (o1 1 rfl rfl rfl).trans h1
  have b16 : y1 6 = [] := (o1 6 rfl rfl rfl).trans h6
  have ⟨y2, r2, a21, a26, o2⟩ := wmv_run 1 6 rfl lb rb [] y1 b11 b16
  have s2 : RunsI pairP (4 * lb.length + 2) 11 y1 18 y2 := runsI_fragI pairP 11 _ fM _ 0 7 y1 y2 r2
  rw [← hl] at s2
  -- stage 3: add 4 and 6 into 7
  have b24 : y2 4 = revApp la [] := (o2 4 rfl rfl).trans a14
  have b27 : y2 7 = [] := (o2 7 rfl rfl).trans ((o1 7 rfl rfl rfl).trans h7)
  have eA : (revApp la []).length = la.length := len_revApp la []
  have eB : (revApp lb []).length = lb.length := len_revApp lb []
  have hl3 : (revApp la []).length = (revApp lb []).length := eA.trans (hl.trans eB.symm)
  have ⟨y3, r3, a37, a34, a36, o3⟩ := add_run 4 6 7 rfl rfl rfl (revApp la []) (revApp lb []) false [] y2 hl3 b24 a26 b27
  have s3 : RunsI pairP (4 * (revApp la []).length + 1) 18 y2 40 y3 := runsI_fragI pairP 18 _ fA _ 0 22 y2 y3 r3
  rw [eA] at s3
  -- stage 4: move 7 into 8
  let SUM := addBits false (revApp la []) (revApp lb [])
  have b38 : y3 8 = [] := (o3 8 rfl rfl rfl).trans ((o2 8 rfl rfl).trans ((o1 8 rfl rfl rfl).trans h8))
  have ⟨y4, r4, a47, a48, o4⟩ := mv_run 7 8 rfl (revApp SUM []) [] y3 a37 b38
  have s4 : RunsI pairP (3 * (revApp SUM []).length + 1) 40 y3 45 y4 := runsI_fragI pairP 40 _ fV _ 0 5 y3 y4 r4
  have eS : (revApp SUM []).length = la.length :=
    (len_revApp SUM []).trans ((len_addBits false (revApp la []) (revApp lb [])).trans eA)
  rw [eS] at s4
  -- stage 5: write 8 back onto 3
  have b43 : y4 3 = x 3 := (o4 3 rfl rfl).trans ((o3 3 rfl rfl rfl).trans ((o2 3 rfl rfl).trans (o1 3 rfl rfl rfl)))
  have ⟨y5, r5, a58, a53, o5⟩ := wenc_run 8 3 rfl (revApp (revApp SUM []) []) (x 3) y4 a48 b43
  have s5 : RunsI pairP (2 + (4 * (revApp (revApp SUM []) []).length + 1)) 45 y4 54 y5 :=
    runsI_fragI pairP 45 _ fE1 _ 0 9 y4 y5 r5
  have eT : (revApp (revApp SUM []) []).length = la.length := by rw [revApp_twice]; exact (len_addBits false _ _).trans eA
  rw [eT] at s5
  -- stage 6: write 5 back onto 2
  have b55 : y5 5 = revApp la [] :=
    (o5 5 rfl rfl).trans ((o4 5 rfl rfl).trans ((o3 5 rfl rfl rfl).trans ((o2 5 rfl rfl).trans a15)))
  have b52 : y5 2 = x 2 :=
    (o5 2 rfl rfl).trans ((o4 2 rfl rfl).trans ((o3 2 rfl rfl rfl).trans ((o2 2 rfl rfl).trans (o1 2 rfl rfl rfl))))
  have ⟨y6, r6, a65, a62, o6⟩ := wenc_run 5 2 rfl (revApp la []) (x 2) y5 b55 b52
  have s6 : RunsI pairP (2 + (4 * (revApp la []).length + 1)) 54 y5 63 y6 := runsI_fragI pairP 54 _ fE2 _ 0 9 y5 y6 r6
  rw [eA] at s6
  have sj2 : RunsI pairP 1 63 y6 0 y6 := run1I_jmp pairP 63 0 rfl y6
  have all := runsI_seq _ _ _ 0 63 0 x _ _ (runsI_seq _ _ _ 0 54 63 x _ _ (runsI_seq _ _ _ 0 45 54 x _ _
    (runsI_seq _ _ _ 0 40 45 x _ _ (runsI_seq _ _ _ 0 18 40 x _ _ (runsI_seq _ _ _ 0 11 18 x _ _
    (runsI_seq _ _ _ 0 9 11 x _ _ s1 sj1) s2) s3) s4) s5) s6) sj2
  refine ⟨y6, all, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (o6 0 rfl rfl).trans ((o5 0 rfl rfl).trans ((o4 0 rfl rfl).trans ((o3 0 rfl rfl rfl).trans
      ((o2 0 rfl rfl).trans a10))))
  · exact (o6 1 rfl rfl).trans ((o5 1 rfl rfl).trans ((o4 1 rfl rfl).trans ((o3 1 rfl rfl rfl).trans a21)))
  · rw [a62, revApp_twice]
  · rw [(o6 3 rfl rfl).trans a53, revApp_twice]
  · exact (o6 4 rfl rfl).trans ((o5 4 rfl rfl).trans ((o4 4 rfl rfl).trans a34))
  · exact a65
  · exact (o6 6 rfl rfl).trans ((o5 6 rfl rfl).trans ((o4 6 rfl rfl).trans a36))
  · exact (o6 7 rfl rfl).trans ((o5 7 rfl rfl).trans a47)
  · exact (o6 8 rfl rfl).trans a58
  · intro i hi
    have ⟨j, hj⟩ := Nat.le.dest hi
    rw [Nat.add_comm] at hj
    rw [← hj]
    exact (o6 _ rfl rfl).trans ((o5 _ rfl rfl).trans ((o4 _ rfl rfl).trans ((o3 _ rfl rfl rfl).trans
      ((o2 _ rfl rfl).trans (o1 _ rfl rfl rfl)))))

end Found.Pnp2884

#print axioms Found.Pnp2884.beq_lt
#print axioms Found.Pnp2884.len_addBits
#print axioms Found.Pnp2884.fW
#print axioms Found.Pnp2884.fM
#print axioms Found.Pnp2884.fA
#print axioms Found.Pnp2884.fV
#print axioms Found.Pnp2884.fE1
#print axioms Found.Pnp2884.fE2
#print axioms Found.Pnp2884.word_step
