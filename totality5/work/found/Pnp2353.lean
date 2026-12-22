/-
  T330 piece 2353. found/Pnp2353 -- one round of the replay verifier, and the round on a push instruction (cell 3,
  step (S0')).

  rndP xL xR (216 instructions) places the fragments: fetch_pre (Pnp2347) at 0, READI (Pnp2345) at 52, PUSH-ACT
  (Pnp2349) at 107, POP-ACT (Pnp2350) at 135, SETPC 23, 24, 25 (Pnp2351) at 167, 178, 189, ENT (end of program) at
  200, MVALL 21 -> 20 (put the program code back) at 202, then jmp to 207 + xL (next round) at 207 and jmps to
  207 + xR (reject) at 208--212, and at 213--215 the record entry of a jump step (jT) followed by a jump to
  SETPC 23. Inv p pc w s r x is the round invariant: 20 = encP p, 27 = 1^pc, 30 = the remaining record bits w,
  31 = the replayed stack s, 32 = 1^r, all work registers empty. round_push: on a push instruction at pc and a
  record entry e, one round reaches 207 + xL with the invariant at pc + 1, the rest of the record, the stack
  stkStep r (push) s e, every register outside 20--34 kept, within 16 |encP p| + 8 r + 40 steps.
    * B1, B2, B3, B4, B5, B6, B7, B8, B9, jT, rndP, Inv, regs, Keep, rev_app, rev_unC, len_rev, len_enc_pos, len_cat,
      len_push, rnd_bnd, Out, out_of, round_push.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2352
import lib.Semi

namespace Found.Pnp2353

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len)
open Found.Pnp238 (unC encI encP app_assoc')
open Found.Pnp650 (len_app)
open Found.Pnp2300 (nextPc stkStep)
open Found.Pnp2338 (ent)
open Found.Pnp2342 (cat skN skN_le frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2345 (readP read_push jmp_after)
open Found.Pnp2346 (memN memN_false rt app_nil')
open Found.Pnp2347 (preP fetch_pre frag_pre runs_N mvall_after)
open Found.Pnp2349 (pushA push_act entP selS)
open Found.Pnp2350 (popA)
open Found.Pnp2351 (setP)
open Found.Pnp2352 (push_spec enc_mid rev_rev)

def B1 : List Ins := readP 55 83 161 148 156
def B2 : List Ins := pushA 95 77
def B3 : List Ins := popA 32 43 54 73 55
def B4 : List Ins := setP 23 41 35
def B5 : List Ins := setP 24 30 24
def B6 : List Ins := setP 25 19 13
def B7 : List Ins := entP 2 2 2 8
def B8 : List Ins := mvallP 21 20
def B9 (xL xR : Nat) : List Ins := [.jmp xL, .jmp xR, .jmp xR, .jmp xR, .jmp xR, .jmp xR]

/-- The record entry of a jump step (offsets 213--215, targets from the round start): read it, then SETPC 23. -/
def jT : List Ins := [.pop 30 208 215 214, .pop 30 208 215 215, .jmp 167]

def rndP (xL xR : Nat) : List Ins :=
  preP ++ (B1.map (shift 52) ++ (B2.map (shift 107) ++ (B3.map (shift 135) ++ (B4.map (shift 167) ++
    (B5.map (shift 178) ++ (B6.map (shift 189) ++ (B7.map (shift 200) ++ (B8.map (shift 202) ++ ((B9 xL xR).map (shift 207) ++ jT)))))))))

structure Inv (p : List Ins) (pc : Nat) (w s : List Bool) (r : Nat) (x : Nat -> List Bool) : Prop where
  h20 : x 20 = encP p
  h21 : x 21 = []
  h22 : x 22 = []
  h23 : x 23 = []
  h24 : x 24 = []
  h25 : x 25 = []
  h26 : x 26 = []
  h27 : x 27 = tr pc
  h28 : x 28 = []
  h29 : x 29 = []
  h30 : x 30 = w
  h31 : x 31 = s
  h32 : x 32 = tr r
  h33 : x 33 = []
  h34 : x 34 = []

def regs : List Nat := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]

def Keep (x y : Nat -> List Bool) : Prop := forall i, memN i regs = false -> y i = x i

theorem rev_app : forall (a b d : List Bool), revApp (a ++ b) d = revApp b (revApp a d)
  | [], _, _ => rfl
  | c :: a, b, d => rev_app a b (c :: d)

theorem rev_unC (r : Nat) : revApp (unC r) [] = false :: tr r := by
  show revApp (tr r ++ [false]) [] = false :: tr r
  rw [rev_app, rt]
  rfl

theorem len_rev : forall (a d : List Bool), (revApp a d).length = a.length + d.length
  | [], d => (Nat.zero_add _).symm
  | c :: a, d => by
    show (revApp a (c :: d)).length = (a.length + 1) + d.length
    rw [len_rev a (c :: d)]
    show a.length + (d.length + 1) = (a.length + 1) + d.length
    lib_nat

theorem len_enc_pos (i : Ins) : 1 <= (encI i).length := by
  cases i with
  | push r b => exact Nat.succ_le_succ (Nat.zero_le _)
  | pop r e z w => exact Nat.succ_le_succ (Nat.zero_le _)
  | jmp l => exact Nat.succ_le_succ (Nat.zero_le _)

theorem len_cat : forall p : List Ins, p.length <= (cat p).length
  | [] => Nat.le_refl 0
  | i :: p => by
    show p.length + 1 <= (encI i ++ cat p).length
    rw [len_app]
    have h := Nat.add_le_add (len_cat p) (len_enc_pos i)
    rw [Nat.add_comm (encI i).length]
    exact h

theorem len_push (r0 : Nat) (b : Bool) : r0 <= (encI (.push r0 b)).length := by
  show r0 <= (false :: false :: ((tr r0 ++ [false]) ++ [b])).length
  show r0 <= ((tr r0 ++ [false]) ++ [b]).length + 1 + 1
  rw [len_app, len_app, tr_len]
  exact Nat.le_add_right r0 4

theorem rnd_bnd (P S C E K R0 R N2 : Nat) (hS : S <= 3 * C + 2 * P + 1) (hP : P <= C) (hR : R0 <= E)
    (hN : N2 <= 3 * R0 + 8 * R + 14) :
    7 * P + 2 + S + (4 * R0 + 11) + N2 + (3 * (E + C) + 1) + 1 <= 16 * (C + (E + K)) + 8 * R + 40 := by
  have a1 : 7 * P + 2 + S + (4 * R0 + 11) + N2 + (3 * (E + C) + 1) + 1 <=
      7 * C + 2 + (3 * C + 2 * C + 1) + (4 * E + 11) + (3 * E + 8 * R + 14) + (3 * (E + C) + 1) + 1 := by
    have b1 := Nat.mul_le_mul_left 7 hP
    have b2 : S <= 3 * C + 2 * C + 1 := Nat.le_trans hS (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hP) _) 1)
    have b3 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 hR) 11
    have b4 : N2 <= 3 * E + 8 * R + 14 :=
      Nat.le_trans hN (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hR) _) 14)
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_right b1 2) b2) b3) b4) _) 1
  refine Nat.le_trans a1 ?_
  have e1 : 16 * (C + (E + K)) + 8 * R + 40 =
      (7 * C + 2 + (3 * C + 2 * C + 1) + (4 * E + 11) + (3 * E + 8 * R + 14) + (3 * (E + C) + 1) + 1) +
      (C + 6 * E + 16 * K + 10) := by lib_nat
  rw [e1]
  exact Nat.le_add_right _ _

structure Out (i : Nat) : Prop where
  a20 : Nat.beq i 20 = false
  a21 : Nat.beq i 21 = false
  a22 : Nat.beq i 22 = false
  a23 : Nat.beq i 23 = false
  a24 : Nat.beq i 24 = false
  a25 : Nat.beq i 25 = false
  a26 : Nat.beq i 26 = false
  a27 : Nat.beq i 27 = false
  a28 : Nat.beq i 28 = false
  a29 : Nat.beq i 29 = false
  a30 : Nat.beq i 30 = false
  a31 : Nat.beq i 31 = false
  a32 : Nat.beq i 32 = false
  a33 : Nat.beq i 33 = false
  a34 : Nat.beq i 34 = false

theorem out_of (i : Nat) (h : memN i regs = false) : Out i := by
  have m0 := memN_false i 20 _ h
  have m1 := memN_false i 21 _ m0.2
  have m2 := memN_false i 22 _ m1.2
  have m3 := memN_false i 23 _ m2.2
  have m4 := memN_false i 24 _ m3.2
  have m5 := memN_false i 25 _ m4.2
  have m6 := memN_false i 26 _ m5.2
  have m7 := memN_false i 27 _ m6.2
  have m8 := memN_false i 28 _ m7.2
  have m9 := memN_false i 29 _ m8.2
  have m10 := memN_false i 30 _ m9.2
  have m11 := memN_false i 31 _ m10.2
  have m12 := memN_false i 32 _ m11.2
  have m13 := memN_false i 33 _ m12.2
  have m14 := memN_false i 34 _ m13.2
  exact Out.mk m0.1 m1.1 m2.1 m3.1 m4.1 m5.1 m6.1 m7.1 m8.1 m9.1 m10.1 m11.1 m12.1 m13.1 m14.1

set_option maxRecDepth 8000 in
theorem round_push (prog : List Ins) (o xL xR : Nat) (hf : Frag prog o (rndP xL xR)) (p : List Ins) (pc r r0 : Nat)
    (b0 : Bool) (hi : nthI p pc = some (.push r0 b0)) (e : Option Bool) (w s : List Bool) (x : Nat -> List Bool)
    (hI : Inv p pc (ent e ++ w) s r x) :
    Exists fun N => Exists fun y => N <= 16 * (encP p).length + 8 * r + 40 /\ Runs prog N o x (o + 207 + xL) y /\
      Inv p (nextPc (nthI p pc) pc e) w (selS (Nat.beq r0 r) b0 s) r y /\ Keep x y /\
      stkStep r (nthI p pc) s e = some (selS (Nat.beq r0 r) b0 s) := by
  cases enc_mid p pc _ hi with
  | intro p1 hp1 =>
  cases hp1 with
  | intro c hc =>
  have h20 : x 20 = cat p1 ++ (encI (.push r0 b0) ++ c) := hI.h20.trans hc.2
  have h27 : x 27 = tr p1.length := by rw [hI.h27, hc.1]
  have s1 := fetch_pre prog o (frag_pre prog o _ _ hf) p1 _ x h27 hI.h28 hI.h29 h20
  have hfr : Frag prog (o + 52) B1 := frag_mid prog o preP B1 _ hf
  cases read_push prog (o + 52) 55 83 161 148 156 hfr r0 b0 c
    (upd (upd (upd (upd (upd x 20 (encI (.push r0 b0) ++ c)) 21 (revApp (cat p1) (x 21))) 27 (tr p1.length)) 28 []) 29 []) rfl with
  | intro y1 hy1 =>
  have s2 := runs_seq _ _ _ _ _ _ _ _ _ s1 hy1.1
  have hfp : Frag prog (o + 107) B2 := frag_mid prog o (preP ++ B1.map (shift 52)) B2 _ hf
  have k22 : y1 22 = false :: tr r0 := by
    rw [hy1.2.2.2.1]
    show revApp (unC r0) (x 22) = _
    rw [hI.h22]
    exact rev_unC r0
  have k26 : y1 26 = [b0] := by
    rw [hy1.2.2.2.2.1]
    show b0 :: x 26 = [b0]
    rw [hI.h26]
  have kk : forall i, Nat.beq i 20 = false -> Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 26 = false ->
      Nat.beq i 27 = false -> Nat.beq i 28 = false -> Nat.beq i 29 = false -> y1 i = x i := by
    intro i a20 a21 a22 a26 a27 a28 a29
    rw [hy1.2.2.2.2.2 i a20 a21 a22 a26]
    unfold upd
    rw [a20, a21, a27, a28, a29]
    rfl
  cases push_act prog (o + 107) 95 77 hfp r0 r b0 s e w y1 k22 k26
    ((kk 32 rfl rfl rfl rfl rfl rfl rfl).trans hI.h32) ((kk 33 rfl rfl rfl rfl rfl rfl rfl).trans hI.h33)
    ((kk 34 rfl rfl rfl rfl rfl rfl rfl).trans hI.h34) ((kk 31 rfl rfl rfl rfl rfl rfl rfl).trans hI.h31)
    ((kk 30 rfl rfl rfl rfl rfl rfl rfl).trans hI.h30) with
  | intro N2 hN2 =>
  cases hN2 with
  | intro y2 hy2 =>
  have s3 := runs_seq _ _ _ _ _ _ _ _ _ s2 hy2.2.1
  have hfm : Frag prog (o + 202) B8 :=
    frag_mid prog o (preP ++ (B1.map (shift 52) ++ (B2.map (shift 107) ++ (B3.map (shift 135) ++ (B4.map (shift 167) ++
      (B5.map (shift 178) ++ (B6.map (shift 189) ++ B7.map (shift 200)))))))) B8 _ hf
  have s4 := mvall_after prog _ o x _ _ s3 21 20 hfm rfl
  have hfj : Frag prog (o + 207) (B9 xL xR) :=
    frag_mid prog o (preP ++ (B1.map (shift 52) ++ (B2.map (shift 107) ++ (B3.map (shift 135) ++ (B4.map (shift 167) ++
      (B5.map (shift 178) ++ (B6.map (shift 189) ++ (B7.map (shift 200) ++ B8.map (shift 202))))))))) (B9 xL xR) jT hf
  have s5 := jmp_after prog _ o x _ _ s4 (o + 207 + xL) (hfj 0 _ rfl)
  have kp2 := hy2.2.2.2.2.2.2.2.2.2.2
  have st1 : forall i, Nat.beq i 20 = false -> Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 26 = false ->
      y1 i = upd (upd (upd (upd (upd x 20 (encI (.push r0 b0) ++ c)) 21 (revApp (cat p1) (x 21))) 27 (tr p1.length)) 28 []) 29 [] i :=
    hy1.2.2.2.2.2
  have q21 : y2 21 = revApp (encI (.push r0 b0)) (revApp (cat p1) []) := by
    rw [kp2 21 rfl rfl rfl rfl rfl rfl rfl rfl, hy1.2.2.1]
    show revApp (encI (.push r0 b0)) (revApp (cat p1) (x 21)) = _
    rw [hI.h21]
  have q20 : y2 20 = c := (kp2 20 rfl rfl rfl rfl rfl rfl rfl rfl).trans hy1.2.1
  have m23 : forall j, Nat.beq j 20 = false -> Nat.beq j 21 = false -> Nat.beq j 22 = false -> Nat.beq j 26 = false ->
      Nat.beq j 27 = false -> Nat.beq j 28 = false -> Nat.beq j 29 = false -> Nat.beq j 30 = false -> Nat.beq j 31 = false ->
      Nat.beq j 32 = false -> Nat.beq j 33 = false -> Nat.beq j 34 = false -> y2 j = x j := by
    intro j a20 a21 a22 a26 a27 a28 a29 a30 a31 a32 a33 a34
    rw [kp2 j a22 a26 a27 a30 a31 a32 a33 a34]
    exact kk j a20 a21 a22 a26 a27 a28 a29
  refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s5 (And.intro ?_ (And.intro ?_ ?_)))))
  · rw [q21, len_rev, len_rev]
    show 7 * p1.length + 2 + skN p1 + (4 * r0 + 11) + N2 + (3 * ((encI (Ins.push r0 b0)).length + ((cat p1).length + 0)) + 1) + 1 <= _
    rw [hc.2, len_app, len_app, Nat.add_zero]
    exact rnd_bnd p1.length (skN p1) (cat p1).length _ c.length r0 r N2 (skN_le p1) (len_cat p1) (len_push r0 b0) hy2.1
  · rw [hi]
    refine Inv.mk ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show revApp (y2 21) (y2 20) = encP p
      rw [q21, q20, rev_rev, rev_rev]
      exact hc.2.symm
    · exact hy2.2.2.2.2.2.1
    · exact (m23 23 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans hI.h23
    · exact (m23 24 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans hI.h24
    · exact (m23 25 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans hI.h25
    · exact hy2.2.2.2.2.2.2.1
    · show y2 27 = true :: tr pc
      rw [hy2.2.2.2.1, st1 27 rfl rfl rfl rfl]
      show true :: tr p1.length = true :: tr pc
      rw [hc.1]
    · show y2 28 = []
      rw [kp2 28 rfl rfl rfl rfl rfl rfl rfl rfl, st1 28 rfl rfl rfl rfl]
      rfl
    · show y2 29 = []
      rw [kp2 29 rfl rfl rfl rfl rfl rfl rfl rfl, st1 29 rfl rfl rfl rfl]
      rfl
    · exact hy2.2.2.2.2.1
    · exact hy2.2.2.1
    · exact hy2.2.2.2.2.2.2.2.2.2.1
    · exact hy2.2.2.2.2.2.2.2.1
    · exact hy2.2.2.2.2.2.2.2.2.1
  · intro i hi'
    have a := out_of i hi'
    show upd (upd y2 21 []) 20 (revApp (y2 21) (y2 20)) i = x i
    unfold upd
    rw [a.a20, a.a21]
    exact m23 i a.a20 a.a21 a.a22 a.a26 a.a27 a.a28 a.a29 a.a30 a.a31 a.a32 a.a33 a.a34
  · rw [hi]
    exact push_spec r r0 b0 s e

end Found.Pnp2353
#print axioms Found.Pnp2353.B1
#print axioms Found.Pnp2353.B2
#print axioms Found.Pnp2353.B3
#print axioms Found.Pnp2353.B4
#print axioms Found.Pnp2353.B5
#print axioms Found.Pnp2353.B6
#print axioms Found.Pnp2353.B7
#print axioms Found.Pnp2353.B8
#print axioms Found.Pnp2353.B9
#print axioms Found.Pnp2353.jT
#print axioms Found.Pnp2353.rndP
#print axioms Found.Pnp2353.Inv
#print axioms Found.Pnp2353.regs
#print axioms Found.Pnp2353.Keep
#print axioms Found.Pnp2353.rev_app
#print axioms Found.Pnp2353.rev_unC
#print axioms Found.Pnp2353.len_rev
#print axioms Found.Pnp2353.len_enc_pos
#print axioms Found.Pnp2353.len_cat
#print axioms Found.Pnp2353.len_push
#print axioms Found.Pnp2353.rnd_bnd
#print axioms Found.Pnp2353.Out
#print axioms Found.Pnp2353.out_of
#print axioms Found.Pnp2353.round_push
