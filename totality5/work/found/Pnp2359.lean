/-
  T330 piece 2359. found/Pnp2359 -- the end check of a register pass: is the replayed counter at the end of the
  program? (cell 3, step (S0')).

  endP xA xR (115 instructions): fetch_pre (Pnp2347) at the counter, READI (Pnp2345); an instruction there (push, pop
  or jump) means the counter is not at the end and leads to the reject jump xR; the end mark of the program code
  leads to MVALL 21 -> 20 (put the code back), CLR 27 and the jump xA. nth_some: pc < |p| gives an instruction.
  end_ok: at pc = |p| the run reaches xA with the invariant at counter 0 and the same stack, every register outside
  20--34 kept. end_no: at pc < |p| the run reaches xR. Both within 16 |encP p| + 21 steps.
    * endP, nth_some, bnd_ok, end_ok, bnd_no, end_no.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2358
import lib.Semi

namespace Found.Pnp2359

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len)
open Found.Pnp238 (encI encP)
open Found.Pnp650 (len_app)
open Found.Pnp2342 (cat skN skN_le frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2345 (readP read_push read_pop read_jmp read_end jmp_after)
open Found.Pnp2346 (rt)
open Found.Pnp2347 (preP fetch_pre frag_pre runs_N mvall_after)
open Found.Pnp2349 (clr_after frag1)
open Found.Pnp2352 (enc_mid enc_end nth_end rev_rev)
open Found.Pnp2353 (Inv Keep len_rev len_cat out_of)

def endP (xA xR : Nat) : List Ins :=
  preP ++ ((readP 62 62 62 55 62).map (shift 52) ++ ((mvallP 21 20).map (shift 107) ++ [.pop 27 113 112 112, .jmp xA, .jmp xR]))

theorem nth_some : forall (p : List Ins) (pc : Nat), pc < p.length -> Exists fun i => nthI p pc = some i
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | i :: _, 0, _ => Exists.intro i rfl
  | _ :: p, pc + 1, h => nth_some p pc (Nat.lt_of_succ_lt_succ h)


theorem bnd_ok (P S C : Nat) (hS : S <= 3 * C + 2 * P + 1) (hP : P <= C) :
    7 * P + 2 + S + 5 + (3 * (C + 1 + 1) + 1) + (P + 1) + 1 <= 16 * (C + 2) + 21 := by
  have b2 : S <= 3 * C + 2 * C + 1 := Nat.le_trans hS (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hP) _) 1)
  have a1 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hP) 2) b2) 5) (3 * (C + 1 + 1) + 1)) (Nat.add_le_add_right hP 1)) 1
  refine Nat.le_trans a1 ?_
  have e : 16 * (C + 2) + 21 = (7 * C + 2 + (3 * C + 2 * C + 1) + 5 + (3 * (C + 1 + 1) + 1) + (C + 1) + 1) + 36 := by
    lib_nat
  rw [e]
  exact Nat.le_add_right _ _

set_option maxRecDepth 8000 in
theorem end_ok (prog : List Ins) (o xA xR : Nat) (hf : Frag prog o (endP xA xR)) (p : List Ins) (pc r : Nat)
    (hpc : pc = p.length) (s : List Bool) (x : Nat -> List Bool) (hI : Inv p pc [] s r x) :
    Exists fun N => Exists fun y => N <= 16 * (encP p).length + 21 /\ Runs prog N o x (o + xA) y /\
      Inv p 0 [] s r y /\ Keep x y := by
  have h20 : x 20 = cat p ++ [true, true] := hI.h20.trans (enc_end p)
  have h27 : x 27 = tr p.length := by rw [hI.h27, hpc]
  have s1 := fetch_pre prog o (frag_pre prog o _ _ hf) p _ x h27 hI.h28 hI.h29 h20
  have hfr : Frag prog (o + 52) (readP 62 62 62 55 62) := frag_mid prog o preP (readP 62 62 62 55 62) _ hf
  cases read_end prog (o + 52) 62 62 62 55 62 hfr []
    (upd (upd (upd (upd (upd x 20 [true, true]) 21 (revApp (cat p) (x 21))) 27 (tr p.length)) 28 []) 29 []) rfl with
  | intro y1 hy1 =>
  have s2 := runs_seq _ _ _ _ _ _ _ _ _ s1 hy1.1
  have st1 : forall i, Nat.beq i 20 = false -> Nat.beq i 21 = false ->
      y1 i = upd (upd (upd (upd (upd x 20 [true, true]) 21 (revApp (cat p) (x 21))) 27 (tr p.length)) 28 []) 29 [] i :=
    hy1.2.2.2
  have hfm : Frag prog (o + 107) (mvallP 21 20) :=
    frag_mid prog o (preP ++ (readP 62 62 62 55 62).map (shift 52)) (mvallP 21 20) _ hf
  have s3 := mvall_after prog _ o x _ _ s2 21 20 hfm rfl
  have s4 := clr_after prog _ o x _ _ s3 27 (frag1 prog (o + 112) _ (hf 112 _ rfl))
  have s5 := jmp_after prog _ o x _ _ s4 (o + xA) (hf 113 _ rfl)
  have q21 : y1 21 = true :: true :: revApp (cat p) [] := by
    rw [hy1.2.2.1]
    show true :: true :: revApp (cat p) (x 21) = _
    rw [hI.h21]
  have q20 : y1 20 = [] := hy1.2.1
  have g : forall j, Nat.beq j 20 = false -> Nat.beq j 21 = false -> Nat.beq j 27 = false ->
      Nat.beq j 28 = false -> Nat.beq j 29 = false -> y1 j = x j := by
    intro j a20 a21 a27 a28 a29
    rw [st1 j a20 a21]
    unfold upd
    rw [a20, a21, a27, a28, a29]
    rfl
  refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s5 (And.intro ?_ ?_))))
  · rw [q21]
    show 7 * p.length + 2 + skN p + 5 + (3 * ((revApp (cat p) []).length + 1 + 1) + 1) + ((y1 27).length + 1) + 1 <= _
    rw [len_rev, st1 27 rfl rfl, enc_end p, len_app]
    show 7 * p.length + 2 + skN p + 5 + (3 * ((cat p).length + 0 + 1 + 1) + 1) + ((tr p.length).length + 1) + 1 <=
      16 * ((cat p).length + 2) + 21
    rw [Nat.add_zero, tr_len]
    exact bnd_ok p.length (skN p) (cat p).length (skN_le p) (len_cat p)
  · refine Found.Pnp2353.Inv.mk ?_ rfl ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show revApp (y1 21) (y1 20) = encP p
      rw [q21, q20]
      show revApp (revApp (cat p) []) [true, true] = encP p
      rw [rev_rev]
      exact (enc_end p).symm
    · exact (g 22 rfl rfl rfl rfl rfl).trans hI.h22
    · exact (g 23 rfl rfl rfl rfl rfl).trans hI.h23
    · exact (g 24 rfl rfl rfl rfl rfl).trans hI.h24
    · exact (g 25 rfl rfl rfl rfl rfl).trans hI.h25
    · exact (g 26 rfl rfl rfl rfl rfl).trans hI.h26
    · show y1 28 = []
      rw [st1 28 rfl rfl]
      rfl
    · show y1 29 = []
      rw [st1 29 rfl rfl]
      rfl
    · exact (g 30 rfl rfl rfl rfl rfl).trans hI.h30
    · exact (g 31 rfl rfl rfl rfl rfl).trans hI.h31
    · exact (g 32 rfl rfl rfl rfl rfl).trans hI.h32
    · exact (g 33 rfl rfl rfl rfl rfl).trans hI.h33
    · exact (g 34 rfl rfl rfl rfl rfl).trans hI.h34
  · intro i hi'
    have a := out_of i hi'
    show upd (upd (upd y1 21 []) 20 (revApp (y1 21) (y1 20))) 27 [] i = x i
    unfold upd
    rw [a.a20, a.a21, a.a27]
    exact g i a.a20 a.a21 a.a27 a.a28 a.a29


theorem bnd_no (P S C E K R : Nat) (hS : S <= 3 * C + 2 * P + 1) (hP : P <= C) (hR : R <= 4 * E + 17) :
    7 * P + 2 + S + R + 1 <= 16 * (C + (E + K)) + 21 := by
  have b2 : S <= 3 * C + 2 * C + 1 := Nat.le_trans hS (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hP) _) 1)
  have a1 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hP) 2) b2) hR) 1
  refine Nat.le_trans a1 ?_
  have e : 16 * (C + (E + K)) + 21 = (7 * C + 2 + (3 * C + 2 * C + 1) + (4 * E + 17) + 1) + (4 * C + 12 * E + 16 * K) := by
    lib_nat
  rw [e]
  exact Nat.le_add_right _ _

set_option maxRecDepth 8000 in
theorem end_no (prog : List Ins) (o xA xR : Nat) (hf : Frag prog o (endP xA xR)) (p : List Ins) (pc r : Nat)
    (hpc : pc < p.length) (s : List Bool) (x : Nat -> List Bool) (hI : Inv p pc [] s r x) :
    Exists fun N => Exists fun y => N <= 16 * (encP p).length + 21 /\ Runs prog N o x (o + xR) y := by
  cases nth_some p pc hpc with
  | intro i hi =>
  cases enc_mid p pc i hi with
  | intro p1 hp1 =>
  cases hp1 with
  | intro c hc =>
  have h20 : x 20 = cat p1 ++ (encI i ++ c) := hI.h20.trans hc.2
  have h27 : x 27 = tr p1.length := by rw [hI.h27, hc.1]
  have s1 := fetch_pre prog o (frag_pre prog o _ _ hf) p1 _ x h27 hI.h28 hI.h29 h20
  have hfr : Frag prog (o + 52) (readP 62 62 62 55 62) := frag_mid prog o preP (readP 62 62 62 55 62) _ hf
  have hL : (encP p).length = (cat p1).length + ((encI i).length + c.length) := by rw [hc.2, len_app, len_app]
  have fin : forall (R : Nat) (y1 : Nat -> List Bool), R <= 4 * (encI i).length + 17 ->
      Runs prog R (o + 52) (upd (upd (upd (upd (upd x 20 (encI i ++ c)) 21 (revApp (cat p1) (x 21))) 27 (tr p1.length)) 28 []) 29 [])
        (o + 52 + 62) y1 ->
      Exists fun N => Exists fun y => N <= 16 * (encP p).length + 21 /\ Runs prog N o x (o + xR) y := by
    intro R y1 hR h
    have s2 := runs_seq _ _ _ _ _ _ _ _ _ s1 h
    have s3 := jmp_after prog _ o x _ _ s2 (o + xR) (hf 114 _ rfl)
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ s3))
    rw [hL]
    exact bnd_no p1.length (skN p1) (cat p1).length (encI i).length c.length R (skN_le p1) (len_cat p1) hR
  cases i with
  | push r0 b0 =>
    cases read_push prog (o + 52) 62 62 62 55 62 hfr r0 b0 c
      (upd (upd (upd (upd (upd x 20 (encI (.push r0 b0) ++ c)) 21 (revApp (cat p1) (x 21))) 27 (tr p1.length)) 28 []) 29 []) rfl with
    | intro y1 hy1 =>
    refine fin _ y1 ?_ hy1.1
    have q := Found.Pnp2353.len_push r0 b0
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 q) 11) (Nat.add_le_add_left (Nat.le_add_right 11 6) _)
  | pop r0 e0 z0 w0 =>
    cases read_pop prog (o + 52) 62 62 62 55 62 hfr r0 e0 z0 w0 c
      (upd (upd (upd (upd (upd x 20 (encI (.pop r0 e0 z0 w0) ++ c)) 21 (revApp (cat p1) (x 21))) 27 (tr p1.length)) 28 []) 29 []) rfl with
    | intro y1 hy1 =>
    refine fin _ y1 ?_ hy1.1
    rw [Found.Pnp2354.len_pop]
    have e : 4 * (r0 + e0 + z0 + w0 + 6) + 17 = (4 * (r0 + e0 + z0 + w0) + 17) + 24 := by lib_nat
    rw [e]
    exact Nat.le_add_right _ _
  | jmp l =>
    cases read_jmp prog (o + 52) 62 62 62 55 62 hfr l c
      (upd (upd (upd (upd (upd x 20 (encI (.jmp l) ++ c)) 21 (revApp (cat p1) (x 21))) 27 (tr p1.length)) 28 []) 29 []) rfl with
    | intro y1 hy1 =>
    refine fin _ y1 ?_ hy1.1
    rw [Found.Pnp2355.len_jmp]
    have e : 4 * (l + 3) + 17 = (4 * l + 8) + 21 := by lib_nat
    rw [e]
    exact Nat.le_add_right _ _

end Found.Pnp2359
#print axioms Found.Pnp2359.endP
#print axioms Found.Pnp2359.nth_some
#print axioms Found.Pnp2359.bnd_ok
#print axioms Found.Pnp2359.end_ok
#print axioms Found.Pnp2359.bnd_no
#print axioms Found.Pnp2359.end_no
