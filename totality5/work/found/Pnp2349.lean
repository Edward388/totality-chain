/-
  T330 piece 2349. found/Pnp2349 -- reading a record entry, and the action of the replay verifier on a push
  instruction (cell 3, step (S0')).

  Registers: 30 the record bits, 31 the replayed stack, 32 the index 1^r of the replayed register, 33 and 34 work,
  27 the counter. ENT (2 instructions) pops one entry (false = none, true b = some b) from 30 and leaves by one of
  three exits (ent_cl). PUSH-ACT (28 instructions, entered at the push exit of READI with 22 = false :: 1^r0 and
  26 = [b0]): copy 32 into 33, compare with EQU (Pnp2348), push b0 on 31 when r0 = r, empty 26, 22 and 33, read the
  record entry, add one to the counter and leave by xc. push_act: the end state has 31 = selS (Nat.beq r0 r) b0 s,
  27 = true :: x 27, 30 = w, the work registers empty, 32 kept and every other register kept, within
  3 r0 + 8 r + 14 steps.
    * entP, entX, entS, ent_cl, clr_cl, clr_after, copy_after, ent_after, selS, pushD, pushH, pushA, frag1,
      entX_same, bsel_same, entS_le, push_tail, push_act.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2348
import found.Pnp2339
import lib.Semi

namespace Found.Pnp2349

set_option autoImplicit false

open Found.Pnp20 (Ins upd upd_same upd_other revApp nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp70 (run1_pop_cons run1_pop_nil bsel)
open Found.Pnp23 (tr tr_len)
open Found.Pnp78 (copyP)
open Found.Pnp77 (clr clr_run)
open Found.Pnp2338 (ent)
open Found.Pnp2343 (mvallP)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2344 (runs_pt)
open Found.Pnp2345 (pop_after push_after jmp_after runs0)
open Found.Pnp2346 (memN AllAt memN_false agree rt len_rt copy_cl)
open Found.Pnp2347 (frag_pre runs_N mvall_after)
open Found.Pnp2348 (equP equ_run)

/-! ## ENT -/

def entP (xn x0 x1 xe : Nat) : List Ins := [.pop 30 xe xn 1, .pop 30 xe x0 x1]

def entX (xn x0 x1 : Nat) : Option Bool -> Nat
  | none => xn
  | some false => x0
  | some true => x1

def entS : Option Bool -> Nat
  | none => 1
  | some _ => 2

theorem ent_cl (prog : List Ins) (o xn x0 x1 xe : Nat) (hf : Frag prog o (entP xn x0 x1 xe)) (e : Option Bool)
    (w : List Bool) (x : Nat -> List Bool) (h : x 30 = ent e ++ w) :
    Runs prog (entS e) o x (o + entX xn x0 x1 e) (upd x 30 w) := by
  cases e with
  | none => exact run1_pop_cons prog o 30 (o + xe) (o + xn) (o + 1) (hf 0 _ rfl) x false w h
  | some b =>
    have s0 := run1_pop_cons prog o 30 (o + xe) (o + xn) (o + 1) (hf 0 _ rfl) x true (b :: w) h
    have s1 := run1_pop_cons prog (o + 1) 30 (o + xe) (o + x0) (o + x1) (hf 1 _ rfl) _ b w (upd_same x 30 _)
    have s := runs_seq _ 1 1 _ _ _ _ _ _ s0 s1
    have ag : forall i, upd (upd x 30 (b :: w)) 30 w i = upd x 30 w i :=
      agree _ _ [30] (And.intro rfl trivial) (fun i hi => by
        have m := memN_false i 30 _ hi
        unfold upd
        rw [m.1]
        rfl)
    cases b with
    | false => exact runs_pt prog _ o x _ _ _ s ag
    | true => exact runs_pt prog _ o x _ _ _ s ag

/-! ## closed forms of CLR and COPY as extensions -/

theorem clr_cl (prog : List Ins) (o r : Nat) (hf : Frag prog o (clr r)) (x : Nat -> List Bool) :
    Runs prog ((x r).length + 1) o x (o + 1) (upd x r []) := clr_run prog o r hf (x r) x rfl

theorem clr_after (prog : List Ins) (N o : Nat) (x : Nat -> List Bool) (pc : Nat) (y : Nat -> List Bool)
    (h : Runs prog N o x pc y) (r : Nat) (hf : Frag prog pc (clr r)) :
    Runs prog (N + ((y r).length + 1)) o x (pc + 1) (upd y r []) :=
  runs_seq prog N _ o pc _ x y _ h (clr_cl prog pc r hf y)

theorem copy_after (prog : List Ins) (N o : Nat) (x : Nat -> List Bool) (pc : Nat) (y : Nat -> List Bool)
    (h : Runs prog N o x pc y) (A Q T : Nat) (hf : Frag prog pc (copyP A Q T)) (hAQ : Nat.beq A Q = false)
    (hAT : Nat.beq A T = false) (hQT : Nat.beq Q T = false) :
    Runs prog (N + (4 * (y A).length + 1)) o x (pc + 7)
      (upd (upd (upd y A []) Q (revApp (y A) (y Q))) T (revApp (y A) (y T))) :=
  runs_seq prog N _ o pc _ x y _ h (copy_cl prog pc A Q T hf hAQ hAT hQT y)

theorem ent_after (prog : List Ins) (N o : Nat) (x : Nat -> List Bool) (pc : Nat) (y : Nat -> List Bool)
    (h : Runs prog N o x pc y) (xn x0 x1 xe : Nat) (hf : Frag prog pc (entP xn x0 x1 xe)) (e : Option Bool)
    (w : List Bool) (hy : y 30 = ent e ++ w) :
    Runs prog (N + entS e) o x (pc + entX xn x0 x1 e) (upd y 30 w) :=
  runs_seq prog N _ o pc _ x y _ h (ent_cl prog pc xn x0 x1 xe hf e w y hy)


/-! ## PUSH-ACT -/

def selS : Bool -> Bool -> List Bool -> List Bool
  | true, b, s => b :: s
  | false, _, s => s

def pushD : List Ins :=
  [.pop 26 22 17 19, .push 31 false, .jmp 22, .push 31 true, .jmp 22, .pop 26 22 22 22, .pop 22 23 22 22,
   .pop 33 24 23 23]

def pushH : List Ins := copyP 32 33 34 ++ ((mvallP 34 32).map (shift 7) ++ ((equP 4 9).map (shift 12) ++ pushD))

def pushA (xc xe : Nat) : List Ins :=
  copyP 32 33 34 ++ ((mvallP 34 32).map (shift 7) ++ ((equP 4 9).map (shift 12) ++
    (pushD ++ ((entP 2 2 2 xe).map (shift 24) ++ [.push 27 true, .jmp xc]))))

theorem frag1 (prog : List Ins) (o : Nat) (ins : Ins) (h : nthI prog o = some (shift o ins)) : Frag prog o [ins] :=
  fun i ins' hi =>
    match i, hi with
    | 0, hi => by cases hi; exact h
    | _ + 1, hi => by cases hi

theorem entX_same (a : Nat) : forall e : Option Bool, entX a a a e = a
  | none => rfl
  | some false => rfl
  | some true => rfl

theorem bsel_same (b : Bool) (a : Nat) : bsel b a a = a := by
  cases b with
  | false => rfl
  | true => rfl

theorem entS_le : forall e : Option Bool, entS e <= 2
  | none => Nat.le_succ 1
  | some _ => Nat.le_refl 2

/-- The common tail of PUSH-ACT from offset 22, in property form. -/
theorem push_tail (prog : List Ins) (o xc xe : Nat) (hf : Frag prog o (pushA xc xe)) (N : Nat)
    (x Z : Nat -> List Bool) (h : Runs prog N o x (o + 22) Z) (e : Option Bool) (w : List Bool)
    (hz : Z 30 = ent e ++ w) :
    Runs prog (N + ((Z 22).length + 1) + ((Z 33).length + 1) + entS e + 1 + 1) o x (o + xc)
      (upd (upd (upd (upd Z 22 []) 33 []) 30 w) 27 (true :: Z 27)) := by
  have hf22 : Frag prog (o + 22) (Found.Pnp77.clr 22) := frag1 prog (o + 22) _ (hf 22 _ rfl)
  have hf23 : Frag prog (o + 23) (Found.Pnp77.clr 33) := frag1 prog (o + 23) _ (hf 23 _ rfl)
  have hfe : Frag prog (o + 24) (entP 2 2 2 xe) :=
    frag_mid prog o pushH (entP 2 2 2 xe) _ hf
  have s1 := clr_after prog _ o x _ _ h 22 hf22
  have s2 := clr_after prog _ o x _ _ s1 33 hf23
  have s3 := ent_after prog _ o x _ _ s2 2 2 2 xe hfe e w hz
  rw [entX_same] at s3
  have s4 := push_after prog _ o x _ _ s3 27 true (hf 26 _ rfl)
  exact jmp_after prog _ o x _ _ s4 _ (hf 27 _ rfl)

theorem push_act (prog : List Ins) (o xc xe : Nat) (hf : Frag prog o (pushA xc xe)) (r0 r : Nat) (b0 : Bool)
    (s : List Bool) (e : Option Bool) (w : List Bool) (x : Nat -> List Bool)
    (h22 : x 22 = false :: tr r0) (h26 : x 26 = [b0]) (h32 : x 32 = tr r) (h33 : x 33 = []) (h34 : x 34 = [])
    (h31 : x 31 = s) (h30 : x 30 = ent e ++ w) :
    Exists fun N => Exists fun y => N <= 3 * r0 + 8 * r + 14 /\ Runs prog N o x (o + xc) y /\
      y 31 = selS (Nat.beq r0 r) b0 s /\ y 27 = true :: x 27 /\ y 30 = w /\ y 22 = [] /\ y 26 = [] /\ y 33 = [] /\
      y 34 = [] /\ y 32 = tr r /\
      (forall i, Nat.beq i 22 = false -> Nat.beq i 26 = false -> Nat.beq i 27 = false -> Nat.beq i 30 = false ->
        Nat.beq i 31 = false -> Nat.beq i 32 = false -> Nat.beq i 33 = false -> Nat.beq i 34 = false -> y i = x i) := by
  have hfc : Frag prog o (copyP 32 33 34) := frag_pre prog o _ _ hf
  have hfm : Frag prog (o + 7) (mvallP 34 32) := frag_mid prog o (copyP 32 33 34) (mvallP 34 32) _ hf
  have hfq : Frag prog (o + 12) (equP 4 9) :=
    frag_mid prog o (copyP 32 33 34 ++ (mvallP 34 32).map (shift 7)) (equP 4 9) _ hf
  have s1 := copy_after prog _ o x _ _ (runs0 prog o x) 32 33 34 hfc rfl rfl rfl
  have s2 := mvall_after prog _ o x _ _ s1 34 32 hfm rfl
  have q22 : upd (upd (upd (upd (upd x 32 []) 33 (revApp (x 32) (x 33))) 34 (revApp (x 32) (x 34))) 34 [])
      32 (revApp (revApp (x 32) (x 34)) (upd (upd x 32 []) 33 (revApp (x 32) (x 33)) 32)) 22 = false :: tr r0 := h22
  have q33 : upd (upd (upd (upd (upd x 32 []) 33 (revApp (x 32) (x 33))) 34 (revApp (x 32) (x 34))) 34 [])
      32 (revApp (revApp (x 32) (x 34)) (upd (upd x 32 []) 33 (revApp (x 32) (x 33)) 32)) 33 = tr r := by
    show revApp (x 32) (x 33) = tr r
    rw [h32, h33, rt]
  cases equ_run prog (o + 12) 4 9 hfq r0 r _ q22 q33 with
  | intro N3 hN3 =>
  cases hN3 with
  | intro y3 hy3 =>
  have s3 := runs_seq _ _ _ _ _ _ _ _ _ s2 hy3.2.1
  have k26 : y3 26 = [b0] := (hy3.2.2.2.2 26 rfl rfl).trans h26
  have k31 : y3 31 = s := (hy3.2.2.2.2 31 rfl rfl).trans h31
  have k30 : y3 30 = ent e ++ w := (hy3.2.2.2.2 30 rfl rfl).trans h30
  have k27 : y3 27 = x 27 := hy3.2.2.2.2 27 rfl rfl
  have k34 : y3 34 = [] := hy3.2.2.2.2 34 rfl rfl
  have k32 : y3 32 = tr r := by
    rw [hy3.2.2.2.2 32 rfl rfl]
    show revApp (revApp (x 32) (x 34)) [] = tr r
    rw [h32, h34, rt, rt]
  have len32 : (upd (upd x 32 []) 33 (revApp (x 32) (x 33)) 34).length + 0 = 0 := by
    show (x 34).length + 0 = 0
    rw [h34]
    rfl
  have kept : forall i, Nat.beq i 22 = false -> Nat.beq i 32 = false -> Nat.beq i 33 = false -> Nat.beq i 34 = false ->
      y3 i = x i := by
    intro i a22 a32 a33 a34
    rw [hy3.2.2.2.2 i a22 a33]
    unfold upd
    rw [a32, a33, a34]
    rfl
  have bnd : forall M, M <= 3 -> 0 + (4 * (x 32).length + 1) + (3 * (revApp (x 32) (x 34)).length + 1) + N3 + M +
      ((y3 22).length + 1) + ((y3 33).length + 1) + entS e + 1 + 1 <= 3 * r0 + 8 * r + 14 := by
    intro M hM
    rw [h32, h34, len_rt, tr_len]
    have e1 : 3 * r0 + 8 * r + 14 = 0 + (4 * r + 1) + (3 * r + 1) + (2 * r0 + 3) + 3 + (r0 + 1) + (r + 1) + 2 + 1 + 1 := by
      lib_nat
    rw [e1]
    have p1 := Nat.add_le_add_left hy3.1 (0 + (4 * r + 1) + (3 * r + 1))
    have p2 := Nat.add_le_add p1 hM
    have p3 := Nat.add_le_add p2 (Nat.add_le_add_right hy3.2.2.1 1)
    have p4 := Nat.add_le_add p3 (Nat.add_le_add_right hy3.2.2.2.1 1)
    have p5 := Nat.add_le_add p4 (entS_le e)
    exact Nat.add_le_add_right (Nat.add_le_add_right p5 1) 1
  cases hb : Nat.beq r0 r with
  | true =>
    rw [hb] at s3
    have s4 := pop_after prog _ o x _ _ s3 26 _ _ _ (hf 16 _ rfl) b0 [] k26
    cases b0 with
    | false =>
      have s5 := push_after prog _ o x _ _ s4 31 false (hf 17 _ rfl)
      have s6 := jmp_after prog _ o x _ _ s5 _ (hf 18 _ rfl)
      have t := push_tail prog o xc xe hf _ x _ s6 e w k30
      refine Exists.intro _ (Exists.intro _ (And.intro (bnd 3 (Nat.le_refl 3)) (And.intro (runs_N _ _ _ _ _ _ _ t rfl) ?_)))
      refine And.intro (congrArg (List.cons false) k31) (And.intro (congrArg (List.cons true) k27) (And.intro rfl
        (And.intro rfl (And.intro rfl (And.intro rfl (And.intro k34 (And.intro k32 ?_)))))))
      intro i a22 a26 a27 a30 a31 a32 a33 a34
      unfold upd
      rw [a22, a26, a27, a30, a31, a33]
      exact kept i a22 a32 a33 a34
    | true =>
      have s5 := push_after prog _ o x _ _ s4 31 true (hf 19 _ rfl)
      have s6 := jmp_after prog _ o x _ _ s5 _ (hf 20 _ rfl)
      have t := push_tail prog o xc xe hf _ x _ s6 e w k30
      refine Exists.intro _ (Exists.intro _ (And.intro (bnd 3 (Nat.le_refl 3)) (And.intro (runs_N _ _ _ _ _ _ _ t rfl) ?_)))
      refine And.intro (congrArg (List.cons true) k31) (And.intro (congrArg (List.cons true) k27) (And.intro rfl
        (And.intro rfl (And.intro rfl (And.intro rfl (And.intro k34 (And.intro k32 ?_)))))))
      intro i a22 a26 a27 a30 a31 a32 a33 a34
      unfold upd
      rw [a22, a26, a27, a30, a31, a33]
      exact kept i a22 a32 a33 a34
  | false =>
    rw [hb] at s3
    have s4 := pop_after prog _ o x _ _ s3 26 _ _ _ (hf 21 _ rfl) b0 [] k26
    rw [bsel_same] at s4
    have s4' := s4
    have t := push_tail prog o xc xe hf _ x _ s4' e w k30
    refine Exists.intro _ (Exists.intro _ (And.intro (bnd 1 (Nat.le_succ_of_le (Nat.le_succ 1))) (And.intro (runs_N _ _ _ _ _ _ _ t rfl) ?_)))
    refine And.intro k31 (And.intro (congrArg (List.cons true) k27) (And.intro rfl
      (And.intro rfl (And.intro rfl (And.intro rfl (And.intro k34 (And.intro k32 ?_)))))))
    intro i a22 a26 a27 a30 a31 a32 a33 a34
    unfold upd
    rw [a22, a26, a27, a30, a33]
    exact kept i a22 a32 a33 a34

end Found.Pnp2349
#print axioms Found.Pnp2349.entP
#print axioms Found.Pnp2349.entX
#print axioms Found.Pnp2349.entS
#print axioms Found.Pnp2349.ent_cl
#print axioms Found.Pnp2349.clr_cl
#print axioms Found.Pnp2349.clr_after
#print axioms Found.Pnp2349.copy_after
#print axioms Found.Pnp2349.ent_after
#print axioms Found.Pnp2349.selS
#print axioms Found.Pnp2349.pushD
#print axioms Found.Pnp2349.pushH
#print axioms Found.Pnp2349.pushA
#print axioms Found.Pnp2349.frag1
#print axioms Found.Pnp2349.entX_same
#print axioms Found.Pnp2349.bsel_same
#print axioms Found.Pnp2349.entS_le
#print axioms Found.Pnp2349.push_tail
#print axioms Found.Pnp2349.push_act
