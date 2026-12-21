/-
  T330 piece 2345. found/Pnp2345 -- the READI fragment: reading the instruction code on top of the program register
  (cell 3, step (S0'): the replay verifier decodes the instruction at the counter into work registers).

  Registers (fixed): 20 the program code from the counter on, 21 the walked code (reversed), 22 the register field,
  23 the first target (the jump target for jmp), 24 and 25 the other two targets of pop, 26 the push bit.
  READI (55 instructions, exits xp, xo, xj, xh, xe given as offsets) pops the tag bits and copies every field with
  MVU2 (Pnp2343) while moving the code onto 21. read_push, read_pop, read_jmp: with 20 = encI i ++ c the run reaches
  the exit of the kind of i with 20 = c, 21 = revApp (encI i) (x 21), the fields copied (reversed unary) and every
  other register kept, in 4 r + 11, 4 (r + e + z + w) + 17 and 4 l + 8 steps. read_end: on the end mark 1 1 of a
  program code it reaches xh in 5 steps.
    * frag_mvu2, readP, pop_after, push_after, jmp_after, mvu2_after, runs0 (a run extended by one instruction or
      one MVU2, with the register function carried along), read_push, read_pop, read_jmp, read_end.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2344
import lib.Semi

namespace Found.Pnp2345

set_option autoImplicit false

open Found.Pnp20 (Ins upd upd_same upd_other revApp nthI)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp70 (run1_push run1_jmp run1_pop_cons bsel)
open Found.Pnp238 (unC encI)
open Found.Pnp23 (revApp_app)
open Found.Owf140 (app_assoc')
open Found.Pnp2343 (mvu2P)
open Found.Pnp2344 (mvu2_cl)

theorem frag_mvu2 (prog : List Ins) (o C D E : Nat) (h0 : nthI prog o = some (.pop C (o + 6) (o + 4) (o + 1)))
    (h1 : nthI prog (o + 1) = some (.push D true)) (h2 : nthI prog (o + 2) = some (.push E true))
    (h3 : nthI prog (o + 3) = some (.jmp o)) (h4 : nthI prog (o + 4) = some (.push D false))
    (h5 : nthI prog (o + 5) = some (.push E false)) : Frag prog o (mvu2P C D E) := fun i ins h =>
  match i, h with
  | 0, h => by cases h; exact h0
  | 1, h => by cases h; exact h1
  | 2, h => by cases h; exact h2
  | 3, h => by cases h; exact h3
  | 4, h => by cases h; exact h4
  | 5, h => by cases h; exact h5
  | _ + 6, h => by cases h

def readP (xp xo xj xh xe : Nat) : List Ins :=
  [.pop 20 xe 1 43, .push 21 false, .pop 20 xe 3 17, .push 21 false,
   .pop 20 10 8 5, .push 21 true, .push 22 true, .jmp 4, .push 21 false, .push 22 false,
   .pop 20 xe 11 14, .push 21 false, .push 26 false, .jmp xp, .push 21 true, .push 26 true, .jmp xp,
   .push 21 true,
   .pop 20 24 22 19, .push 21 true, .push 22 true, .jmp 18, .push 21 false, .push 22 false,
   .pop 20 30 28 25, .push 21 true, .push 23 true, .jmp 24, .push 21 false, .push 23 false,
   .pop 20 36 34 31, .push 21 true, .push 24 true, .jmp 30, .push 21 false, .push 24 false,
   .pop 20 42 40 37, .push 21 true, .push 25 true, .jmp 36, .push 21 false, .push 25 false,
   .jmp xo,
   .push 21 true,
   .pop 20 xe 45 53, .push 21 false,
   .pop 20 52 50 47, .push 21 true, .push 23 true, .jmp 46, .push 21 false, .push 23 false,
   .jmp xj,
   .push 21 true, .jmp xh]

theorem pop_after (prog : List Ins) (N o : Nat) (x : Nat -> List Bool) (pc : Nat) (y : Nat -> List Bool)
    (h : Runs prog N o x pc y) (r e z w : Nat) (hi : nthI prog pc = some (.pop r e z w)) (b : Bool) (t : List Bool)
    (hy : y r = b :: t) : Runs prog (N + 1) o x (bsel b w z) (upd y r t) :=
  runs_seq prog N 1 o pc _ x y _ h (run1_pop_cons prog pc r e z w hi y b t hy)

theorem push_after (prog : List Ins) (N o : Nat) (x : Nat -> List Bool) (pc : Nat) (y : Nat -> List Bool)
    (h : Runs prog N o x pc y) (D : Nat) (b : Bool) (hi : nthI prog pc = some (.push D b)) :
    Runs prog (N + 1) o x (pc + 1) (upd y D (b :: y D)) :=
  runs_seq prog N 1 o pc _ x y _ h (run1_push prog pc D b hi y)

theorem jmp_after (prog : List Ins) (N o : Nat) (x : Nat -> List Bool) (pc : Nat) (y : Nat -> List Bool)
    (h : Runs prog N o x pc y) (l : Nat) (hi : nthI prog pc = some (.jmp l)) : Runs prog (N + 1) o x l y :=
  runs_seq prog N 1 o pc l x y y h (run1_jmp prog pc l hi y)

theorem mvu2_after (prog : List Ins) (N o : Nat) (x : Nat -> List Bool) (pc : Nat) (y : Nat -> List Bool)
    (h : Runs prog N o x pc y) (C D E : Nat) (hf : Frag prog pc (mvu2P C D E)) (hCD : Nat.beq C D = false)
    (hCE : Nat.beq C E = false) (hDE : Nat.beq D E = false) (n : Nat) (c : List Bool) (hc : y C = unC n ++ c) :
    Runs prog (N + (4 * n + 3)) o x (pc + 6) (upd (upd (upd y C c) D (revApp (unC n) (y D))) E (revApp (unC n) (y E))) :=
  runs_seq prog N _ o pc _ x y _ h (mvu2_cl prog pc C D E hf hCD hCE hDE n c y hc)

theorem runs0 (prog : List Ins) (o : Nat) (x : Nat -> List Bool) : Runs prog 0 o x o x :=
  And.intro rfl (fun _ => rfl)

section
variable (prog : List Ins) (o xp xo xj xh xe : Nat) (hf : Frag prog o (readP xp xo xj xh xe))
include hf

theorem read_push (r : Nat) (b : Bool) (c : List Bool) (x : Nat -> List Bool) (hc : x 20 = encI (.push r b) ++ c) :
    Exists fun y => Runs prog (4 * r + 11) o x (o + xp) y /\ y 20 = c /\ y 21 = revApp (encI (.push r b)) (x 21) /\
      y 22 = revApp (unC r) (x 22) /\ y 26 = b :: x 26 /\
      (forall i, Nat.beq i 20 = false -> Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 26 = false ->
        y i = x i) := by
  have s0 := pop_after prog 0 o x o x (runs0 prog o x) 20 _ _ _ (hf 0 _ rfl) false _ hc
  have s1 := push_after prog _ o x _ _ s0 21 false (hf 1 _ rfl)
  have s2 := pop_after prog _ o x _ _ s1 20 _ _ _ (hf 2 _ rfl) false _ rfl
  have s3 := push_after prog _ o x _ _ s2 21 false (hf 3 _ rfl)
  have s4 := mvu2_after prog _ o x _ _ s3 20 21 22
    (frag_mvu2 prog (o + 4) 20 21 22 (hf 4 _ rfl) (hf 5 _ rfl) (hf 6 _ rfl) (hf 7 _ rfl) (hf 8 _ rfl) (hf 9 _ rfl))
    rfl rfl rfl r (b :: c) (app_assoc' (unC r) [b] c)
  have eD : revApp (encI (.push r b)) (x 21) = b :: revApp (unC r) (false :: false :: x 21) :=
    revApp_app (unC r) [b] (false :: false :: x 21)
  cases b with
  | false =>
    have s5 := pop_after prog _ o x _ _ s4 20 _ _ _ (hf 10 _ rfl) false c rfl
    have s6 := push_after prog _ o x _ _ s5 21 false (hf 11 _ rfl)
    have s7 := push_after prog _ o x _ _ s6 26 false (hf 12 _ rfl)
    have s := jmp_after prog _ o x _ _ s7 _ (hf 13 _ rfl)
    have e : 0 + 1 + 1 + 1 + 1 + (4 * r + 3) + 1 + 1 + 1 + 1 = 4 * r + 11 := by lib_nat
    rw [e] at s
    refine Exists.intro _ (And.intro s (And.intro rfl (And.intro eD.symm (And.intro rfl (And.intro rfl ?_)))))
    intro i h20 h21 h22 h26
    unfold upd
    rw [h20, h21, h22, h26]
    rfl
  | true =>
    have s5 := pop_after prog _ o x _ _ s4 20 _ _ _ (hf 10 _ rfl) true c rfl
    have s6 := push_after prog _ o x _ _ s5 21 true (hf 14 _ rfl)
    have s7 := push_after prog _ o x _ _ s6 26 true (hf 15 _ rfl)
    have s := jmp_after prog _ o x _ _ s7 _ (hf 16 _ rfl)
    have e : 0 + 1 + 1 + 1 + 1 + (4 * r + 3) + 1 + 1 + 1 + 1 = 4 * r + 11 := by lib_nat
    rw [e] at s
    refine Exists.intro _ (And.intro s (And.intro rfl (And.intro eD.symm (And.intro rfl (And.intro rfl ?_)))))
    intro i h20 h21 h22 h26
    unfold upd
    rw [h20, h21, h22, h26]
    rfl


theorem read_pop (r e z w : Nat) (c : List Bool) (x : Nat -> List Bool) (hc : x 20 = encI (.pop r e z w) ++ c) :
    Exists fun y => Runs prog (4 * (r + e + z + w) + 17) o x (o + xo) y /\ y 20 = c /\
      y 21 = revApp (encI (.pop r e z w)) (x 21) /\ y 22 = revApp (unC r) (x 22) /\ y 23 = revApp (unC e) (x 23) /\
      y 24 = revApp (unC z) (x 24) /\ y 25 = revApp (unC w) (x 25) /\
      (forall i, Nat.beq i 20 = false -> Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 23 = false ->
        Nat.beq i 24 = false -> Nat.beq i 25 = false -> y i = x i) := by
  have qa : (unC r ++ (unC e ++ (unC z ++ unC w))) ++ c = unC r ++ (unC e ++ (unC z ++ (unC w ++ c))) := by
    rw [app_assoc', app_assoc', app_assoc']
  have s0 := pop_after prog 0 o x o x (runs0 prog o x) 20 _ _ _ (hf 0 _ rfl) false _ hc
  have s1 := push_after prog _ o x _ _ s0 21 false (hf 1 _ rfl)
  have s2 := pop_after prog _ o x _ _ s1 20 _ _ _ (hf 2 _ rfl) true _ rfl
  have s3 := push_after prog _ o x _ _ s2 21 true (hf 17 _ rfl)
  have s4 := mvu2_after prog _ o x _ _ s3 20 21 22
    (frag_mvu2 prog (o + 18) 20 21 22 (hf 18 _ rfl) (hf 19 _ rfl) (hf 20 _ rfl) (hf 21 _ rfl) (hf 22 _ rfl) (hf 23 _ rfl))
    rfl rfl rfl r _ qa
  have s5 := mvu2_after prog _ o x _ _ s4 20 21 23
    (frag_mvu2 prog (o + 24) 20 21 23 (hf 24 _ rfl) (hf 25 _ rfl) (hf 26 _ rfl) (hf 27 _ rfl) (hf 28 _ rfl) (hf 29 _ rfl))
    rfl rfl rfl e _ rfl
  have s6 := mvu2_after prog _ o x _ _ s5 20 21 24
    (frag_mvu2 prog (o + 30) 20 21 24 (hf 30 _ rfl) (hf 31 _ rfl) (hf 32 _ rfl) (hf 33 _ rfl) (hf 34 _ rfl) (hf 35 _ rfl))
    rfl rfl rfl z _ rfl
  have s7 := mvu2_after prog _ o x _ _ s6 20 21 25
    (frag_mvu2 prog (o + 36) 20 21 25 (hf 36 _ rfl) (hf 37 _ rfl) (hf 38 _ rfl) (hf 39 _ rfl) (hf 40 _ rfl) (hf 41 _ rfl))
    rfl rfl rfl w c rfl
  have s := jmp_after prog _ o x _ _ s7 _ (hf 42 _ rfl)
  have en : 0 + 1 + 1 + 1 + 1 + (4 * r + 3) + (4 * e + 3) + (4 * z + 3) + (4 * w + 3) + 1 = 4 * (r + e + z + w) + 17 := by
    lib_nat
  rw [en] at s
  have eD : revApp (encI (.pop r e z w)) (x 21) =
      revApp (unC w) (revApp (unC z) (revApp (unC e) (revApp (unC r) (true :: false :: x 21)))) := by
    show revApp (unC r ++ (unC e ++ (unC z ++ unC w))) (true :: false :: x 21) = _
    rw [revApp_app, revApp_app, revApp_app]
  refine Exists.intro _ (And.intro s (And.intro rfl (And.intro eD.symm (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl ?_)))))))
  intro i h20 h21 h22 h23 h24 h25
  unfold upd
  rw [h20, h21, h22, h23, h24, h25]
  rfl

theorem read_jmp (l : Nat) (c : List Bool) (x : Nat -> List Bool) (hc : x 20 = encI (.jmp l) ++ c) :
    Exists fun y => Runs prog (4 * l + 8) o x (o + xj) y /\ y 20 = c /\ y 21 = revApp (encI (.jmp l)) (x 21) /\
      y 23 = revApp (unC l) (x 23) /\
      (forall i, Nat.beq i 20 = false -> Nat.beq i 21 = false -> Nat.beq i 23 = false -> y i = x i) := by
  have s0 := pop_after prog 0 o x o x (runs0 prog o x) 20 _ _ _ (hf 0 _ rfl) true _ hc
  have s1 := push_after prog _ o x _ _ s0 21 true (hf 43 _ rfl)
  have s2 := pop_after prog _ o x _ _ s1 20 _ _ _ (hf 44 _ rfl) false _ rfl
  have s3 := push_after prog _ o x _ _ s2 21 false (hf 45 _ rfl)
  have s4 := mvu2_after prog _ o x _ _ s3 20 21 23
    (frag_mvu2 prog (o + 46) 20 21 23 (hf 46 _ rfl) (hf 47 _ rfl) (hf 48 _ rfl) (hf 49 _ rfl) (hf 50 _ rfl) (hf 51 _ rfl))
    rfl rfl rfl l c rfl
  have s := jmp_after prog _ o x _ _ s4 _ (hf 52 _ rfl)
  have en : 0 + 1 + 1 + 1 + 1 + (4 * l + 3) + 1 = 4 * l + 8 := by lib_nat
  rw [en] at s
  refine Exists.intro _ (And.intro s (And.intro rfl (And.intro rfl (And.intro rfl ?_))))
  intro i h20 h21 h23
  unfold upd
  rw [h20, h21, h23]
  rfl

theorem read_end (c : List Bool) (x : Nat -> List Bool) (hc : x 20 = true :: true :: c) :
    Exists fun y => Runs prog 5 o x (o + xh) y /\ y 20 = c /\ y 21 = true :: true :: x 21 /\
      (forall i, Nat.beq i 20 = false -> Nat.beq i 21 = false -> y i = x i) := by
  have s0 := pop_after prog 0 o x o x (runs0 prog o x) 20 _ _ _ (hf 0 _ rfl) true _ hc
  have s1 := push_after prog _ o x _ _ s0 21 true (hf 43 _ rfl)
  have s2 := pop_after prog _ o x _ _ s1 20 _ _ _ (hf 44 _ rfl) true c rfl
  have s3 := push_after prog _ o x _ _ s2 21 true (hf 53 _ rfl)
  have s := jmp_after prog _ o x _ _ s3 _ (hf 54 _ rfl)
  refine Exists.intro _ (And.intro s (And.intro rfl (And.intro rfl ?_)))
  intro i h20 h21
  unfold upd
  rw [h20, h21]
  rfl

end

end Found.Pnp2345
#print axioms Found.Pnp2345.frag_mvu2
#print axioms Found.Pnp2345.readP
#print axioms Found.Pnp2345.pop_after
#print axioms Found.Pnp2345.push_after
#print axioms Found.Pnp2345.jmp_after
#print axioms Found.Pnp2345.mvu2_after
#print axioms Found.Pnp2345.runs0
#print axioms Found.Pnp2345.read_push
#print axioms Found.Pnp2345.read_pop
#print axioms Found.Pnp2345.read_jmp
#print axioms Found.Pnp2345.read_end
