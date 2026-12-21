/-
  T330 piece 2341. found/Pnp2341 -- the SKIPI fragment: moving one instruction code between registers (cell 3, step
  (S0'): the replay verifier walks the program code instruction by instruction to fetch the one at the counter).

  Rch prog C D N o x pc c d: from pc o with registers x, N steps reach pc with C = c, D = d and every register other
  than C, D as in x. rch0, ext_pop, ext_push, ext_jmp, ext_mvu extend such a run by one instruction or by an MVU
  fragment (Pnp2340, placed by frag_mvu). SKIPI C D (38 instructions) reads the two tag bits of the instruction code
  on top of C (Pnp238 encI) and moves its fields with MVU, so that skip_run: with C = encI i ++ c and D = d it reaches
  o + 38 in skC i steps with C = c and D = revApp (encI i) d; skC_le: skC i <= 3 |encI i|.
    * Kp, Rch, rch0, rch_cast, ext_pop, ext_push, ext_jmp, frag_mvu, ext_mvu, skipP, skC, lenU, skC_le, skip_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2340
import found.Owf140
import found.Pnp650
import lib.Semi

namespace Found.Pnp2341

set_option autoImplicit false

open Found.Pnp20 (Ins upd upd_same upd_other revApp nthI)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp70 (run1_push run1_jmp run1_pop_cons nsym bsel)
open Found.Pnp238 (unC encI)
open Found.Pnp2340 (mvuP mvu_run)
open Found.Pnp23 (tr tr_len revApp_app)
open Found.Pnp650 (len_app)
open Found.Owf140 (app_assoc')

def Kp (C D : Nat) (x y : Nat -> List Bool) : Prop :=
  forall i, Nat.beq i C = false -> Nat.beq i D = false -> y i = x i

def Rch (prog : List Ins) (C D N o : Nat) (x : Nat -> List Bool) (pc : Nat) (c d : List Bool) : Prop :=
  Exists fun y => Runs prog N o x pc y /\ y C = c /\ y D = d /\ Kp C D x y

theorem rch0 (prog : List Ins) (C D o : Nat) (x : Nat -> List Bool) : Rch prog C D 0 o x o (x C) (x D) :=
  Exists.intro x (And.intro (And.intro rfl (fun _ => rfl)) (And.intro rfl (And.intro rfl (fun _ _ _ => rfl))))

theorem rch_cast (prog : List Ins) (C D N M o : Nat) (x : Nat -> List Bool) (pc : Nat) (c d : List Bool) (h : N = M)
    (r : Rch prog C D N o x pc c d) : Rch prog C D M o x pc c d := h ▸ r

section
variable (prog : List Ins) (C D : Nat) (hCD : Nat.beq C D = false)
include hCD

theorem ext_pop (N o : Nat) (x : Nat -> List Bool) (pc : Nat) (b : Bool) (c d : List Bool) (e z w : Nat)
    (r : Rch prog C D N o x pc (b :: c) d) (hi : nthI prog pc = some (.pop C e z w)) :
    Rch prog C D (N + 1) o x (bsel b w z) c d :=
  match r with
  | Exists.intro y (And.intro hr (And.intro hc (And.intro hd hk))) =>
    Exists.intro (upd y C c) (And.intro (runs_seq prog N 1 o pc _ x y _ hr (run1_pop_cons prog pc C e z w hi y b c hc))
      (And.intro (upd_same y C c) (And.intro ((upd_other y C D c (nsym C D hCD)).trans hd)
        (fun i h1 h2 => (upd_other y C i c h1).trans (hk i h1 h2)))))

theorem ext_push (N o : Nat) (x : Nat -> List Bool) (pc : Nat) (b : Bool) (c d : List Bool)
    (r : Rch prog C D N o x pc c d) (hi : nthI prog pc = some (.push D b)) :
    Rch prog C D (N + 1) o x (pc + 1) c (b :: d) :=
  match r with
  | Exists.intro y (And.intro hr (And.intro hc (And.intro hd hk))) =>
    Exists.intro (upd y D (b :: y D)) (And.intro (runs_seq prog N 1 o pc _ x y _ hr (run1_push prog pc D b hi y))
      (And.intro ((upd_other y D C _ hCD).trans hc) (And.intro ((upd_same y D _).trans (congrArg (List.cons b) hd))
        (fun i h1 h2 => (upd_other y D i _ h2).trans (hk i h1 h2)))))

theorem ext_mvu (N o : Nat) (x : Nat -> List Bool) (pc n : Nat) (c d : List Bool)
    (r : Rch prog C D N o x pc (unC n ++ c) d) (hf : Frag prog pc (mvuP C D)) :
    Rch prog C D (N + (3 * n + 2)) o x (pc + 4) c (revApp (unC n) d) :=
  match r with
  | Exists.intro y (And.intro hr (And.intro hc (And.intro hd hk))) =>
    match mvu_run prog pc C D hf hCD n c d y hc hd with
    | Exists.intro z (And.intro hz (And.intro zc (And.intro zd zk))) =>
      Exists.intro z (And.intro (runs_seq prog N (3 * n + 2) o pc (pc + 4) x y z hr hz)
        (And.intro zc (And.intro zd (fun i h1 h2 => (zk i h1 h2).trans (hk i h1 h2)))))

end

theorem ext_jmp (prog : List Ins) (C D : Nat) (N o : Nat) (x : Nat -> List Bool) (pc l : Nat) (c d : List Bool)
    (r : Rch prog C D N o x pc c d) (hi : nthI prog pc = some (.jmp l)) : Rch prog C D (N + 1) o x l c d :=
  match r with
  | Exists.intro y (And.intro hr hrest) =>
    Exists.intro y (And.intro (runs_seq prog N 1 o pc l x y y hr (run1_jmp prog pc l hi y)) hrest)

theorem frag_mvu (prog : List Ins) (o C D : Nat) (h0 : nthI prog o = some (.pop C (o + 4) (o + 3) (o + 1)))
    (h1 : nthI prog (o + 1) = some (.push D true)) (h2 : nthI prog (o + 2) = some (.jmp o))
    (h3 : nthI prog (o + 3) = some (.push D false)) : Frag prog o (mvuP C D) := fun i ins h =>
  match i, h with
  | 0, h => by cases h; exact h0
  | 1, h => by cases h; exact h1
  | 2, h => by cases h; exact h2
  | 3, h => by cases h; exact h3
  | _ + 4, h => by cases h

def skipP (C D : Nat) : List Ins :=
  [.pop C 38 1 31, .push D false, .pop C 38 3 13, .push D false,
   .pop C 8 7 5, .push D true, .jmp 4, .push D false,
   .pop C 38 9 11, .push D false, .jmp 38, .push D true, .jmp 38,
   .push D true,
   .pop C 18 17 15, .push D true, .jmp 14, .push D false,
   .pop C 22 21 19, .push D true, .jmp 18, .push D false,
   .pop C 26 25 23, .push D true, .jmp 22, .push D false,
   .pop C 30 29 27, .push D true, .jmp 26, .push D false,
   .jmp 38,
   .push D true,
   .pop C 38 33 38, .push D false,
   .pop C 38 37 35, .push D true, .jmp 34, .push D false]

def skC : Ins -> Nat
  | .push r _ => 3 * r + 9
  | .pop r e z w => 3 * (r + e + z + w) + 13
  | .jmp l => 3 * l + 6

theorem lenU (n : Nat) : (unC n).length = n + 1 := by
  show (tr n ++ [false]).length = n + 1
  rw [len_app, tr_len]
  rfl

theorem skC_le (i : Ins) : skC i <= 3 * (encI i).length := by
  cases i with
  | push r b =>
    show 3 * r + 9 <= 3 * ((unC r ++ [b]).length + 1 + 1)
    rw [len_app, lenU]
    have e : 3 * (r + 1 + 1 + 1 + 1) = (3 * r + 9) + 3 := by lib_nat
    exact Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_of_eq e.symm)
  | pop r e z w =>
    show 3 * (r + e + z + w) + 13 <= 3 * ((unC r ++ (unC e ++ (unC z ++ unC w))).length + 1 + 1)
    rw [len_app, len_app, len_app, lenU, lenU, lenU, lenU]
    have q : 3 * (r + 1 + (e + 1 + (z + 1 + (w + 1))) + 1 + 1) = (3 * (r + e + z + w) + 13) + 5 := by lib_nat
    exact Nat.le_trans (Nat.le_add_right _ 5) (Nat.le_of_eq q.symm)
  | jmp l =>
    show 3 * l + 6 <= 3 * ((unC l).length + 1 + 1)
    rw [lenU]
    have q : 3 * (l + 1 + 1 + 1) = (3 * l + 6) + 3 := by lib_nat
    exact Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_of_eq q.symm)

theorem skip_run (prog : List Ins) (o C D : Nat) (hf : Frag prog o (skipP C D)) (hCD : Nat.beq C D = false)
    (i : Ins) (c d : List Bool) (x : Nat -> List Bool) (hc : x C = encI i ++ c) (hd : x D = d) :
    Rch prog C D (skC i) o x (o + 38) c (revApp (encI i) d) := by
  have r0 := rch0 prog C D o x
  rw [hc, hd] at r0
  cases i with
  | push r b =>
    have r1 := ext_pop prog C D hCD _ _ _ _ false _ _ _ _ _ (r0 : Rch prog C D 0 o x o (false :: false :: ((unC r ++ [b]) ++ c)) d) (hf 0 _ rfl)
    have r2 := ext_push prog C D hCD _ _ _ _ false _ _ r1 (hf 1 _ rfl)
    have r3 := ext_pop prog C D hCD _ _ _ _ false _ _ _ _ _ r2 (hf 2 _ rfl)
    have r4 := ext_push prog C D hCD _ _ _ _ false _ _ r3 (hf 3 _ rfl)
    have r4' : Rch prog C D (0 + 1 + 1 + 1 + 1) o x (o + 4) (unC r ++ (b :: c)) (false :: false :: d) :=
      Eq.mp (congrArg (fun q => Rch prog C D (0 + 1 + 1 + 1 + 1) o x (o + 4) q (false :: false :: d)) (app_assoc' (unC r) [b] c)) r4
    have r5 := ext_mvu prog C D hCD _ _ _ _ r _ _ r4'
      (frag_mvu prog (o + 4) C D (hf 4 _ rfl) (hf 5 _ rfl) (hf 6 _ rfl) (hf 7 _ rfl))
    have r6 := ext_pop prog C D hCD _ _ _ _ b _ _ _ _ _ r5 (hf 8 _ rfl)
    have eD : revApp (encI (.push r b)) d = b :: revApp (unC r) (false :: false :: d) :=
      revApp_app (unC r) [b] (false :: false :: d)
    rw [eD]
    cases b with
    | false =>
      have r7 := ext_push prog C D hCD _ _ _ _ false _ _ r6 (hf 9 _ rfl)
      have r8 := ext_jmp prog C D _ _ _ _ _ _ _ r7 (hf 10 _ rfl)
      exact rch_cast prog C D _ _ o x _ _ _ (show 0 + 1 + 1 + 1 + 1 + (3 * r + 2) + 1 + 1 + 1 = 3 * r + 9 by lib_nat) r8
    | true =>
      have r7 := ext_push prog C D hCD _ _ _ _ true _ _ r6 (hf 11 _ rfl)
      have r8 := ext_jmp prog C D _ _ _ _ _ _ _ r7 (hf 12 _ rfl)
      exact rch_cast prog C D _ _ o x _ _ _ (show 0 + 1 + 1 + 1 + 1 + (3 * r + 2) + 1 + 1 + 1 = 3 * r + 9 by lib_nat) r8
  | pop r e z w =>
    have r1 := ext_pop prog C D hCD _ _ _ _ false _ _ _ _ _
      (r0 : Rch prog C D 0 o x o (false :: true :: ((unC r ++ (unC e ++ (unC z ++ unC w))) ++ c)) d) (hf 0 _ rfl)
    have r2 := ext_push prog C D hCD _ _ _ _ false _ _ r1 (hf 1 _ rfl)
    have r3 := ext_pop prog C D hCD _ _ _ _ true _ _ _ _ _ r2 (hf 2 _ rfl)
    have r4 := ext_push prog C D hCD _ _ _ _ true _ _ r3 (hf 13 _ rfl)
    have qa : (unC r ++ (unC e ++ (unC z ++ unC w))) ++ c = unC r ++ (unC e ++ (unC z ++ (unC w ++ c))) := by
      rw [app_assoc', app_assoc', app_assoc']
    have r4' : Rch prog C D (0 + 1 + 1 + 1 + 1) o x (o + 14) (unC r ++ (unC e ++ (unC z ++ (unC w ++ c)))) (true :: false :: d) :=
      Eq.mp (congrArg (fun q => Rch prog C D (0 + 1 + 1 + 1 + 1) o x (o + 14) q (true :: false :: d)) qa) r4
    have r5 := ext_mvu prog C D hCD _ _ _ _ r _ _ r4'
      (frag_mvu prog (o + 14) C D (hf 14 _ rfl) (hf 15 _ rfl) (hf 16 _ rfl) (hf 17 _ rfl))
    have r6 := ext_mvu prog C D hCD _ _ _ _ e _ _ r5
      (frag_mvu prog (o + 18) C D (hf 18 _ rfl) (hf 19 _ rfl) (hf 20 _ rfl) (hf 21 _ rfl))
    have r7 := ext_mvu prog C D hCD _ _ _ _ z _ _ r6
      (frag_mvu prog (o + 22) C D (hf 22 _ rfl) (hf 23 _ rfl) (hf 24 _ rfl) (hf 25 _ rfl))
    have r8 := ext_mvu prog C D hCD _ _ _ _ w _ _ r7
      (frag_mvu prog (o + 26) C D (hf 26 _ rfl) (hf 27 _ rfl) (hf 28 _ rfl) (hf 29 _ rfl))
    have r9 := ext_jmp prog C D _ _ _ _ _ _ _ r8 (hf 30 _ rfl)
    have eD : revApp (encI (.pop r e z w)) d =
        revApp (unC w) (revApp (unC z) (revApp (unC e) (revApp (unC r) (true :: false :: d)))) := by
      show revApp (unC r ++ (unC e ++ (unC z ++ unC w))) (true :: false :: d) = _
      rw [revApp_app, revApp_app, revApp_app]
    rw [eD]
    exact rch_cast prog C D _ _ o x _ _ _ (show 0 + 1 + 1 + 1 + 1 + (3 * r + 2) + (3 * e + 2) + (3 * z + 2) + (3 * w + 2) + 1 = 3 * (r + e + z + w) + 13 by lib_nat) r9
  | jmp l =>
    have r1 := ext_pop prog C D hCD _ _ _ _ true _ _ _ _ _ (r0 : Rch prog C D 0 o x o (true :: false :: (unC l ++ c)) d) (hf 0 _ rfl)
    have r2 := ext_push prog C D hCD _ _ _ _ true _ _ r1 (hf 31 _ rfl)
    have r3 := ext_pop prog C D hCD _ _ _ _ false _ _ _ _ _ r2 (hf 32 _ rfl)
    have r4 := ext_push prog C D hCD _ _ _ _ false _ _ r3 (hf 33 _ rfl)
    have r5 := ext_mvu prog C D hCD _ _ _ _ l _ _ r4
      (frag_mvu prog (o + 34) C D (hf 34 _ rfl) (hf 35 _ rfl) (hf 36 _ rfl) (hf 37 _ rfl))
    exact rch_cast prog C D _ _ o x _ _ _ (show 0 + 1 + 1 + 1 + 1 + (3 * l + 2) = 3 * l + 6 by lib_nat) r5

end Found.Pnp2341
#print axioms Found.Pnp2341.Kp
#print axioms Found.Pnp2341.Rch
#print axioms Found.Pnp2341.rch0
#print axioms Found.Pnp2341.rch_cast
#print axioms Found.Pnp2341.ext_pop
#print axioms Found.Pnp2341.ext_push
#print axioms Found.Pnp2341.ext_jmp
#print axioms Found.Pnp2341.ext_mvu
#print axioms Found.Pnp2341.frag_mvu
#print axioms Found.Pnp2341.skipP
#print axioms Found.Pnp2341.skC
#print axioms Found.Pnp2341.lenU
#print axioms Found.Pnp2341.skC_le
#print axioms Found.Pnp2341.skip_run
