/-
  T330 piece 2350. found/Pnp2350 -- the replay action on a pop instruction (cell 3, step (S0'): replay verifier).

  POP-ACT (33 instructions, entered at the pop exit of READI with 22 = false :: 1^r0): copy the index 32 into 33,
  compare with EQU (Pnp2348), empty 22 and 33, read the record entry from 30 (Pnp2349). For a different register
  the entry alone chooses the exit (none, some false, some true). For the replayed register the entry is checked
  against the replayed stack 31: none needs an empty stack, some b needs b on top, which is then popped; a
  mismatch leaves by the reject exit xr. popRes and popX give the resulting stack and exit. pop_act: the run reaches
  o + popX within 3 r0 + 8 r + 14 steps, with 30 = w, 22, 33, 34 empty, 32 kept, 31 = the stack given by popRes
  when it is defined, and every other register kept.
    * popRes, popX, popH, popM, popT, popA, eq_tail, pc_eq, pc_df, df_tail, pop_bnd, pop_act.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2349
import lib.Semi

namespace Found.Pnp2350

set_option autoImplicit false

open Found.Pnp20 (Ins upd upd_same upd_other revApp nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp70 (run1_pop_cons run1_pop_nil run1_jmp bsel)
open Found.Pnp23 (tr tr_len)
open Found.Pnp78 (copyP)
open Found.Pnp2338 (ent)
open Found.Pnp2343 (mvallP)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2344 (runs_pt)
open Found.Pnp2345 (jmp_after runs0)
open Found.Pnp2346 (memN AllAt memN_false agree rt len_rt)
open Found.Pnp2347 (frag_pre runs_N mvall_after)
open Found.Pnp2348 (equP equ_run)
open Found.Pnp2349 (entP entX entS ent_after clr_after copy_after frag1 bsel_same entS_le)

/-- The stack after a pop with record entry e: same register (true) or another one (false). -/
def popRes : Bool -> Option Bool -> List Bool -> Option (List Bool)
  | false, _, s => some s
  | true, none, [] => some []
  | true, none, _ :: _ => none
  | true, some false, [] => none
  | true, some false, false :: s => some s
  | true, some false, true :: _ => none
  | true, some true, [] => none
  | true, some true, true :: s => some s
  | true, some true, false :: _ => none

def popX (xn x0 x1 xr : Nat) (c : Bool) (e : Option Bool) (s : List Bool) : Nat :=
  match popRes c e s with
  | some _ => entX xn x0 x1 e
  | none => xr

def popH : List Ins :=
  copyP 32 33 34 ++ ((mvallP 34 32).map (shift 7) ++ ((equP 4 8).map (shift 12) ++ [.pop 22 17 16 16, .pop 33 18 17 17]))

def popM : List Ins := [.pop 22 21 20 20, .pop 33 22 21 21]

def popT (xn x0 x1 xr : Nat) : List Ins :=
  [.jmp xn, .jmp x0, .jmp x1, .pop 31 xn xr xr, .pop 31 xr 29 xr, .jmp x0, .pop 31 xr xr 31, .jmp x1]

def popA (xn x0 x1 xr xe : Nat) : List Ins :=
  copyP 32 33 34 ++ ((mvallP 34 32).map (shift 7) ++ ((equP 4 8).map (shift 12) ++
    ([.pop 22 17 16 16, .pop 33 18 17 17] ++ ((entP 9 10 12 xe).map (shift 18) ++
      (popM ++ ((entP 2 3 4 xe).map (shift 22) ++ popT xn x0 x1 xr))))))

/-- The checks at offsets 28--32 for the replayed register. -/
theorem eq_tail (prog : List Ins) (o xn x0 x1 xr xe : Nat) (hf : Frag prog o (popA xn x0 x1 xr xe))
    (e : Option Bool) (s : List Bool) (Z : Nat -> List Bool) (h31 : Z 31 = s) :
    Exists fun M => Exists fun y => M <= 2 /\
      Runs prog M (o + entX 27 28 30 e) Z (o + popX xn x0 x1 xr true e s) y /\
      (forall s', popRes true e s = some s' -> y 31 = s') /\
      (forall i, Nat.beq i 31 = false -> y i = Z i) := by
  cases e with
  | none =>
    cases s with
    | nil =>
      have r := run1_pop_nil prog (o + 27) 31 (o + xn) (o + xr) (o + xr) (hf 27 _ rfl) Z h31
      exact Exists.intro 1 (Exists.intro Z (And.intro (Nat.le_succ 1) (And.intro r
        (And.intro (fun s' hs => by cases hs; exact h31) (fun _ _ => rfl)))))
    | cons c t =>
      have r := run1_pop_cons prog (o + 27) 31 (o + xn) (o + xr) (o + xr) (hf 27 _ rfl) Z c t h31
      rw [bsel_same] at r
      exact Exists.intro 1 (Exists.intro _ (And.intro (Nat.le_succ 1) (And.intro r
        (And.intro (fun s' hs => by cases hs) (fun i hi => upd_other Z 31 i t hi)))))
  | some b =>
    cases b with
    | false =>
      cases s with
      | nil =>
        have r := run1_pop_nil prog (o + 28) 31 (o + xr) (o + 29) (o + xr) (hf 28 _ rfl) Z h31
        exact Exists.intro 1 (Exists.intro Z (And.intro (Nat.le_succ 1) (And.intro r
          (And.intro (fun s' hs => by cases hs) (fun _ _ => rfl)))))
      | cons c t =>
        cases c with
        | false =>
          have r := run1_pop_cons prog (o + 28) 31 (o + xr) (o + 29) (o + xr) (hf 28 _ rfl) Z false t h31
          have r2 := jmp_after prog 1 (o + 28) Z (o + 29) _ r (o + x0) (hf 29 _ rfl)
          exact Exists.intro 2 (Exists.intro _ (And.intro (Nat.le_refl 2) (And.intro r2
            (And.intro (fun s' hs => by cases hs; exact upd_same Z 31 t) (fun i hi => upd_other Z 31 i t hi)))))
        | true =>
          have r := run1_pop_cons prog (o + 28) 31 (o + xr) (o + 29) (o + xr) (hf 28 _ rfl) Z true t h31
          exact Exists.intro 1 (Exists.intro _ (And.intro (Nat.le_succ 1) (And.intro r
            (And.intro (fun s' hs => by cases hs) (fun i hi => upd_other Z 31 i t hi)))))
    | true =>
      cases s with
      | nil =>
        have r := run1_pop_nil prog (o + 30) 31 (o + xr) (o + xr) (o + 31) (hf 30 _ rfl) Z h31
        exact Exists.intro 1 (Exists.intro Z (And.intro (Nat.le_succ 1) (And.intro r
          (And.intro (fun s' hs => by cases hs) (fun _ _ => rfl)))))
      | cons c t =>
        cases c with
        | true =>
          have r := run1_pop_cons prog (o + 30) 31 (o + xr) (o + xr) (o + 31) (hf 30 _ rfl) Z true t h31
          have r2 := jmp_after prog 1 (o + 30) Z (o + 31) _ r (o + x1) (hf 31 _ rfl)
          exact Exists.intro 2 (Exists.intro _ (And.intro (Nat.le_refl 2) (And.intro r2
            (And.intro (fun s' hs => by cases hs; exact upd_same Z 31 t) (fun i hi => upd_other Z 31 i t hi)))))
        | false =>
          have r := run1_pop_cons prog (o + 30) 31 (o + xr) (o + xr) (o + 31) (hf 30 _ rfl) Z false t h31
          exact Exists.intro 1 (Exists.intro _ (And.intro (Nat.le_succ 1) (And.intro r
            (And.intro (fun s' hs => by cases hs) (fun i hi => upd_other Z 31 i t hi)))))


theorem pc_eq (o : Nat) : forall e : Option Bool,
    bsel true (o + 12 + 4) (o + 12 + 8) + 1 + 1 + entX 9 10 12 e = o + entX 27 28 30 e
  | none => rfl
  | some false => rfl
  | some true => rfl

theorem pc_df (o : Nat) : forall e : Option Bool,
    bsel false (o + 12 + 4) (o + 12 + 8) + 1 + 1 + entX 2 3 4 e = o + entX 24 25 26 e
  | none => rfl
  | some false => rfl
  | some true => rfl

/-- The jumps at offsets 24--26 for another register. -/
theorem df_tail (prog : List Ins) (o xn x0 x1 xr xe : Nat) (hf : Frag prog o (popA xn x0 x1 xr xe))
    (e : Option Bool) (Z : Nat -> List Bool) :
    Runs prog 1 (o + entX 24 25 26 e) Z (o + entX xn x0 x1 e) Z := by
  cases e with
  | none => exact run1_jmp prog (o + 24) (o + xn) (hf 24 _ rfl) Z
  | some b =>
    cases b with
    | false => exact run1_jmp prog (o + 25) (o + x0) (hf 25 _ rfl) Z
    | true => exact run1_jmp prog (o + 26) (o + x1) (hf 26 _ rfl) Z

theorem pop_bnd (r0 r N3 l22 l33 M : Nat) (e : Option Bool) (h3 : N3 <= 2 * r0 + 3) (h22 : l22 <= r0)
    (h33 : l33 <= r) (hM : M <= 2) :
    0 + (4 * r + 1) + (3 * r + 1) + N3 + (l22 + 1) + (l33 + 1) + entS e + M <= 3 * r0 + 8 * r + 14 := by
  have e1 : 3 * r0 + 8 * r + 14 = 0 + (4 * r + 1) + (3 * r + 1) + (2 * r0 + 3) + (r0 + 1) + (r + 1) + 2 + 2 + 3 := by
    lib_nat
  rw [e1]
  have p1 := Nat.add_le_add_left h3 (0 + (4 * r + 1) + (3 * r + 1))
  have p2 := Nat.add_le_add p1 (Nat.add_le_add_right h22 1)
  have p3 := Nat.add_le_add p2 (Nat.add_le_add_right h33 1)
  have p4 := Nat.add_le_add (Nat.add_le_add p3 (entS_le e)) hM
  exact Nat.le_trans p4 (Nat.le_add_right _ 3)

theorem pop_act (prog : List Ins) (o xn x0 x1 xr xe : Nat) (hf : Frag prog o (popA xn x0 x1 xr xe)) (r0 r : Nat)
    (s : List Bool) (e : Option Bool) (w : List Bool) (x : Nat -> List Bool)
    (h22 : x 22 = false :: tr r0) (h32 : x 32 = tr r) (h33 : x 33 = []) (h34 : x 34 = [])
    (h31 : x 31 = s) (h30 : x 30 = ent e ++ w) :
    Exists fun N => Exists fun y => N <= 3 * r0 + 8 * r + 14 /\
      Runs prog N o x (o + popX xn x0 x1 xr (Nat.beq r0 r) e s) y /\
      (forall s', popRes (Nat.beq r0 r) e s = some s' -> y 31 = s') /\
      y 30 = w /\ y 22 = [] /\ y 33 = [] /\ y 34 = [] /\ y 32 = tr r /\
      (forall i, Nat.beq i 22 = false -> Nat.beq i 30 = false -> Nat.beq i 31 = false -> Nat.beq i 32 = false ->
        Nat.beq i 33 = false -> Nat.beq i 34 = false -> y i = x i) := by
  have hfc : Frag prog o (copyP 32 33 34) := frag_pre prog o _ _ hf
  have hfm : Frag prog (o + 7) (mvallP 34 32) := frag_mid prog o (copyP 32 33 34) (mvallP 34 32) _ hf
  have hfq : Frag prog (o + 12) (equP 4 8) :=
    frag_mid prog o (copyP 32 33 34 ++ (mvallP 34 32).map (shift 7)) (equP 4 8) _ hf
  have s1 := copy_after prog _ o x _ _ (runs0 prog o x) 32 33 34 hfc rfl rfl rfl
  have s2 := mvall_after prog _ o x _ _ s1 34 32 hfm rfl
  have q22 : upd (upd (upd (upd (upd x 32 []) 33 (revApp (x 32) (x 33))) 34 (revApp (x 32) (x 34))) 34 [])
      32 (revApp (revApp (x 32) (x 34)) (upd (upd x 32 []) 33 (revApp (x 32) (x 33)) 32)) 22 = false :: tr r0 := h22
  have q33 : upd (upd (upd (upd (upd x 32 []) 33 (revApp (x 32) (x 33))) 34 (revApp (x 32) (x 34))) 34 [])
      32 (revApp (revApp (x 32) (x 34)) (upd (upd x 32 []) 33 (revApp (x 32) (x 33)) 32)) 33 = tr r := by
    show revApp (x 32) (x 33) = tr r
    rw [h32, h33, rt]
  cases equ_run prog (o + 12) 4 8 hfq r0 r _ q22 q33 with
  | intro N3 hN3 =>
  cases hN3 with
  | intro y3 hy3 =>
  have s3 := runs_seq _ _ _ _ _ _ _ _ _ s2 hy3.2.1
  have k31 : y3 31 = s := (hy3.2.2.2.2 31 rfl rfl).trans h31
  have k30 : y3 30 = ent e ++ w := (hy3.2.2.2.2 30 rfl rfl).trans h30
  have k34 : y3 34 = [] := hy3.2.2.2.2 34 rfl rfl
  have k32 : y3 32 = tr r := by
    rw [hy3.2.2.2.2 32 rfl rfl]
    show revApp (revApp (x 32) (x 34)) [] = tr r
    rw [h32, h34, rt, rt]
  have kept : forall i, Nat.beq i 22 = false -> Nat.beq i 32 = false -> Nat.beq i 33 = false -> Nat.beq i 34 = false ->
      y3 i = x i := by
    intro i a22 a32 a33 a34
    rw [hy3.2.2.2.2 i a22 a33]
    unfold upd
    rw [a32, a33, a34]
    rfl
  have bnd : forall M, M <= 2 -> 0 + (4 * (x 32).length + 1) + (3 * (revApp (x 32) (x 34)).length + 1) + N3 +
      ((y3 22).length + 1) + ((y3 33).length + 1) + entS e + M <= 3 * r0 + 8 * r + 14 := by
    intro M hM
    rw [h32, h34, len_rt, tr_len]
    exact pop_bnd r0 r N3 _ _ M e hy3.1 hy3.2.2.1 hy3.2.2.2.1 hM
  have z30 : upd (upd y3 22 []) 33 [] 30 = ent e ++ w := k30
  cases hb : Nat.beq r0 r with
  | true =>
    rw [hb] at s3
    have t1 := clr_after prog _ o x _ _ s3 22 (frag1 prog (o + 16) _ (hf 16 _ rfl))
    have t2 := clr_after prog _ o x _ _ t1 33 (frag1 prog (o + 17) _ (hf 17 _ rfl))
    have t3 := ent_after prog _ o x _ _ t2 9 10 12 xe (frag_mid prog o popH (entP 9 10 12 xe) _ hf) e w z30
    rw [pc_eq] at t3
    cases eq_tail prog o xn x0 x1 xr xe hf e s (upd (upd (upd y3 22 []) 33 []) 30 w) k31 with
    | intro M hM =>
    cases hM with
    | intro y hy =>
    have t4 := runs_seq _ _ _ _ _ _ _ _ _ t3 hy.2.1
    have ky : forall i, Nat.beq i 31 = false -> y i = upd (upd (upd y3 22 []) 33 []) 30 w i := hy.2.2.2
    refine Exists.intro _ (Exists.intro y (And.intro (bnd M hy.1) (And.intro (runs_N _ _ _ _ _ _ _ t4 rfl)
      (And.intro hy.2.2.1 (And.intro ((ky 30 rfl).trans rfl) (And.intro ((ky 22 rfl).trans rfl)
      (And.intro ((ky 33 rfl).trans rfl) (And.intro ((ky 34 rfl).trans k34) (And.intro ((ky 32 rfl).trans k32) ?_)))))))))
    intro i a22 a30 a31 a32 a33 a34
    rw [ky i a31]
    unfold upd
    rw [a22, a30, a33]
    exact kept i a22 a32 a33 a34
  | false =>
    rw [hb] at s3
    have t1 := clr_after prog _ o x _ _ s3 22 (frag1 prog (o + 20) _ (hf 20 _ rfl))
    have t2 := clr_after prog _ o x _ _ t1 33 (frag1 prog (o + 21) _ (hf 21 _ rfl))
    have t3 := ent_after prog _ o x _ _ t2 2 3 4 xe
      (frag_mid prog o (popH ++ ((entP 9 10 12 xe).map (shift 18) ++ popM)) (entP 2 3 4 xe) _ hf) e w z30
    rw [pc_df] at t3
    have t4 := runs_seq _ _ 1 _ _ _ _ _ _ t3 (df_tail prog o xn x0 x1 xr xe hf e _)
    refine Exists.intro _ (Exists.intro _ (And.intro (bnd 1 (Nat.le_succ 1)) (And.intro (runs_N _ _ _ _ _ _ _ t4 rfl)
      (And.intro (fun s' hs => ?_) (And.intro rfl (And.intro rfl (And.intro rfl (And.intro k34 (And.intro k32 ?_)))))))))
    · cases hs
      exact k31
    · intro i a22 a30 a31 a32 a33 a34
      unfold upd
      rw [a22, a30, a33]
      exact kept i a22 a32 a33 a34

end Found.Pnp2350
#print axioms Found.Pnp2350.popRes
#print axioms Found.Pnp2350.popX
#print axioms Found.Pnp2350.popH
#print axioms Found.Pnp2350.popM
#print axioms Found.Pnp2350.popT
#print axioms Found.Pnp2350.popA
#print axioms Found.Pnp2350.eq_tail
#print axioms Found.Pnp2350.pc_eq
#print axioms Found.Pnp2350.pc_df
#print axioms Found.Pnp2350.df_tail
#print axioms Found.Pnp2350.pop_bnd
#print axioms Found.Pnp2350.pop_act
