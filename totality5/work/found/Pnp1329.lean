/-
  T330 piece 1329. found/Pnp1329 -- comparing n stored cells (route (a)-2, step (viii), PNP_MAP note
  91 progress 45, part (c7): the claimed node value of a block starts with the cells below the window,
  which are cells of a source list (a missing cell of the source reads as none, nthC). The gadget
  CmpCAt q o c s1 s2 Y Nn is ten instructions: per cell it pops the counter, reads the expected cell
  of s1 (a missing one is none) into the program counter (phase A, cmpA_run) and checks the code of
  the next cell of s2 against it (phase B, cmpB_run). cmpC n l1 l2 is the pure check: l2 has at least
  n cells and each equals the cell of l1 at the same place. cmpC_run: it ends at Y when cmpC holds,
  with s1 = encC (dropC n l1), s2 = encC (dropC n l2) and c empty, and at Nn otherwise, within 5 n + 1 steps,
  keeping the other registers).

  hdC, tlC, ceq, cmpC, stC, CmpCAt, outB; cmpA_run, cmpB_run, dropC_nil, dropC_tl, cmpC_run.
    * cmpC, CmpCAt; cmpC_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1328

namespace Found.Pnp1329

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1317 (encC)
open Found.Pnp1318 (dropC)
open Found.Pnp70 (bsel)

/-- The first cell (a missing one is none) and the rest. -/
def hdC : List (Option Bool) -> Option Bool
  | [] => none
  | c :: _ => c

def tlC : List (Option Bool) -> List (Option Bool)
  | [] => []
  | _ :: l => l

def ceq : Option Bool -> Option Bool -> Bool
  | none, none => true
  | none, some _ => false
  | some _, none => false
  | some false, some false => true
  | some false, some true => false
  | some true, some false => false
  | some true, some true => true

/-- l2 has at least n cells, each equal to the cell of l1 at the same place. -/
def cmpC : Nat -> List (Option Bool) -> List (Option Bool) -> Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | n + 1, l1, c2 :: l2 => ceq (hdC l1) c2 && cmpC n (tlC l1) l2

/-- The state that expects cell c in s2. -/
def stC (o : Nat) : Option Bool -> Nat
  | none => o + 5
  | some false => o + 4
  | some true => o + 7

structure CmpCAt (q : List IIns) (o c s1 s2 Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop c Y (o + 1) (o + 1)))
  i1 : inthI q (o + 1) = some (.base (.pop s1 (o + 5) (o + 2) (o + 3)))
  i2 : inthI q (o + 2) = some (.base (.pop s1 (o + 5) (o + 5) (o + 5)))
  i3 : inthI q (o + 3) = some (.base (.pop s1 Nn (o + 4) (o + 7)))
  i4 : inthI q (o + 4) = some (.base (.pop s2 Nn Nn (o + 6)))
  i5 : inthI q (o + 5) = some (.base (.pop s2 Nn (o + 8) Nn))
  i6 : inthI q (o + 6) = some (.base (.pop s2 Nn o Nn))
  i7 : inthI q (o + 7) = some (.base (.pop s2 Nn Nn (o + 9)))
  i8 : inthI q (o + 8) = some (.base (.pop s2 Nn o o))
  i9 : inthI q (o + 9) = some (.base (.pop s2 Nn Nn o))

/-- Phase A: the expected cell of s1 moves into the program counter. -/
theorem cmpA_run (xs : List (List Bool)) (q : List IIns) (o c s1 s2 Y Nn : Nat) (he : CmpCAt q o c s1 s2 Y Nn)
    (l1 : List (Option Bool)) (x : Nat -> List Bool) (h1 : x s1 = encC l1) :
    Exists fun N => Exists fun y => N <= 2 /\ IRuns xs q N (o + 1) x (stC o (hdC l1)) y /\ y s1 = encC (tlC l1) /\
      forall i, Nat.beq i s1 = false -> y i = x i := by
  cases l1 with
  | nil => exact ⟨1, x, Nat.le_succ 1, irun1_pop_nil xs q (o + 1) s1 _ _ _ he.i1 x h1, h1, fun _ _ => rfl⟩
  | cons cl l1 =>
    cases cl with
    | none =>
      have a1 := irun1_pop_cons xs q (o + 1) s1 _ _ _ he.i1 x false (false :: encC l1) h1
      have a2 := irun1_pop_cons xs q (o + 2) s1 _ _ _ he.i2 _ false (encC l1) (upd_same x s1 _)
      refine ⟨1 + 1, _, Nat.le_refl 2, iruns_seq xs q 1 1 _ _ _ _ _ _ a1 a2, upd_same _ s1 _, fun i hi => ?_⟩
      rw [upd_other _ s1 i _ hi]; exact upd_other x s1 i _ hi
    | some b =>
      have a1 := irun1_pop_cons xs q (o + 1) s1 _ _ _ he.i1 x true (b :: encC l1) h1
      have a2 := irun1_pop_cons xs q (o + 3) s1 _ _ _ he.i3 _ b (encC l1) (upd_same x s1 _)
      cases b with
      | false =>
        refine ⟨1 + 1, _, Nat.le_refl 2, iruns_seq xs q 1 1 _ _ _ _ _ _ a1 a2, upd_same _ s1 _, fun i hi => ?_⟩
        rw [upd_other _ s1 i _ hi]; exact upd_other x s1 i _ hi
      | true =>
        refine ⟨1 + 1, _, Nat.le_refl 2, iruns_seq xs q 1 1 _ _ _ _ _ _ a1 a2, upd_same _ s1 _, fun i hi => ?_⟩
        rw [upd_other _ s1 i _ hi]; exact upd_other x s1 i _ hi

/-- The outcome of phase B: back to o with the rest of s2, or to Nn. -/
def outB (o Nn : Nat) (c1 : Option Bool) : List (Option Bool) -> Nat
  | [] => Nn
  | c2 :: _ => bsel (ceq c1 c2) o Nn

/-- Phase B: the next cell of s2 is checked against the expected one. -/
theorem cmpB_run (xs : List (List Bool)) (q : List IIns) (o c s1 s2 Y Nn : Nat) (he : CmpCAt q o c s1 s2 Y Nn)
    (c1 : Option Bool) (l2 : List (Option Bool)) (x : Nat -> List Bool) (h2 : x s2 = encC l2) :
    Exists fun N => Exists fun y => N <= 2 /\ IRuns xs q N (stC o c1) x (outB o Nn c1 l2) y /\
      (forall c2 l2', l2 = c2 :: l2' -> ceq c1 c2 = true -> y s2 = encC l2') /\
      forall i, Nat.beq i s2 = false -> y i = x i := by
  have kk : forall (z : Nat -> List Bool) (u v : List Bool) i, Nat.beq i s2 = false ->
      upd (upd z s2 u) s2 v i = z i := fun z u v i hi => by rw [upd_other _ s2 i _ hi]; exact upd_other z s2 i _ hi
  cases l2 with
  | nil =>
    refine ⟨1, x, Nat.le_succ 1, ?_, (fun _ _ h => nomatch h), fun _ _ => rfl⟩
    cases c1 with
    | none => exact irun1_pop_nil xs q (o + 5) s2 _ _ _ he.i5 x h2
    | some b =>
      cases b with
      | false => exact irun1_pop_nil xs q (o + 4) s2 _ _ _ he.i4 x h2
      | true => exact irun1_pop_nil xs q (o + 7) s2 _ _ _ he.i7 x h2
  | cons c2 l2 =>
    cases c2 with
    | none =>
      have h2' : x s2 = false :: false :: encC l2 := h2
      cases c1 with
      | none =>
        have b1 := irun1_pop_cons xs q (o + 5) s2 _ _ _ he.i5 x false (false :: encC l2) h2'
        have b2 := irun1_pop_cons xs q (o + 8) s2 _ _ _ he.i8 _ false (encC l2) (upd_same x s2 _)
        exact ⟨1 + 1, _, Nat.le_refl 2, iruns_seq xs q 1 1 _ _ _ _ _ _ b1 b2,
          fun _ _ h _ => by cases h; exact upd_same _ s2 _, fun i hi => kk x _ _ i hi⟩
      | some b =>
        cases b with
        | false =>
          exact ⟨1, _, Nat.le_succ 1, irun1_pop_cons xs q (o + 4) s2 _ _ _ he.i4 x false (false :: encC l2) h2',
            (fun _ _ h e => by cases h; exact nomatch e), fun i hi => upd_other x s2 i _ hi⟩
        | true =>
          exact ⟨1, _, Nat.le_succ 1, irun1_pop_cons xs q (o + 7) s2 _ _ _ he.i7 x false (false :: encC l2) h2',
            (fun _ _ h e => by cases h; exact nomatch e), fun i hi => upd_other x s2 i _ hi⟩
    | some b2 =>
      have h2' : x s2 = true :: b2 :: encC l2 := h2
      cases c1 with
      | none =>
        exact ⟨1, _, Nat.le_succ 1, irun1_pop_cons xs q (o + 5) s2 _ _ _ he.i5 x true (b2 :: encC l2) h2',
          (fun _ _ h e => by cases h; exact nomatch e), fun i hi => upd_other x s2 i _ hi⟩
      | some b =>
        cases b with
        | false =>
          have b1 := irun1_pop_cons xs q (o + 4) s2 _ _ _ he.i4 x true (b2 :: encC l2) h2'
          have b2' := irun1_pop_cons xs q (o + 6) s2 _ _ _ he.i6 _ b2 (encC l2) (upd_same x s2 _)
          cases b2 with
          | false =>
            exact ⟨1 + 1, _, Nat.le_refl 2, iruns_seq xs q 1 1 _ _ _ _ _ _ b1 b2',
              fun _ _ h _ => by cases h; exact upd_same _ s2 _, fun i hi => kk x _ _ i hi⟩
          | true =>
            exact ⟨1 + 1, _, Nat.le_refl 2, iruns_seq xs q 1 1 _ _ _ _ _ _ b1 b2',
              (fun _ _ h e => by cases h; exact nomatch e), fun i hi => kk x _ _ i hi⟩
        | true =>
          have b1 := irun1_pop_cons xs q (o + 7) s2 _ _ _ he.i7 x true (b2 :: encC l2) h2'
          have b2' := irun1_pop_cons xs q (o + 9) s2 _ _ _ he.i9 _ b2 (encC l2) (upd_same x s2 _)
          cases b2 with
          | false =>
            exact ⟨1 + 1, _, Nat.le_refl 2, iruns_seq xs q 1 1 _ _ _ _ _ _ b1 b2',
              (fun _ _ h e => by cases h; exact nomatch e), fun i hi => kk x _ _ i hi⟩
          | true =>
            exact ⟨1 + 1, _, Nat.le_refl 2, iruns_seq xs q 1 1 _ _ _ _ _ _ b1 b2',
              fun _ _ h _ => by cases h; exact upd_same _ s2 _, fun i hi => kk x _ _ i hi⟩

theorem dropC_nil : forall n : Nat, dropC n [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem dropC_tl : forall (n : Nat) (l : List (Option Bool)), dropC n (tlC l) = dropC (n + 1) l
  | n, [] => dropC_nil n
  | _, _ :: _ => rfl

/-- Comparing n stored cells. -/
theorem cmpC_run (xs : List (List Bool)) (q : List IIns) (o c s1 s2 Y Nn : Nat) (he : CmpCAt q o c s1 s2 Y Nn)
    (h12 : Nat.beq s1 s2 = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false) :
    forall (n : Nat) (l1 l2 : List (Option Bool)) (x : Nat -> List Bool), x c = onesL n -> x s1 = encC l1 ->
      x s2 = encC l2 ->
      Exists fun N => Exists fun y => N <= 5 * n + 1 /\ IRuns xs q N o x (bsel (cmpC n l1 l2) Y Nn) y /\
        (cmpC n l1 l2 = true -> y s1 = encC (dropC n l1) /\ y s2 = encC (dropC n l2) /\ y c = []) /\
        forall i, Nat.beq i c = false -> Nat.beq i s1 = false -> Nat.beq i s2 = false -> y i = x i
  | 0, l1, l2, x, hc, h1, h2 => ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q o c Y _ _ he.i0 x hc,
      fun _ => ⟨h1, h2, hc⟩, fun _ _ _ _ => rfl⟩
  | n + 1, l1, l2, x, hc, h1, h2 => by
    have s0 := irun1_pop_cons xs q o c Y (o + 1) (o + 1) he.i0 x true (onesL n) hc
    let x1 := upd x c (onesL n)
    have a1 : x1 s1 = encC l1 := by show upd x c _ s1 = _; rw [upd_other x c s1 _ (hcd' s1 c hc1)]; exact h1
    obtain ⟨NA, xA, bA, RA, xAs1, xAk⟩ := cmpA_run xs q o c s1 s2 Y Nn he l1 x1 a1
    have b2 : xA s2 = encC l2 := by
      rw [xAk s2 (hcd' s2 s1 h12)]; show upd x c _ s2 = _; rw [upd_other x c s2 _ (hcd' s2 c hc2)]; exact h2
    obtain ⟨NB, xB, bB, RB, xBs2, xBk⟩ := cmpB_run xs q o c s1 s2 Y Nn he (hdC l1) l2 xA b2
    have kB : forall i, Nat.beq i c = false -> Nat.beq i s1 = false -> Nat.beq i s2 = false -> xB i = x i :=
      fun i i1 i2 i3 => by rw [xBk i i3, xAk i i2]; exact upd_other x c i _ i1
    have e5 : forall M, M <= 5 * n + 1 -> 1 + (NA + (NB + M)) <= 5 * (n + 1) + 1 := fun M hM => by
      have e : 5 * (n + 1) + 1 = 1 + (2 + (2 + (5 * n + 1))) := by lib_nat
      rw [e]; exact Nat.add_le_add_left (Nat.add_le_add bA (Nat.add_le_add bB hM)) 1
    cases l2 with
    | nil =>
      exact ⟨1 + (NA + (NB + 0)), xB, e5 0 (Nat.zero_le _),
        iruns_seq xs q 1 _ _ _ _ _ _ _ s0 (iruns_seq xs q NA _ _ _ _ _ _ _ RA RB),
        (fun h => nomatch h), kB⟩
    | cons c2 l2 =>
      cases hq : ceq (hdC l1) c2 with
      | false =>
        have RB' : IRuns xs q NB (stC o (hdC l1)) xA Nn xB := by
          have t : IRuns xs q NB (stC o (hdC l1)) xA (bsel (ceq (hdC l1) c2) o Nn) xB := RB
          rw [hq] at t; exact t
        have hc' : cmpC (n + 1) l1 (c2 :: l2) = false := by
          show (ceq (hdC l1) c2 && cmpC n (tlC l1) l2) = false; rw [hq]; rfl
        refine ⟨1 + (NA + (NB + 0)), xB, e5 0 (Nat.zero_le _), ?_, ?_, kB⟩
        · rw [hc']; exact iruns_seq xs q 1 _ _ _ _ _ _ _ s0 (iruns_seq xs q NA _ _ _ _ _ _ _ RA RB')
        · intro h; rw [hc'] at h; exact nomatch h
      | true =>
        have RB' : IRuns xs q NB (stC o (hdC l1)) xA o xB := by
          have t : IRuns xs q NB (stC o (hdC l1)) xA (bsel (ceq (hdC l1) c2) o Nn) xB := RB
          rw [hq] at t; exact t
        have hc' : cmpC (n + 1) l1 (c2 :: l2) = cmpC n (tlC l1) l2 := by
          show (ceq (hdC l1) c2 && cmpC n (tlC l1) l2) = _; rw [hq]; rfl
        have xBc : xB c = onesL n := by
          rw [xBk c hc2, xAk c hc1]; exact upd_same x c _
        have xBs1 : xB s1 = encC (tlC l1) := by rw [xBk s1 h12]; exact xAs1
        obtain ⟨N, y, bN, R, yok, yk⟩ := cmpC_run xs q o c s1 s2 Y Nn he h12 hc1 hc2 n (tlC l1) l2 xB xBc xBs1
          (xBs2 c2 l2 rfl hq)
        refine ⟨1 + (NA + (NB + N)), y, e5 N bN, ?_, ?_, fun i i1 i2 i3 => by rw [yk i i1 i2 i3]; exact kB i i1 i2 i3⟩
        · rw [hc']; exact iruns_seq xs q 1 _ _ _ _ _ _ _ s0 (iruns_seq xs q NA _ _ _ _ _ _ _ RA
            (iruns_seq xs q NB N _ _ _ _ _ _ RB' R))
        · intro h; rw [hc'] at h
          obtain ⟨y1, y2, y3⟩ := yok h
          rw [dropC_tl] at y1
          exact ⟨y1, y2, y3⟩

end Found.Pnp1329

#print axioms Found.Pnp1329.cmpA_run
#print axioms Found.Pnp1329.cmpB_run
#print axioms Found.Pnp1329.dropC_nil
#print axioms Found.Pnp1329.dropC_tl
#print axioms Found.Pnp1329.cmpC_run
