/-
  T330 piece 1318. found/Pnp1318 -- counted cell reads (route (a)-2, step (viii), PNP_MAP note 91
  progress 44, part (c5): a window register takes a run of cells of a stored node value starting at
  an offset, and a cell past the end of the value reads as none (nthC), so as false after oB. Two
  gadgets with a unary counter c: SkipCAt q o c s e (five instructions) drops k cells (skipC_run:
  s = encC (dropC k l) after, within 3 k + 1 steps), and DecNAt q o c s d e (eight instructions)
  decodes n cells, pushing false for a missing one (decN_run: d = rA (decL n l) ld and
  s = encC (dropC n l) after, within 5 n + 1 steps); decL n l lists oB of the cells 0 .. n - 1).

  dropC, decL, SkipCAt, DecNAt; bsel_same, e3, e5, skipC_run, decN_run.
    * dropC, decL, SkipCAt, DecNAt; skipC_run, decN_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1317

namespace Found.Pnp1318

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (rA)
open Found.Pnp738 (oB)
open Found.Pnp1317 (encC)

def dropC : Nat -> List (Option Bool) -> List (Option Bool)
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => dropC n l

/-- oB of cells 0 .. n - 1, a missing cell giving false. -/
def decL : Nat -> List (Option Bool) -> List Bool
  | 0, _ => []
  | n + 1, [] => false :: decL n []
  | n + 1, c :: l => oB c :: decL n l

structure SkipCAt (q : List IIns) (o c s e : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop c e (o + 1) (o + 1)))
  i1 : inthI q (o + 1) = some (.base (.pop s o (o + 2) (o + 2)))
  i2 : inthI q (o + 2) = some (.base (.pop s o o o))

structure DecNAt (q : List IIns) (o c s d e : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop c e (o + 1) (o + 1)))
  i1 : inthI q (o + 1) = some (.base (.pop s (o + 4) (o + 2) (o + 3)))
  i2 : inthI q (o + 2) = some (.base (.pop s (o + 4) (o + 4) (o + 4)))
  i3 : inthI q (o + 3) = some (.base (.pop s (o + 4) (o + 4) (o + 6)))
  i4 : inthI q (o + 4) = some (.base (.push d false))
  i5 : inthI q (o + 5) = some (.base (.jmp o))
  i6 : inthI q (o + 6) = some (.base (.push d true))
  i7 : inthI q (o + 7) = some (.base (.jmp o))

theorem bsel_same (b : Bool) (a : Nat) : Found.Pnp70.bsel b a a = a := by
  cases b <;> rfl

theorem e3 (n N : Nat) (h : N <= 3 * n + 1) (k : Nat) (hk : k <= 3) : k + N <= 3 * (n + 1) + 1 := by
  have e : 3 * (n + 1) + 1 = 3 + (3 * n + 1) := by lib_nat
  rw [e]; exact Nat.add_le_add hk h

theorem e5 (n N : Nat) (h : N <= 5 * n + 1) (k : Nat) (hk : k <= 5) : k + N <= 5 * (n + 1) + 1 := by
  have e : 5 * (n + 1) + 1 = 5 + (5 * n + 1) := by lib_nat
  rw [e]; exact Nat.add_le_add hk h

/-- Skipping k cells. -/
theorem skipC_run (xs : List (List Bool)) (q : List IIns) (o c s e : Nat) (he : SkipCAt q o c s e)
    (hcs : Nat.beq c s = false) :
    forall (k : Nat) (l : List (Option Bool)) (x : Nat -> List Bool), x c = onesL k -> x s = encC l ->
      Exists fun N => Exists fun y => N <= 3 * k + 1 /\ IRuns xs q N o x e y /\
        y c = [] /\ y s = encC (dropC k l) /\ forall i, Nat.beq i c = false -> Nat.beq i s = false -> y i = x i
  | 0, l, x, hc, hs => ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q o c e (o + 1) (o + 1) he.i0 x hc, hc, hs,
      fun _ _ _ => rfl⟩
  | k + 1, l, x, hc, hs => by
    have hsc : Nat.beq s c = false := hcd' s c hcs
    have s1 := irun1_pop_cons xs q o c e (o + 1) (o + 1) he.i0 x true (onesL k) hc
    let x1 := upd x c (onesL k)
    have c1 : x1 c = onesL k := upd_same x c _
    have b1 : x1 s = encC l := by show upd x c _ s = _; rw [upd_other x c s _ hsc]; exact hs
    have k1 : forall i, Nat.beq i c = false -> x1 i = x i := fun i h1 => upd_other x c i _ h1
    cases l with
    | nil =>
      have s2 := irun1_pop_nil xs q (o + 1) s o (o + 2) (o + 2) he.i1 x1 b1
      obtain ⟨N, y, hN, R, yc, ys, yk⟩ := skipC_run xs q o c s e he hcs k [] x1 c1 b1
      refine ⟨(1 + 1) + N, y, e3 k N hN _ (Nat.le_of_ble_eq_true rfl),
        iruns_seq xs q (1 + 1) N _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2) R, yc, ?_, ?_⟩
      · rw [ys]
        exact congrArg encC (show dropC k [] = dropC (k + 1) [] from
          (match k with | 0 => rfl | _ + 1 => rfl))
      · intro i h1 h2; rw [yk i h1 h2]; exact k1 i h1
    | cons cl l =>
      let tg : Bool := match cl with | none => false | some _ => true
      let bt : Bool := match cl with | none => false | some b => b
      have hs' : x1 s = tg :: bt :: encC l := by
        rw [b1]; cases cl with
        | none => rfl
        | some b => rfl
      have s2 := irun1_pop_cons xs q (o + 1) s o (o + 2) (o + 2) he.i1 x1 tg (bt :: encC l) hs'
      have s2' : IRuns xs q 1 (o + 1) x1 (o + 2) (upd x1 s (bt :: encC l)) := by
        rw [bsel_same] at s2; exact s2
      let x2 := upd x1 s (bt :: encC l)
      have s3 := irun1_pop_cons xs q (o + 2) s o o o he.i2 x2 bt (encC l) (upd_same x1 s _)
      have s3' : IRuns xs q 1 (o + 2) x2 o (upd x2 s (encC l)) := by
        rw [bsel_same] at s3; exact s3
      let x3 := upd x2 s (encC l)
      have c3 : x3 c = onesL k := by
        show upd x2 s _ c = _; rw [upd_other x2 s c _ hcs]
        show upd x1 s _ c = _; rw [upd_other x1 s c _ hcs]; exact c1
      have k3 : forall i, Nat.beq i c = false -> Nat.beq i s = false -> x3 i = x i := fun i h1 h2 => by
        show upd x2 s _ i = x i; rw [upd_other x2 s i _ h2]
        show upd x1 s _ i = x i; rw [upd_other x1 s i _ h2]; exact k1 i h1
      obtain ⟨N, y, hN, R, yc, ys, yk⟩ := skipC_run xs q o c s e he hcs k l x3 c3 (upd_same x2 s _)
      exact ⟨(1 + (1 + 1)) + N, y, e3 k N hN _ (Nat.le_refl 3),
        iruns_seq xs q _ N _ _ _ _ _ _ (iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2' s3')) R,
        yc, ys, fun i h1 h2 => by rw [yk i h1 h2]; exact k3 i h1 h2⟩

/-- Decoding n cells. -/
theorem decN_run (xs : List (List Bool)) (q : List IIns) (o c s d e : Nat) (he : DecNAt q o c s d e)
    (hcs : Nat.beq c s = false) (hcd : Nat.beq c d = false) (hsd : Nat.beq s d = false) :
    forall (n : Nat) (l : List (Option Bool)) (ld : List Bool) (x : Nat -> List Bool), x c = onesL n ->
      x s = encC l -> x d = ld ->
      Exists fun N => Exists fun y => N <= 5 * n + 1 /\ IRuns xs q N o x e y /\
        y c = [] /\ y s = encC (dropC n l) /\ y d = rA (decL n l) ld /\
        forall i, Nat.beq i c = false -> Nat.beq i s = false -> Nat.beq i d = false -> y i = x i
  | 0, l, ld, x, hc, hs, hd => ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q o c e (o + 1) (o + 1) he.i0 x hc, hc, hs, hd,
      fun _ _ _ _ => rfl⟩
  | n + 1, l, ld, x, hc, hs, hd => by
    have hsc : Nat.beq s c = false := hcd' s c hcs
    have hdc : Nat.beq d c = false := hcd' d c hcd
    have hds : Nat.beq d s = false := hcd' d s hsd
    have s1 := irun1_pop_cons xs q o c e (o + 1) (o + 1) he.i0 x true (onesL n) hc
    let x1 := upd x c (onesL n)
    have c1 : x1 c = onesL n := upd_same x c _
    have b1 : x1 s = encC l := by show upd x c _ s = _; rw [upd_other x c s _ hsc]; exact hs
    have d1 : x1 d = ld := by show upd x c _ d = _; rw [upd_other x c d _ hdc]; exact hd
    have k1 : forall i, Nat.beq i c = false -> x1 i = x i := fun i h1 => upd_other x c i _ h1
    cases l with
    | nil =>
      have s2 := irun1_pop_nil xs q (o + 1) s (o + 4) (o + 2) (o + 3) he.i1 x1 b1
      have s4 := irun1_push xs q (o + 4) d false he.i4 x1
      rw [d1] at s4
      let x3 := upd x1 d (false :: ld)
      have s5 := irun1_jmp xs q (o + 5) o he.i5 x3
      have c3 : x3 c = onesL n := by show upd x1 d _ c = _; rw [upd_other x1 d c _ hcd]; exact c1
      have b3 : x3 s = encC [] := by show upd x1 d _ s = _; rw [upd_other x1 d s _ hsd]; exact b1
      obtain ⟨N, y, hN, R, yc, ys, yd, yk⟩ := decN_run xs q o c s d e he hcs hcd hsd n [] (false :: ld) x3 c3 b3
        (upd_same x1 d _)
      refine ⟨(1 + (1 + (1 + 1))) + N, y, e5 n N hN _ (Nat.le_of_ble_eq_true rfl),
        iruns_seq xs q _ N _ _ _ _ _ _ (iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
          (iruns_seq xs q 1 1 _ _ _ _ _ _ s4 s5))) R, yc, ?_, yd, ?_⟩
      · rw [ys]
        exact congrArg encC (show dropC n [] = dropC (n + 1) [] from
          (match n with | 0 => rfl | _ + 1 => rfl))
      · intro i h1 h2 h3; rw [yk i h1 h2 h3]
        show upd x1 d _ i = x i; rw [upd_other x1 d i _ h3]; exact k1 i h1
    | cons cl l =>
      let tg : Bool := match cl with | none => false | some _ => true
      let bt : Bool := match cl with | none => false | some b => b
      have hs' : x1 s = tg :: bt :: encC l := by
        rw [b1]; cases cl with
        | none => rfl
        | some b => rfl
      have s2 := irun1_pop_cons xs q (o + 1) s (o + 4) (o + 2) (o + 3) he.i1 x1 tg (bt :: encC l) hs'
      let x2 := upd x1 s (bt :: encC l)
      have b2 : x2 s = bt :: encC l := upd_same x1 s _
      let x3 := upd x2 s (encC l)
      have d3 : x3 d = ld := by
        show upd x2 s _ d = _; rw [upd_other x2 s d _ hds]
        show upd x1 s _ d = _; rw [upd_other x1 s d _ hds]; exact d1
      let x4 := upd x3 d (oB cl :: ld)
      have c4 : x4 c = onesL n := by
        show upd x3 d _ c = _; rw [upd_other x3 d c _ hcd]
        show upd x2 s _ c = _; rw [upd_other x2 s c _ hcs]
        show upd x1 s _ c = _; rw [upd_other x1 s c _ hcs]; exact c1
      have b4 : x4 s = encC l := by show upd x3 d _ s = _; rw [upd_other x3 d s _ hsd]; exact upd_same x2 s _
      have k4 : forall i, Nat.beq i c = false -> Nat.beq i s = false -> Nat.beq i d = false -> x4 i = x i :=
        fun i h1 h2 h3 => by
          show upd x3 d _ i = x i; rw [upd_other x3 d i _ h3]
          show upd x2 s _ i = x i; rw [upd_other x2 s i _ h2]
          show upd x1 s _ i = x i; rw [upd_other x1 s i _ h2]; exact k1 i h1
      have mid : IRuns xs q (1 + (1 + (1 + (1 + 1)))) o x o x4 := by
        cases cl with
        | none =>
          have s3 := irun1_pop_cons xs q (o + 2) s (o + 4) (o + 4) (o + 4) he.i2 x2 false (encC l) b2
          have s4 := irun1_push xs q (o + 4) d false he.i4 x3
          rw [d3] at s4
          exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2 (iruns_seq xs q 1 _ _ _ _ _ _ _ s3
            (iruns_seq xs q 1 1 _ _ _ _ _ _ s4 (irun1_jmp xs q (o + 5) o he.i5 x4))))
        | some b =>
          cases b with
          | false =>
            have s3 := irun1_pop_cons xs q (o + 3) s (o + 4) (o + 4) (o + 6) he.i3 x2 false (encC l) b2
            have s4 := irun1_push xs q (o + 4) d false he.i4 x3
            rw [d3] at s4
            exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2 (iruns_seq xs q 1 _ _ _ _ _ _ _ s3
              (iruns_seq xs q 1 1 _ _ _ _ _ _ s4 (irun1_jmp xs q (o + 5) o he.i5 x4))))
          | true =>
            have s3 := irun1_pop_cons xs q (o + 3) s (o + 4) (o + 4) (o + 6) he.i3 x2 true (encC l) b2
            have s4 := irun1_push xs q (o + 6) d true he.i6 x3
            rw [d3] at s4
            exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2 (iruns_seq xs q 1 _ _ _ _ _ _ _ s3
              (iruns_seq xs q 1 1 _ _ _ _ _ _ s4 (irun1_jmp xs q (o + 7) o he.i7 x4))))
      obtain ⟨N, y, hN, R, yc, ys, yd, yk⟩ := decN_run xs q o c s d e he hcs hcd hsd n l (oB cl :: ld) x4 c4 b4
        (upd_same x3 d _)
      exact ⟨(1 + (1 + (1 + (1 + 1)))) + N, y, e5 n N hN _ (Nat.le_refl 5), iruns_seq xs q _ N _ _ _ _ _ _ mid R, yc, ys, yd,
        fun i h1 h2 h3 => by rw [yk i h1 h2 h3]; exact k4 i h1 h2 h3⟩

end Found.Pnp1318

#print axioms Found.Pnp1318.bsel_same
#print axioms Found.Pnp1318.e3
#print axioms Found.Pnp1318.e5
#print axioms Found.Pnp1318.skipC_run
#print axioms Found.Pnp1318.decN_run
