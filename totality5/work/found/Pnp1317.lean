/-
  T330 piece 1317. found/Pnp1317 -- decoding stored cells onto a register (route (a)-2, step (viii),
  PNP_MAP note 91 progress 44, part (c5): the node values of the block skeleton are lists of cells
  (Option Bool), and a window register is mkL of its cells (Pnp738: oB of each cell, the last cell on
  top). The checker stores a cell list in two bits per cell (encC: none = 00, some b = 1b). The gadget
  DecAt q o s d e is seven instructions: pop the tag, pop the second bit, push oB of the cell on d.
  dec_run: from encC l ++ rest in s it ends at e when rest is empty, with d = rA (mapB l) ld (the
  cells pushed in order, so the last cell is on top), within 4 |l| + 1 steps, keeping the other
  registers).

  encC, mapB, DecAt; dec_run.
    * encC, DecAt; dec_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1294
import found.Pnp738

namespace Found.Pnp1317

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (rA)
open Found.Pnp738 (oB)

/-- Two bits per cell: none = 00, some b = 1 b. -/
def encC : List (Option Bool) -> List Bool
  | [] => []
  | none :: l => false :: false :: encC l
  | some b :: l => true :: b :: encC l

def mapB : List (Option Bool) -> List Bool
  | [] => []
  | c :: l => oB c :: mapB l

structure DecAt (q : List IIns) (o s d e : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop s e (o + 1) (o + 2)))
  i1 : inthI q (o + 1) = some (.base (.pop s e (o + 3) (o + 3)))
  i2 : inthI q (o + 2) = some (.base (.pop s e (o + 3) (o + 5)))
  i3 : inthI q (o + 3) = some (.base (.push d false))
  i4 : inthI q (o + 4) = some (.base (.jmp o))
  i5 : inthI q (o + 5) = some (.base (.push d true))
  i6 : inthI q (o + 6) = some (.base (.jmp o))

/-- Decoding a cell list. -/
theorem dec_run (xs : List (List Bool)) (q : List IIns) (o s d e : Nat) (he : DecAt q o s d e)
    (hsd : Nat.beq s d = false) :
    forall (l : List (Option Bool)) (ld : List Bool) (x : Nat -> List Bool), x s = encC l -> x d = ld ->
      Exists fun N => Exists fun y => N <= 4 * l.length + 1 /\ IRuns xs q N o x e y /\
        y s = [] /\ y d = rA (mapB l) ld /\ forall i, Nat.beq i s = false -> Nat.beq i d = false -> y i = x i
  | [], ld, x, hs, hd => ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q o s e (o + 1) (o + 2) he.i0 x hs, hs, hd,
      fun _ _ _ => rfl⟩
  | c :: l, ld, x, hs, hd => by
    have hds : Nat.beq d s = false := hcd' d s hsd
    let tg : Bool := match c with | none => false | some _ => true
    let bt : Bool := match c with | none => false | some b => b
    have hs' : x s = tg :: bt :: encC l := by
      rw [hs]; cases c with
      | none => rfl
      | some b => rfl
    have s1 := irun1_pop_cons xs q o s e (o + 1) (o + 2) he.i0 x tg (bt :: encC l) hs'
    let x1 := upd x s (bt :: encC l)
    have b1 : x1 s = bt :: encC l := upd_same x s _
    let x2 := upd x1 s (encC l)
    have d2 : x2 d = ld := by
      show upd x1 s _ d = ld; rw [upd_other x1 s d _ hds]
      show upd x s _ d = ld; rw [upd_other x s d _ hds]; exact hd
    let x3 := upd x2 d (oB c :: ld)
    have s3 : x3 s = encC l := by
      show upd x2 d _ s = _; rw [upd_other x2 d s _ hsd]; exact upd_same x1 s _
    have d3 : x3 d = oB c :: ld := upd_same x2 d _
    have k3 : forall i, Nat.beq i s = false -> Nat.beq i d = false -> x3 i = x i := fun i h1 h2 => by
      show upd x2 d _ i = x i; rw [upd_other x2 d i _ h2]
      show upd x1 s _ i = x i; rw [upd_other x1 s i _ h1]; exact upd_other x s i _ h1
    have mid : IRuns xs q (1 + (1 + (1 + 1))) o x o x3 := by
      cases c with
      | none =>
        have s2 := irun1_pop_cons xs q (o + 1) s e (o + 3) (o + 3) he.i1 x1 false (encC l) b1
        have s4 := irun1_push xs q (o + 3) d false he.i3 x2
        rw [d2] at s4
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
          (iruns_seq xs q 1 1 _ _ _ _ _ _ s4 (irun1_jmp xs q (o + 4) o he.i4 x3)))
      | some b =>
        cases b with
        | false =>
          have s2 := irun1_pop_cons xs q (o + 2) s e (o + 3) (o + 5) he.i2 x1 false (encC l) b1
          have s4 := irun1_push xs q (o + 3) d false he.i3 x2
          rw [d2] at s4
          exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
            (iruns_seq xs q 1 1 _ _ _ _ _ _ s4 (irun1_jmp xs q (o + 4) o he.i4 x3)))
        | true =>
          have s2 := irun1_pop_cons xs q (o + 2) s e (o + 3) (o + 5) he.i2 x1 true (encC l) b1
          have s4 := irun1_push xs q (o + 5) d true he.i5 x2
          rw [d2] at s4
          exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
            (iruns_seq xs q 1 1 _ _ _ _ _ _ s4 (irun1_jmp xs q (o + 6) o he.i6 x3)))
    obtain ⟨N, y, hN, R, ys, yd, yk⟩ := dec_run xs q o s d e he hsd l (oB c :: ld) x3 s3 d3
    refine ⟨(1 + (1 + (1 + 1))) + N, y, ?_, iruns_seq xs q _ N _ _ _ _ _ _ mid R,
      ys, yd, fun i h1 h2 => by rw [yk i h1 h2]; exact k3 i h1 h2⟩
    have e : 4 * (l.length + 1) + 1 = 4 + (4 * l.length + 1) := by lib_nat
    show 4 + N <= 4 * (l.length + 1) + 1
    rw [e]; exact Nat.add_le_add_left hN 4

end Found.Pnp1317

#print axioms Found.Pnp1317.dec_run
