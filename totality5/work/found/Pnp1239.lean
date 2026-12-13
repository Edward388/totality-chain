/-
  T330 piece 1239. found/Pnp1239 -- cells of the short-read machine stay while blocks start high
  above them (route (a)-2, step (viii), PNP_MAP note 91 progress 29: Pnp669 run_keep, Pnp672
  run_cell, Pnp673 cells_stay/cells_from and Pnp674 seg_from for the short-read machine of
  Pnp1237. A read changes no register, so each step keeps every register within one bit
  (step_keepW), k steps within k (run_keepW), and a cell below the height minus k is unchanged
  (run_cellW). With blocks of b steps and segments of s >= b cells, a segment that the blocks w + 1,
  ..., w + n stay away from (AwayS: the register is at least s*seg + 2s high) keeps its cells
  (seg_fromW)).

  e2, step_keepW, run_keepW, run_cellW, cells_stayW, cells_fromW, AwayS, away_cellS, seg_fromW.
    * AwayS; run_keepW, run_cellW, seg_fromW.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1238
import found.Pnp674

namespace Found.Pnp1239

open Found.Pnp20 (Cfg exec popTo)
open Found.Pnp774 (IIns inthI)
open Found.Pnp669 (Keep keep_refl keep_comp keep_upd)
open Found.Pnp672 (cellB keep_cell)
open Found.Pnp1237 (outW iexecW istepW irunW)
open Found.Pnp1238 (irunW_add)

theorem e2 (a b : Nat) : b + a = a + b := Nat.add_comm b a

/-- One short-read step keeps every register within one bit. -/
theorem step_keepW (m : Nat) (xs : List (List Bool)) (p : List IIns) (c : Cfg) :
    forall r, Keep 1 (c.regs r) ((istepW m xs p c).regs r) := by
  show forall r, Keep 1 (c.regs r) ((iexecW m xs c (inthI p c.pc)).regs r)
  cases inthI p c.pc with
  | none => exact fun r => keep_refl 1 _
  | some ins =>
    cases ins with
    | base ins =>
      show forall r, Keep 1 (c.regs r) ((exec c (some ins)).regs r)
      cases ins with
      | push r b =>
        exact keep_upd 1 c.regs c.regs (fun i => keep_refl 1 _) r (b :: c.regs r)
          ⟨[], [b], c.regs r, rfl, rfl, Nat.zero_le _, Nat.le_refl _⟩
      | jmp l => exact fun r => keep_refl 1 _
      | pop r e z o =>
        show forall i, Keep 1 (c.regs i) ((popTo c r e z o (c.regs r)).regs i)
        cases ec : c.regs r with
        | nil => exact fun i => keep_refl 1 _
        | cons a u =>
          have hv : Keep 1 (c.regs r) u := ⟨[a], [], u, ec, rfl, Nat.le_refl _, Nat.zero_le _⟩
          cases a with
          | false => exact keep_upd 1 c.regs c.regs (fun i => keep_refl 1 _) r u hv
          | true => exact keep_upd 1 c.regs c.regs (fun i => keep_refl 1 _) r u hv
    | rdx k i e z o =>
      show forall r, Keep 1 (c.regs r) ((match outW m xs c.regs k i with
          | none => Cfg.mk e c.regs
          | some false => Cfg.mk z c.regs
          | some true => Cfg.mk o c.regs).regs r)
      cases outW m xs c.regs k i with
      | none => exact fun r => keep_refl 1 _
      | some b =>
        cases b with
        | false => exact fun r => keep_refl 1 _
        | true => exact fun r => keep_refl 1 _

/-- k steps keep every register within k. -/
theorem run_keepW (m : Nat) (xs : List (List Bool)) (p : List IIns) :
    forall (k : Nat) (c : Cfg) (r : Nat), Keep k (c.regs r) ((irunW m xs p k c).regs r)
  | 0, c, _ => keep_refl 0 _
  | k + 1, c, r => by
    have h := keep_comp 1 k _ _ _ (step_keepW m xs p c r) (run_keepW m xs p k (istepW m xs p c) r)
    rw [e2 k 1] at h
    exact h

/-- After k steps every register keeps its cells below its height minus k. -/
theorem run_cellW (m : Nat) (xs : List (List Bool)) (p : List IIns) (k : Nat) (c : Cfg) (r i : Nat)
    (hi : i + k < (c.regs r).length) : cellB (c.regs r) i = cellB ((irunW m xs p k c).regs r) i :=
  keep_cell k _ _ (run_keepW m xs p k c r) i hi

/-- While every block starts higher than i + b, cell i does not change. -/
theorem cells_stayW (m : Nat) (xs : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (r i : Nat) :
    forall n : Nat, (forall q, q < n -> i + b < ((irunW m xs p (b * q) c).regs r).length) ->
    cellB (c.regs r) i = cellB ((irunW m xs p (b * n) c).regs r) i
  | 0, _ => rfl
  | n + 1, h => by
    have ih := cells_stayW m xs p b c r i n (fun q hq => h q (Nat.lt_succ_of_lt hq))
    have e : irunW m xs p (b * (n + 1)) c = irunW m xs p b (irunW m xs p (b * n) c) :=
      irunW_add m xs p (b * n) b c
    rw [e, ih]
    exact run_cellW m xs p b (irunW m xs p (b * n) c) r i (h n (Nat.lt_succ_self n))

/-- The same from the start of block w. -/
theorem cells_fromW (m : Nat) (xs : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg)
    (r i w : Nat) (n : Nat) (h : forall q, q < n -> i + b < ((irunW m xs p (b * (w + q)) c).regs r).length) :
    cellB ((irunW m xs p (b * w) c).regs r) i = cellB ((irunW m xs p (b * (w + n)) c).regs r) i := by
  have q := cells_stayW m xs p b (irunW m xs p (b * w) c) r i n (fun q hq => by
    have e : irunW m xs p (b * q) (irunW m xs p (b * w) c) = irunW m xs p (b * (w + q)) c := by
      rw [<- irunW_add, Found.Pnp673.md]
    rw [e]
    exact h q hq)
  have e2 : irunW m xs p (b * n) (irunW m xs p (b * w) c) = irunW m xs p (b * (w + n)) c := by
    rw [<- irunW_add, Found.Pnp673.md]
  rw [e2] at q
  exact q

/-- The block starting with configuration c stays away from segment g (segments of s cells). -/
def AwayS (s g r : Nat) (c : Cfg) : Prop := g * s + s + s <= (c.regs r).length

theorem away_cellS (b s g r i : Nat) (hb : b <= s) (c : Cfg) (hi : i < g * s + s) (h : AwayS s g r c) :
    i + b < (c.regs r).length :=
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add_left hb i) (Nat.add_lt_add_right hi s)) h

/-- If blocks w + 1, ..., w + n stay away from segment g, its cells after block w are its cells at
    the start of block w + 1 + n. -/
theorem seg_fromW (m : Nat) (xs : List (List Bool)) (p : List IIns) (b s : Nat) (hb : b <= s)
    (c : Cfg) (r g w n : Nat) (h : forall q, q < n -> AwayS s g r (irunW m xs p (b * (w + 1 + q)) c))
    (i : Nat) (hi : i < g * s + s) :
    cellB ((irunW m xs p (b * (w + 1)) c).regs r) i = cellB ((irunW m xs p (b * (w + 1 + n)) c).regs r) i :=
  cells_fromW m xs p b c r i (w + 1) n (fun q hq => away_cellS b s g r i hb _ hi (h q hq))

end Found.Pnp1239

#print axioms Found.Pnp1239.e2
#print axioms Found.Pnp1239.step_keepW
#print axioms Found.Pnp1239.run_keepW
#print axioms Found.Pnp1239.run_cellW
#print axioms Found.Pnp1239.cells_stayW
#print axioms Found.Pnp1239.cells_fromW
#print axioms Found.Pnp1239.away_cellS
#print axioms Found.Pnp1239.seg_fromW
