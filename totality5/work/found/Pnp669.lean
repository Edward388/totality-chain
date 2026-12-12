/-
  T330 piece 669. found/Pnp669 -- k steps of a register machine change only the top k bits of
  every register (route (a)-2: the second locality fact of the block argument).

  Keep k u v says u = L ++ s and v = L' ++ s with |L|, |L'| <= k: v arises from u by replacing at
  most k top bits by at most k top bits. One step keeps every register within 1 (step_keep), and
  Keep composes with added bounds (keep_comp, through the suffix comparison app_cmp), so k steps
  keep every register within k (run_keep). Together with Pnp668.run_top: a block of k steps reads
  and writes only the top k bits of each stack, and the rest stays as it was.
    * Keep; app_cmp, keep_refl, keep_mono, keep_comp, step_keep, run_keep.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp668
import lib.Semi

namespace Found.Pnp669

open Found.Pnp20 (Ins Cfg selR upd nthI popTo exec step run)
open Found.Pnp668 (app_assoc' len_app)

/-- v arises from u by replacing at most k top bits by at most k top bits. -/
def Keep (k : Nat) (u v : List Bool) : Prop :=
  Exists fun L : List Bool => Exists fun L' : List Bool => Exists fun s : List Bool =>
    u = L ++ s /\ v = L' ++ s /\ L.length <= k /\ L'.length <= k

/-- Two splittings of one list: one suffix is a suffix of the other. -/
theorem app_cmp : forall (A s B t : List Bool), A ++ s = B ++ t ->
    (Exists fun X : List Bool => t = X ++ s /\ A = B ++ X) \/
    (Exists fun Y : List Bool => s = Y ++ t /\ B = A ++ Y)
  | [], s, B, t, h => Or.inr ⟨B, h, rfl⟩
  | a :: A, s, [], t, h => Or.inl ⟨a :: A, h.symm, rfl⟩
  | a :: A, s, b :: B, t, h => by
    have h1 : a = b := (List.cons.inj h).1
    have h2 : A ++ s = B ++ t := (List.cons.inj h).2
    cases app_cmp A s B t h2 with
    | inl hx =>
      obtain ⟨X, ht, hA⟩ := hx
      exact Or.inl ⟨X, ht, by rw [hA, h1]; rfl⟩
    | inr hy =>
      obtain ⟨Y, hs, hB⟩ := hy
      exact Or.inr ⟨Y, hs, by rw [hB, h1]; rfl⟩

theorem keep_refl (k : Nat) (u : List Bool) : Keep k u u :=
  ⟨[], [], u, rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩

theorem keep_mono (a b : Nat) (hab : a <= b) (u v : List Bool) (h : Keep a u v) : Keep b u v :=
  match h with
  | ⟨L, L', s, hu, hv, hl, hl'⟩ => ⟨L, L', s, hu, hv, Nat.le_trans hl hab, Nat.le_trans hl' hab⟩

theorem add_le2 (x y a b : Nat) (hx : x <= a) (hy : y <= b) : x + y <= a + b :=
  Nat.le_trans (Nat.add_le_add_right hx y) (Nat.add_le_add_left hy a)

theorem e2 (a b : Nat) : b + a = a + b := by lib_nat

theorem keep_comp (a b : Nat) (u v w : List Bool) (h1 : Keep a u v) (h2 : Keep b v w) : Keep (a + b) u w :=
  match h1, h2 with
  | ⟨L1, L1', s1, hu, hv, l1, l1'⟩, ⟨L2, L2', s2, hv2, hw, l2, l2'⟩ =>
    match app_cmp L1' s1 L2 s2 (hv.symm.trans hv2) with
    | Or.inl ⟨X, ht, hA⟩ =>
      have hX : X.length <= a := by
        have q : L1'.length = L2.length + X.length := by rw [hA]; exact len_app L2 X
        have l := l1'
        rw [q] at l
        exact Nat.le_trans (Nat.le_add_left X.length L2.length) l
      ⟨L1, L2' ++ X, s1, hu, by rw [hw, ht, app_assoc'],
        Nat.le_trans l1 (Nat.le_add_right a b),
        by rw [len_app, <- e2 a b]; exact add_le2 _ _ b a l2' hX⟩
    | Or.inr ⟨Y, hs, hB⟩ =>
      have hY : Y.length <= b := by
        have q : L2.length = L1'.length + Y.length := by rw [hB]; exact len_app L1' Y
        have l := l2
        rw [q] at l
        exact Nat.le_trans (Nat.le_add_left Y.length L1'.length) l
      ⟨L1 ++ Y, L2', s2, by rw [hu, hs, app_assoc'], hw,
        by rw [len_app]; exact add_le2 _ _ a b l1 hY,
        Nat.le_trans l2' (Nat.le_add_left b a)⟩

theorem keep_upd (k : Nat) (x y : Nat -> List Bool) (hx : forall i, Keep k (x i) (y i)) (r : Nat)
    (v : List Bool) (hv : Keep k (x r) v) : forall i, Keep k (x i) (upd y r v i) := by
  intro i
  show Keep k (x i) (selR (Nat.beq i r) v (y i))
  cases e : Nat.beq i r with
  | true => rw [Found.Pnp668.beq_eq i r e]; exact hv
  | false => exact hx i

theorem step_keep (p : List Ins) (c : Cfg) : forall r, Keep 1 (c.regs r) ((step p c).regs r) := by
  show forall r, Keep 1 (c.regs r) ((exec c (nthI p c.pc)).regs r)
  cases nthI p c.pc with
  | none => exact fun r => keep_refl 1 _
  | some ins =>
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

/-- k steps keep every register within k. -/
theorem run_keep (p : List Ins) : forall (k : Nat) (c : Cfg) (r : Nat), Keep k (c.regs r) ((run p k c).regs r)
  | 0, c, r => keep_refl 0 _
  | k + 1, c, r => by
    have h := keep_comp 1 k _ _ _ (step_keep p c r) (run_keep p k (step p c) r)
    rw [e2 k 1] at h
    exact h

end Found.Pnp669

#print axioms Found.Pnp669.app_cmp
#print axioms Found.Pnp669.keep_refl
#print axioms Found.Pnp669.keep_mono
#print axioms Found.Pnp669.add_le2
#print axioms Found.Pnp669.e2
#print axioms Found.Pnp669.keep_comp
#print axioms Found.Pnp669.keep_upd
#print axioms Found.Pnp669.step_keep
#print axioms Found.Pnp669.run_keep
