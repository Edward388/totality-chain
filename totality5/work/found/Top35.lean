/-
  T193 (topological), part 35. found/Top35 — heights for realizing an
  interchange step: interpolated heights stay admissible; in the standard
  column drawing every node sits at the height of its level number; the
  heights with the second box lowered to just above the previous layer are
  admissible for the interchanged list.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top34

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

theorem lin_const' (c t : F.K) : lin F c c t = c := by unfold lin; lib_ring

/-- interpolated admissible heights are admissible -/
theorem hh_lin {N : Nat} {s0 s1 : F.K} {h h2 : Nat → F.K} (a : HH N s0 s1 h) (b : HH N s0 s1 h2) {t : F.K} (ht : In01 F t) :
    HH N s0 s1 (fun j => lin F (h j) (h2 j) t) :=
  ⟨a.s01, fun j hj => by have := lin_lt F (a.lo j hj) (b.lo j hj) ht; rw [lin_const'] at this; exact this,
   fun j hj => by have := lin_lt F (a.hi j hj) (b.hi j hj) ht; rw [lin_const'] at this; exact this,
   fun i j hij hj => lin_lt F (a.mono i j hij hj) (b.mono i j hij hj) ht⟩

theorem natF_le {i j : Nat} (h : i ≤ j) : le F (natF F i) (natF F j) :=
  match Nat.lt_or_ge i j with
  | .inl l => .inl (natF_lt i j l)
  | .inr g => .inr (by rw [Nat.le_antisymm h g])

/-- comparisons of the heights natF are comparisons of numbers -/
theorem natF_lt_inv {i j : Nat} (h : F.lt (natF F i) (natF F j)) : i < j :=
  match Nat.lt_or_ge i j with
  | .inl l => l
  | .inr g => absurd h (fun l => (natF_le (F := F) g).elim (fun l2 => lt_asymm F l l2) (fun e => F.irr _ (by rw [e] at l; exact l)))

theorem natF_inj {i j : Nat} (h : natF F i = natF F j) : i = j :=
  match Nat.lt_or_ge i j with
  | .inl l => absurd h (lt_ne F (natF_lt i j l))
  | .inr g => match Nat.lt_or_ge j i with
    | .inl l => absurd h.symm (lt_ne F (natF_lt j i l))
    | .inr g2 => Nat.le_antisymm g2 g

/-- the level number of a node of a column drawing -/
def lvl (A : Ob) (D : List (Ly S)) (k : Nat) : Nat := ncase A D k (fun _ => 0) (fun j _ => j + 1) (fun _ => D.length + 1)

theorem py_std (A : Ob) (D : List (Ly S)) (ξ : Nat × Nat → F.K) (lo hi : Nat → F.K) (k : Nat) :
    (col A D (natF F 0) (natF F (D.length + 1)) (fun j => natF F (j + 1)) ξ lo hi).py k = natF F (lvl A D k) := by
  unfold lvl
  match ncases A D k with
  | .inl h1 => rw [py_src A D _ _ _ ξ lo hi h1, nc_src A D _ _ _ h1]
  | .inr (.inl ⟨j, l, hl, e1⟩) => subst e1; rw [py_box A D _ _ _ ξ lo hi hl, nc_box A D _ _ _ hl]
  | .inr (.inr ⟨s, e1⟩) => subst e1; rw [py_snk A D _ _ _ ξ lo hi, nc_snk A D]

/-- a node at level j + 1 ≤ the number of layers is the box of layer j -/
theorem lvl_box (A : Ob) (D : List (Ly S)) {k j : Nat} (hj : j < D.length) (h : lvl A D k = j + 1) : k = A.length + j := by
  unfold lvl at h
  match ncases A D k with
  | .inl h1 => rw [nc_src A D _ _ _ h1] at h; exact absurd h (fun e => Nat.noConfusion e)
  | .inr (.inl ⟨j', l, hl, e1⟩) =>
    subst e1; rw [nc_box A D _ _ _ hl] at h
    rw [Nat.succ.inj h]
  | .inr (.inr ⟨s, e1⟩) =>
    subst e1; rw [nc_snk A D] at h
    exact absurd (Nat.succ.inj h) (fun e => Nat.lt_irrefl _ (by rw [e] at hj; exact hj))

theorem lvl_le (A : Ob) (D : List (Ly S)) (k : Nat) : lvl A D k ≤ D.length + 1 := by
  unfold lvl
  match ncases A D k with
  | .inl h1 => rw [nc_src A D _ _ _ h1]; exact Nat.zero_le _
  | .inr (.inl ⟨j, l, hl, e1⟩) => subst e1; rw [nc_box A D _ _ _ hl]; exact Nat.succ_le_succ (Nat.le_of_lt (lget_some_lt D j hl))
  | .inr (.inr ⟨s, e1⟩) => subst e1; rw [nc_snk A D]; exact Nat.le_refl _

theorem lvl_boxv (A : Ob) (D : List (Ly S)) (j : Nat) {l : Ly S} (hl : lget D j = some l) : lvl A D (A.length + j) = j + 1 := by
  unfold lvl; rw [nc_box A D _ _ _ hl]

/-! ## the lowered heights -/

/-- the height just above level i (between i and i + 1) -/
def vlow (F : OF) (i : Nat) : F.K := mid (natF F i) (natF F (i + 1))

theorem vlow_in (i : Nat) : F.lt (natF F i) (vlow F i) ∧ F.lt (vlow F i) (natF F (i + 1)) := mid_in (natF_step i)

/-- standard heights except layer i + 1 lowered to just above level i -/
def hlow (F : OF) (i : Nat) (j : Nat) : F.K :=
  match Nat.decEq j (i + 1) with
  | isTrue _ => vlow F i
  | isFalse _ => natF F (j + 1)

theorem hlow_ne {i j : Nat} (h : j ≠ i + 1) : hlow F i j = natF F (j + 1) := by
  unfold hlow
  match Nat.decEq j (i + 1) with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl

theorem hlow_eq (i : Nat) : hlow F i (i + 1) = vlow F i := by
  unfold hlow
  match Nat.decEq (i + 1) (i + 1) with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

/-- after the exchange, the lowered box comes first: admissible heights for the interchanged list -/
theorem hh_low {N i : Nat} : HH N (natF F 0) (natF F (N + 1)) (fun j => hlow F i (tau i j)) := by
  have val : ∀ j, (j = i ∧ hlow F i (tau i j) = vlow F i) ∨ (j = i + 1 ∧ hlow F i (tau i j) = natF F (i + 1)) ∨
      (j ≠ i ∧ j ≠ i + 1 ∧ hlow F i (tau i j) = natF F (j + 1)) := fun j =>
    match Nat.decEq j i with
    | isTrue e => .inl ⟨e, by rw [e, tau_s, hlow_eq]⟩
    | isFalse n1 => match Nat.decEq j (i + 1) with
      | isTrue e => .inr (.inl ⟨e, by rw [e, tau_s1, hlow_ne (Nat.ne_of_lt (Nat.lt_succ_self i))]⟩)
      | isFalse n2 => .inr (.inr ⟨n1, n2, by rw [tau_o n1 n2, hlow_ne n2]⟩)
  have vb := vlow_in (F := F) i
  have top : ∀ j, j < N → F.lt (natF F (j + 1)) (natF F (N + 1)) := fun j hj => natF_lt _ _ (Nat.succ_lt_succ hj)
  refine ⟨natF_lt _ _ (Nat.zero_lt_succ _), fun j _ => ?_, fun j hj => ?_, fun a b hab hb => ?_⟩
  · match val j with
    | .inl ⟨_, e⟩ => rw [e]; exact lt_of_le_of_lt F (natF_le (Nat.zero_le _)) vb.1
    | .inr (.inl ⟨_, e⟩) => rw [e]; exact natF_lt _ _ (Nat.zero_lt_succ _)
    | .inr (.inr ⟨_, _, e⟩) => rw [e]; exact natF_lt _ _ (Nat.zero_lt_succ _)
  · match val j with
    | .inl ⟨e0, e⟩ => rw [e]; rw [e0] at hj; exact F.trans _ _ _ vb.2 (top i hj)
    | .inr (.inl ⟨e0, e⟩) => rw [e]; rw [e0] at hj; exact top i (Nat.lt_trans (Nat.lt_succ_self i) hj)
    | .inr (.inr ⟨_, _, e⟩) => rw [e]; exact top j hj
  · match val a, val b with
    | .inl ⟨ea, e1⟩, .inl ⟨eb, _⟩ => rw [ea, eb] at hab; exact absurd hab (Nat.lt_irrefl _)
    | .inl ⟨_, e1⟩, .inr (.inl ⟨_, e2⟩) => rw [e1, e2]; exact vb.2
    | .inl ⟨ea, e1⟩, .inr (.inr ⟨n1, n2, e2⟩) =>
      rw [e1, e2]; rw [ea] at hab
      exact F.trans _ _ _ vb.2 (natF_lt _ _ (Nat.succ_lt_succ hab))
    | .inr (.inl ⟨ea, _⟩), .inl ⟨eb, _⟩ => rw [ea, eb] at hab; exact absurd (Nat.lt_trans (Nat.lt_succ_self i) hab) (Nat.lt_irrefl _)
    | .inr (.inl ⟨ea, _⟩), .inr (.inl ⟨eb, _⟩) => rw [ea, eb] at hab; exact absurd hab (Nat.lt_irrefl _)
    | .inr (.inl ⟨ea, e1⟩), .inr (.inr ⟨_, _, e2⟩) =>
      rw [e1, e2]; rw [ea] at hab; exact natF_lt _ _ (Nat.lt_trans (Nat.lt_succ_self _) (Nat.succ_lt_succ hab))
    | .inr (.inr ⟨na, _, e1⟩), .inl ⟨eb, e2⟩ =>
      rw [e1, e2]; rw [eb] at hab
      exact lt_of_le_of_lt F (natF_le (Nat.succ_le_of_lt hab)) vb.1
    | .inr (.inr ⟨na, _, e1⟩), .inr (.inl ⟨eb, e2⟩) =>
      rw [e1, e2]; rw [eb] at hab
      exact natF_lt _ _ (Nat.succ_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hab) na))
    | .inr (.inr ⟨_, _, e1⟩), .inr (.inr ⟨_, _, e2⟩) => rw [e1, e2]; exact natF_lt _ _ (Nat.succ_lt_succ hab)

end TP

end Found

#print axioms Found.TP.hh_lin
#print axioms Found.TP.py_std
#print axioms Found.TP.lvl_box
#print axioms Found.TP.hh_low
#print axioms Found.TP.lin_const'
#print axioms Found.TP.natF_le
#print axioms Found.TP.natF_lt_inv
#print axioms Found.TP.natF_inj
#print axioms Found.TP.lvl_le
#print axioms Found.TP.lvl_boxv
#print axioms Found.TP.vlow_in
#print axioms Found.TP.hlow_ne
#print axioms Found.TP.hlow_eq
