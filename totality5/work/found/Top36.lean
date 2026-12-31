/-
  T193 (topological), part 36. found/Top36 — every interchange step is
  realized by a planar isotopy of the standard column drawings:
  standard drawing of D —(horizontal motion)→ separated data —(the second
  box moves down past the first)→ a drawing which is a renumbering of a
  column drawing of D' —(vertical family, no events)→ standard heights
  —(horizontal motion)→ standard drawing of D'.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top35

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-- the drawing with separated data, and with the second box lowered -/
def G0s (F : OF) (A : Ob) (D : List (Ly S)) (i : Nat) (M : Ob) : Drw F S :=
  col A D (natF F 0) (natF F (D.length + 1)) (fun j => natF F (j + 1)) (xic A D (ovI A D i M)) (loc A D (ovI A D i M)) (hic A D (ovI A D i M))
def G1s (F : OF) (A : Ob) (D : List (Ly S)) (i : Nat) (M : Ob) : Drw F S :=
  col A D (natF F 0) (natF F (D.length + 1)) (hlow F i) (xic A D (ovI A D i M)) (loc A D (ovI A D i M)) (hic A D (ovI A D i M))

section I

variable {A B : Ob} (P : List (Ly S)) (X M Y : Ob) (g1 g2 : S.G) (T : List (Ly S))
  (hD : DTy (P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T) A B)

local notation "DL" => P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T
local notation "DR" => P ++ ly2' X M Y g1 g2 :: ly1' X M Y g1 g2 :: T
local notation "SS" => A.length + P.length
local notation "OV" => ovI (F := F) A DL P.length M
local notation "XS" => xic A DL OV
local notation "LS" => loc A DL OV
local notation "HS" => hic A DL OV
local notation "N1" => natF F (List.length (DL) + 1)


include hD

theorem goodS : Good A DL XS LS HS := good_c _ hD (sep_data P X M Y g1 g2 T hD).1

theorem goodR : Good A DR (fun e => XS (tw SS e)) (fun j => LS (tau P.length j)) (fun j => HS (tau P.length j)) :=
  good_istep P X M Y g1 g2 T hD (goodS P X M Y g1 g2 T hD) (sep_data P X M Y g1 g2 T hD).2

omit hD in
theorem hhR : HH (DR).length (natF F 0) N1 (fun j => hlow F P.length (tau P.length j)) := by
  rw [lenLR P X M Y g1 g2 T]; exact hh_low

theorem vgR1 : VG (col A DR (natF F 0) N1 (fun j => hlow F P.length (tau P.length j))
    (fun e => XS (tw SS e)) (fun j => LS (tau P.length j)) (fun j => HS (tau P.length j))) :=
  ⟨valid_col (hDR P X M Y g1 g2 T hD) (hhR P X M Y g1 g2 T) (goodR P X M Y g1 g2 T hD), generic_col (hhR P X M Y g1 g2 T)⟩

theorem rnS : IsRn (tau SS) (tau SS)
    (col A DR (natF F 0) N1 (fun j => hlow F P.length (tau P.length j))
      (fun e => XS (tw SS e)) (fun j => LS (tau P.length j)) (fun j => HS (tau P.length j)))
    (G1s F A DL P.length M) :=
  rn_istep P X M Y g1 g2 T hD (natF F 0) N1 (hlow F P.length) XS LS HS

theorem vg0 : VG (G0s F A DL P.length M) :=
  ⟨valid_col hD (hh_std _) (goodS P X M Y g1 g2 T hD), generic_col (hh_std _)⟩

theorem vg1 : VG (G1s F A DL P.length M) :=
  ⟨valid_rn (rnS P X M Y g1 g2 T hD) (vgR1 P X M Y g1 g2 T hD).1, generic_rn (rnS P X M Y g1 g2 T hD) (vgR1 P X M Y g1 g2 T hD).2⟩

omit hD in
theorem pyG0 (k : Nat) : (G0s F A DL P.length M).py k = natF F (lvl A DL k) := py_std A DL _ _ _ k

omit hD in
theorem pyG1 {k : Nat} (hk : k ≠ A.length + (P.length + 1)) : (G1s F A DL P.length M).py k = (G0s F A DL P.length M).py k := by
  match ncases A DL k with
  | .inl h1 => exact (py_src A DL _ _ _ _ _ _ h1).trans (py_src A DL _ _ _ _ _ _ h1).symm
  | .inr (.inl ⟨j, l, hl, e1⟩) =>
    subst e1
    have hj : j ≠ P.length + 1 := fun e => hk (by rw [e])
    show (col A DL _ _ (hlow F P.length) _ _ _).py _ = (col A DL _ _ (fun j => natF F (j + 1)) _ _ _).py _
    rw [py_box A DL _ _ _ _ _ _ hl, py_box A DL _ _ _ _ _ _ hl, hlow_ne hj]
  | .inr (.inr ⟨s, e1⟩) =>
    subst e1; exact (py_snk A DL _ _ _ _ _ _ s).trans (py_snk A DL _ _ _ _ _ _ s).symm

omit hD in
theorem pyG1Q : (G1s F A DL P.length M).py (A.length + (P.length + 1)) = vlow F P.length := by
  show (col A DL _ _ (hlow F P.length) _ _ _).py _ = _
  rw [py_box A DL _ _ _ _ _ _ (gL2 P X M Y g1 g2 T), hlow_eq]

omit hD in
theorem lvl_P : lvl A DL (A.length + P.length) = P.length + 1 := lvl_boxv A DL _ (gL1 P X M Y g1 g2 T)
omit hD in
theorem lvl_Q : lvl A DL (A.length + (P.length + 1)) = P.length + 2 := lvl_boxv A DL _ (gL2 P X M Y g1 g2 T)

omit hD in
/-- nodes other than the two boxes are below level i + 1 or above level i + 2 -/
theorem lvl_other {k : Nat} (h1 : k ≠ A.length + P.length) (h2 : k ≠ A.length + (P.length + 1)) :
    lvl A DL k ≤ P.length ∨ P.length + 3 ≤ lvl A DL k := by
  have hN := lenN P X M Y g1 g2 T
  match Nat.lt_or_ge (lvl A DL k) (P.length + 1) with
  | .inl l => exact .inl (Nat.le_of_lt_succ l)
  | .inr g =>
    match Nat.decEq (lvl A DL k) (P.length + 1) with
    | isTrue e => exact absurd (lvl_box A DL (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_succ _) hN)) e) h1
    | isFalse n1 =>
      match Nat.decEq (lvl A DL k) (P.length + 2) with
      | isTrue e => exact absurd (lvl_box A DL (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hN) e) h2
      | isFalse n2 =>
        exact .inr (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne g (fun e => n1 e.symm)))
          (fun e => n2 e.symm)))

omit hD in
/-- the lowered box never meets the height of another node on its way -/
theorem path_off {k : Nat} (h1 : k ≠ A.length + P.length) (h2 : k ≠ A.length + (P.length + 1))
    {H : F.K} (hH1 : le F (vlow F P.length) H) (hH2 : le F H (natF F (P.length + 2))) : H ≠ (G0s F A DL P.length M).py k := by
  rw [pyG0 P X M Y g1 g2 T]
  intro e
  rw [e] at hH1 hH2
  match lvl_other P X M Y g1 g2 T h1 h2 with
  | .inl l => exact absurd (lt_of_lt_of_le F (lt_of_le_of_lt F (natF_le l) (vlow_in P.length).1) hH1) (F.irr _)
  | .inr g => exact absurd (lt_of_le_of_lt F hH2 (natF_lt _ _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) g))) (F.irr _)

theorem vm : VM1 (G0s F A DL P.length M) (G1s F A DL P.length M) (A.length + (P.length + 1)) where
  nn := rfl
  kind := rfl
  px := rfl
  tgt := rfl
  src := rfl
  wd := rfl
  ox := rfl
  ix := rfl
  pyo k hk := pyG1 P X M Y g1 g2 T hk
  down := by
    rw [pyG1Q P X M Y g1 g2 T, pyG0 P X M Y g1 g2 T, lvl_Q P X M Y g1 g2 T]
    exact F.trans _ _ _ (vlow_in P.length).2 (natF_step _)
  vert e he := by
    have op := (seg_col A DL _ _ _ _ _ _ e).1 he
    match op_bw op with
    | ⟨b, p, hb, hp, eb⟩ =>
      subst eb
      unfold G0s
      rw [xs_col A DL _ _ _ _ _ _ op, xt_col A DL _ _ _ _ _ _ hD hb hp]
  v0 := (vg0 P X M Y g1 g2 T hD).1
  v1 := (vg1 P X M Y g1 g2 T hD).1
  trap e he h1 h2 hle1 hle2 := by
    have hN := lenN P X M Y g1 g2 T
    rw [pyG1Q P X M Y g1 g2 T, pyG0 P X M Y g1 g2 T] at hle1
    rw [pyG0 P X M Y g1 g2 T, pyG0 P X M Y g1 g2 T, lvl_Q P X M Y g1 g2 T] at hle2
    have pr := (vg0 P X M Y g1 g2 T hD).1.prog e he
    rw [pyG0 P X M Y g1 g2 T, pyG0 P X M Y g1 g2 T] at pr
    have ab := natF_lt_inv pr
    have a1 : P.length + 1 ≤ lvl A DL e.1 := match Nat.lt_or_ge (lvl A DL e.1) (P.length + 1) with
      | .inl l => absurd (lt_of_le_of_lt F (natF_le (Nat.le_of_lt_succ l)) (vlow_in P.length).1) (fun h' =>
          (hle1.elim (fun l2 => lt_asymm F l2 h') (fun e2 => F.irr _ (by rw [e2] at h'; exact h'))))
      | .inr g => g
    have b1 : lvl A DL (hiN (G0s F A DL P.length M) e) ≤ P.length + 2 := match Nat.lt_or_ge (P.length + 2) (lvl A DL (hiN (G0s F A DL P.length M) e)) with
      | .inl l => absurd (natF_lt (F := F) _ _ l) (fun h' => hle2.elim (fun l2 => lt_asymm F l2 h') (fun e2 => F.irr _ (by rw [e2] at h'; exact h')))
      | .inr g => g
    have b2 : lvl A DL (hiN (G0s F A DL P.length M) e) ≠ P.length + 2 := fun e2 =>
      h2 (lvl_box A DL (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hN) e2)
    exact absurd (Nat.lt_of_le_of_lt a1 (Nat.lt_of_lt_of_le ab (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne b1 b2)))) (Nat.lt_irrefl _)
  pts k hk hkQ hlt1 hlt2 := by
    have hN := lenN P X M Y g1 g2 T
    rw [pyG1Q P X M Y g1 g2 T, pyG0 P X M Y g1 g2 T] at hlt1
    rw [pyG0 P X M Y g1 g2 T, pyG0 P X M Y g1 g2 T, lvl_Q P X M Y g1 g2 T] at hlt2
    have l1 : P.length + 1 ≤ lvl A DL k := match Nat.lt_or_ge (lvl A DL k) (P.length + 1) with
      | .inl l => absurd (lt_of_le_of_lt F (natF_le (Nat.le_of_lt_succ l)) (vlow_in P.length).1) (lt_asymm F hlt1)
      | .inr g => g
    have l2 := natF_lt_inv hlt2
    have e := Nat.le_antisymm (Nat.le_of_lt_succ l2) l1
    have hkP := lvl_box A DL (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_succ _) hN)) e
    subst hkP
    refine .inr ?_
    show F.lt (xr (col A DL _ _ _ _ _ _) _) ((col A DL _ _ _ _ _ _).px _)
    rw [xr_box (gL1 P X M Y g1 g2 T), px_box A DL _ _ _ _ _ _ (gL2 P X M Y g1 g2 T)]
    exact (sep_data P X M Y g1 g2 T hD).2

theorem swapS : Swap (G0s F A DL P.length M) (G1s F A DL P.length M) (vfam (G0s F A DL P.length M) (G1s F A DL P.length M))
    (A.length + P.length) (A.length + (P.length + 1)) := by
  have hN := lenN P X M Y g1 g2 T
  have v := vm (F := F) P X M Y g1 g2 T hD
  have g0 := (vg0 (F := F) P X M Y g1 g2 T hD).2
  have nnB : ∀ j, j < (DL).length → A.length + j < (G0s F A DL P.length M).nn := fun j hj => by
    show A.length + j < A.length + (DL).length + _
    rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)) _
  have hPn := nnB P.length (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_succ _) hN))
  have hQn := nnB (P.length + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hN)
  have PQ : A.length + P.length ≠ A.length + (P.length + 1) := fun e => Nat.succ_ne_self _ (addLC2 _ e).symm
  have bP : IsBox ((G0s F A DL P.length M).kind (A.length + P.length)) := by
    show IsBox (ckind A DL _); rw [ckind_box A DL (gL1 P X M Y g1 g2 T)]; trivial
  exact {
    fam := vm1_fam v
    hP := hPn
    hQ := hQn
    bP := bP
    bQ := by show IsBox (ckind A DL _); rw [ckind_box A DL (gL2 P X M Y g1 g2 T)]; trivial
    ne := PQ
    gP := fun t ht k hk h1 h2 => by
      rw [pyt_ne v PQ, pyt_ne v h2]
      exact g0 _ k hPn hk bP (fun e => h1 e.symm)
    gQ := fun t ht k hk h1 h2 => by
      rw [pyt_ne v h2, pyt_Q]
      have hq := HQ v ht
      rw [pyG1Q P X M Y g1 g2 T, pyG0 P X M Y g1 g2 T (A.length + (P.length + 1)), lvl_Q P X M Y g1 g2 T] at hq
      have := path_off P X M Y g1 g2 T h1 h2 hq.1 hq.2
      rw [pyG0 P X M Y g1 g2 T (A.length + (P.length + 1)), lvl_Q P X M Y g1 g2 T]
      rw [pyG1Q P X M Y g1 g2 T]
      exact this
    lo0 := by
      rw [pyG0 P X M Y g1 g2 T, pyG0 P X M Y g1 g2 T, lvl_P P X M Y g1 g2 T, lvl_Q P X M Y g1 g2 T]; exact natF_step _
    hi1 := by
      rw [pyG1Q P X M Y g1 g2 T, pyG1 P X M Y g1 g2 T PQ, pyG0 P X M Y g1 g2 T, lvl_P P X M Y g1 g2 T]
      exact (vlow_in P.length).2 }

theorem hgenS : ∀ R, R < (G0s F A DL P.length M).nn → IsBox ((G0s F A DL P.length M).kind R) → R ≠ A.length + P.length →
    R ≠ A.length + (P.length + 1) → BoxGen (vfam (G0s F A DL P.length M) (G1s F A DL P.length M)) (G0s F A DL P.length M).nn R := by
  have v := vm (F := F) P X M Y g1 g2 T hD
  have g0 := (vg0 (F := F) P X M Y g1 g2 T hD).2
  intro R hR hb h1 h2 t ht k hk hne
  rw [pyt_ne v h2]
  match Nat.decEq k (A.length + (P.length + 1)) with
  | isTrue e =>
    subst e
    rw [pyt_Q]
    have hq := HQ v ht
    rw [pyG1Q P X M Y g1 g2 T, pyG0 P X M Y g1 g2 T (A.length + (P.length + 1)), lvl_Q P X M Y g1 g2 T] at hq
    have := path_off P X M Y g1 g2 T h1 h2 hq.1 hq.2
    rw [pyG0 P X M Y g1 g2 T (A.length + (P.length + 1)), lvl_Q P X M Y g1 g2 T, pyG1Q P X M Y g1 g2 T]
    exact fun e => this e.symm
  | isFalse nk => rw [pyt_ne v nk]; exact g0 R k hR hk hb (fun e => hne e.symm)

/-- the second box passes the first -/
theorem iso_sw : Iso (G0s F A DL P.length M) (G1s F A DL P.length M) :=
  .swap (swapS P X M Y g1 g2 T hD) (hgenS P X M Y g1 g2 T hD) (vg0 P X M Y g1 g2 T hD) (vg1 P X M Y g1 g2 T hD)

/-- the standard drawing to the separated data -/
theorem iso_a : Iso (real F A DL) (G0s F A DL P.length M) :=
  .hmove (hmove_col hD (hh_std _) (good_c _ hD ov_none) (goodS P X M Y g1 g2 T hD))
    ⟨(real_ok hD).1, (real_ok hD).2.1⟩ (vg0 P X M Y g1 g2 T hD)

omit hD in
theorem hhS : HH (DR).length (natF F 0) N1 (fun j => natF F (j + 1)) := by
  rw [lenLR P X M Y g1 g2 T]; exact hh_std _

/-- the heights of D' brought back to standard, no events -/
theorem iso_d : Iso (col A DR (natF F 0) N1 (fun j => hlow F P.length (tau P.length j))
      (fun e => XS (tw SS e)) (fun j => LS (tau P.length j)) (fun j => HS (tau P.length j)))
    (col A DR (natF F 0) N1 (fun j => natF F (j + 1))
      (fun e => XS (tw SS e)) (fun j => LS (tau P.length j)) (fun j => HS (tau P.length j))) := by
  have hDr := hDR P X M Y g1 g2 T hD
  have gR := goodR (F := F) P X M Y g1 g2 T hD
  have hR := hhR (F := F) P X M Y g1 g2 T
  have hS := hhS (F := F) P X M Y g1 g2 T
  have vgS : VG (col A DR (natF F 0) N1 (fun j => natF F (j + 1))
      (fun e => XS (tw SS e)) (fun j => LS (tau P.length j)) (fun j => HS (tau P.length j))) :=
    ⟨valid_col hDr hS gR, generic_col hS⟩
  refine .fam (Fm := fun t => col A DR (natF F 0) N1 (fun j => lin F (hlow F P.length (tau P.length j)) (natF F (j + 1)) t)
      (fun e => XS (tw SS e)) (fun j => LS (tau P.length j)) (fun j => HS (tau P.length j)))
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun t k => ?_, fun t e Q he => ?_, fun t ht => valid_col hDr (hh_lin hR hS ht) gR⟩
    (fun R _ hb t ht k hk hne => generic_col (hh_lin hR hS ht) R k (by exact ‹R < _›) hk hb (fun e => hne e.symm))
    (vgR1 P X M Y g1 g2 T hD) vgS
  · match ncases A DR k with
    | .inl h1 =>
      rw [py_src A DR _ _ _ _ _ _ h1, py_src A DR _ _ _ _ _ _ h1, py_src A DR _ _ _ _ _ _ h1, lin_const']
    | .inr (.inl ⟨j, l, hl, e1⟩) =>
      subst e1; rw [py_box A DR _ _ _ _ _ _ hl, py_box A DR _ _ _ _ _ _ hl, py_box A DR _ _ _ _ _ _ hl]
    | .inr (.inr ⟨s, e1⟩) =>
      subst e1; rw [py_snk A DR _ _ _ _ _ _ s, py_snk A DR _ _ _ _ _ _ s, py_snk A DR _ _ _ _ _ _ s, lin_const']
  · have op := (seg_col A DR _ _ _ _ _ _ e).1 he
    rw [X_op hDr op, X_op hDr op, X_op hDr op, lin_const']

/-- every interchange step in explicit form is realized by an isotopy -/
theorem iso_form : Iso (real F A DL) (real F A DR) := by
  have hDr := hDR P X M Y g1 g2 T hD
  have gR := goodR (F := F) P X M Y g1 g2 T hD
  have e : Iso (col A DR (natF F 0) N1 (fun j => natF F (j + 1))
      (fun e => XS (tw SS e)) (fun j => LS (tau P.length j)) (fun j => HS (tau P.length j)))
      (col A DR (natF F 0) N1 (fun j => natF F (j + 1))
        (xic A DR (fun _ => none)) (loc A DR (fun _ => none)) (hic A DR (fun _ => none))) :=
    .hmove (hmove_col hDr (hhS P X M Y g1 g2 T) gR (good_c _ hDr ov_none))
      ⟨valid_col hDr (hhS P X M Y g1 g2 T) gR, generic_col (hhS P X M Y g1 g2 T)⟩
      ⟨valid_col hDr (hhS P X M Y g1 g2 T) (good_c _ hDr ov_none), generic_col (hhS P X M Y g1 g2 T)⟩
  have chain := Iso.trans (iso_a P X M Y g1 g2 T hD) (Iso.trans (iso_sw P X M Y g1 g2 T hD)
    (Iso.trans (Iso.symm (Iso.rn (rnS P X M Y g1 g2 T hD) (vgR1 P X M Y g1 g2 T hD)))
      (Iso.trans (iso_d P X M Y g1 g2 T hD) e)))
  unfold real
  rw [← lenLR P X M Y g1 g2 T]
  exact chain

end I

end TP

end Found

#print axioms Found.TP.vg0
#print axioms Found.TP.vg1
#print axioms Found.TP.iso_sw
#print axioms Found.TP.iso_d
#print axioms Found.TP.iso_form
#print axioms Found.TP.goodS
#print axioms Found.TP.goodR
#print axioms Found.TP.hhR
#print axioms Found.TP.vgR1
#print axioms Found.TP.rnS
#print axioms Found.TP.pyG0
#print axioms Found.TP.pyG1
#print axioms Found.TP.pyG1Q
#print axioms Found.TP.lvl_P
#print axioms Found.TP.lvl_Q
#print axioms Found.TP.lvl_other
#print axioms Found.TP.path_off
#print axioms Found.TP.vm
#print axioms Found.TP.swapS
#print axioms Found.TP.hgenS
#print axioms Found.TP.iso_a
#print axioms Found.TP.hhS
