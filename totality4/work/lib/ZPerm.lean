/-
  lib/ZPerm.lean — T46 shared library, cycle 626 (G395b): shifted identity matrix as a permutation matrix — determinant with three rows replaced.

  Any commutative ring, Z_i = minor I (i+1) (n×n, i < n), W = Z_i with row i replaced by e₀, π = (i ↦ 0, ρ ↦ cr i ρ):
    zW, zπ_lt, zπ_inj, zπ_surj, det_zW (= (−1)^i)
    three_row   det(Z_i with rows i, r, s replaced by u, v, w) = (−1)^i · d3(u, v, w; 0, c_r, c_s)
  Lean 4 core only, no axioms.
-/
import lib.PermRows

namespace LibZPerm
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetDep LibCharLin LibTwoRow LibTwoRowDet LibPermRows

variable {R : Type} (K : CRing R)

def zp (i ρ : Nat) : Nat := cond (Nat.beq ρ i) 0 (cr i ρ)

theorem zp_i (i : Nat) : zp i i = 0 := by unfold zp; rw [LibDqRows.beq_self]; rfl
theorem zp_o (i ρ : Nat) (h : ρ ≠ i) : zp i ρ = cr i ρ := by unfold zp; rw [LibDetAlt.beq_ne h]; rfl

def zW (i : Nat) : Nat → Nat → R := setRow (Z K i) i (idM K 0)

theorem hW (i ρ c : Nat) : zW K i ρ c = idM K (zp i ρ) c := by
  cases Nat.decEq ρ i with
  | isTrue e => subst e; unfold zW; rw [sr_i, zp_i]
  | isFalse e => unfold zW; rw [sr_o _ _ _ _ _ e, zp_o i ρ e]; exact rowZ K i ρ c e

theorem cr_inj (i a b : Nat) (ha : a ≠ i) (hb : b ≠ i) (h : cr i a = cr i b) : a = b := by
  unfold cr at h
  cases h1 : Nat.blt a i <;> cases h2 : Nat.blt b i <;> rw [h1, h2] at h
  · exact h
  · exfalso
    have ea : i < a := Nat.lt_of_le_of_ne (bf h1) (fun e => ha e.symm)
    have eb := bt h2
    have h' : a = b + 1 := h
    rw [h'] at ea; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ea eb)
  · exfalso
    have eb : i < b := Nat.lt_of_le_of_ne (bf h2) (fun e => hb e.symm)
    have ea := bt h1
    have h' : a + 1 = b := h
    rw [← h'] at eb; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le eb ea)
  · exact Nat.succ.inj h

theorem zp_lt (n i ρ : Nat) (hi : i < n) (hρ : ρ < n) : zp i ρ < n := by
  cases Nat.decEq ρ i with
  | isTrue e => rw [e, zp_i]; exact Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  | isFalse e => rw [zp_o i ρ e]; exact cr_lt n i ρ hi hρ

theorem zp_inj (i a b : Nat) (h : zp i a = zp i b) : a = b := by
  cases Nat.decEq a i with
  | isTrue ea =>
    cases Nat.decEq b i with
    | isTrue eb => rw [ea, eb]
    | isFalse eb => rw [ea, zp_i, zp_o i b eb] at h; exact absurd h.symm (cr_ne0 i b eb)
  | isFalse ea =>
    cases Nat.decEq b i with
    | isTrue eb => rw [eb, zp_i, zp_o i a ea] at h; exact absurd h (cr_ne0 i a ea)
    | isFalse eb => rw [zp_o i a ea, zp_o i b eb] at h; exact cr_inj i a b ea eb h

theorem zp_surj (n i : Nat) (hi : i < n) (c : Nat) (hc : c < n) : ∃ ρ, ρ < n ∧ zp i ρ = c := by
  cases c with
  | zero => exact ⟨i, hi, zp_i i⟩
  | succ k' =>
    refine ⟨cond (Nat.blt k' i) k' (k' + 1), ?_, ?_⟩
    · cases Nat.blt k' i
      · exact hc
      · exact Nat.lt_trans (Nat.lt_succ_self k') hc
    · have hρi : cond (Nat.blt k' i) k' (k' + 1) ≠ i := by
        cases hb : Nat.blt k' i
        · intro e; have := bf hb; rw [← show k' + 1 = i from e] at this; exact Nat.not_succ_le_self k' this
        · intro e; have := bt hb; rw [show k' = i from e] at this; exact Nat.lt_irrefl _ this
      rw [zp_o i _ hρi]
      show cond (Nat.blt (cond (Nat.blt k' i) k' (k' + 1)) i) (cond (Nat.blt k' i) k' (k' + 1) + 1) (cond (Nat.blt k' i) k' (k' + 1)) = k' + 1
      cases hb : Nat.blt k' i
      · show cond (Nat.blt (k' + 1) i) (k' + 1 + 1) (k' + 1) = k' + 1
        rw [LibDetAlt.blt_false (Nat.le_trans (bf hb) (Nat.le_succ k'))]; rfl
      · show cond (Nat.blt k' i) (k' + 1) k' = k' + 1; rw [hb]; rfl

theorem det_zW (n i : Nat) (hi : i < n) : det K n (zW K i) = sg K i := by
  unfold zW Z; rw [LibShiftDet.shift_det K i n _ hi]; show K.mul (sg K i) K.one = _; generalize sg K i = s; lib_ring

/-- **det(Z_i with rows i, r, s replaced by u, v, w) = (−1)^i · d3(u, v, w; 0, c_r, c_s).** -/
theorem three_row (n i r s : Nat) (hi : i < n) (hr : r < n) (hs : s < n) (hir : i ≠ r) (his : i ≠ s) (hrs : r ≠ s) (u v w : Nat → R) :
    det K n (setRow (setRow (setRow (Z K i) i u) r v) s w) = K.mul (sg K i) (d3 K u v w 0 (cr i r) (cr i s)) := by
  have e : det K n (setRow (setRow (setRow (Z K i) i u) r v) s w) = det K n (setRow (setRow (setRow (zW K i) i u) r v) s w) :=
    det_ext K n _ _ (fun a j _ _ => by
      cases Nat.decEq a s with
      | isTrue e => subst e; rw [sr_i, sr_i]
      | isFalse e =>
        rw [sr_o _ _ _ _ _ e, sr_o _ _ _ _ _ e]
        cases Nat.decEq a r with
        | isTrue e' => subst e'; rw [sr_i, sr_i]
        | isFalse e' =>
          rw [sr_o _ _ _ _ _ e', sr_o _ _ _ _ _ e']
          cases Nat.decEq a i with
          | isTrue e'' => subst e''; rw [sr_i, sr_i]
          | isFalse e'' => rw [sr_o _ _ _ _ _ e'', sr_o _ _ _ _ _ e'']; unfold zW; rw [sr_o _ _ _ _ _ e''])
  rw [e, perm3 K n (zW K i) (zp i) (fun ρ c _ => hW K i ρ c) (zp_surj n i hi) (fun a b _ _ h => zp_inj i a b h)
    i r s hi hr hs hir his hrs (zp_lt n i i hi hi) (zp_lt n i r hi hr) (zp_lt n i s hi hs) u v w,
    det_zW K n i hi, zp_i, zp_o i r (fun h => hir h.symm), zp_o i s (fun h => his h.symm)]
  generalize sg K i = g; generalize d3 K u v w 0 (cr i r) (cr i s) = d; lib_ring

end LibZPerm

#print axioms LibZPerm.three_row

#print axioms LibZPerm.zp_i
#print axioms LibZPerm.zp_o
#print axioms LibZPerm.hW
#print axioms LibZPerm.cr_inj
#print axioms LibZPerm.zp_lt
#print axioms LibZPerm.zp_inj
#print axioms LibZPerm.zp_surj
#print axioms LibZPerm.det_zW
