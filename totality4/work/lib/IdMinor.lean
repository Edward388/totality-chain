/-
  lib/IdMinor.lean — T46 shared library, cycle 612 (G339b-1): determinant of the identity matrix with two rows and two columns removed.

  Any commutative ring, fi i r = (r < i ? r : r + 1):
    im2_entry    cminor (minor I (t+1)) i r k = I (fi i r) (fi t k)
    det_im2_same det_n (cminor (minor I (t+1)) t) = 1
    det_im2_diff i ≠ t, i, t < n + 1 ⇒ det_n (cminor (minor I (t+1)) i) = 0     (one row is 0)
  (G339b: used to pick out the constant term [i = t] in the x² coefficient for general n.)
  Lean 4 core only, no axioms.
-/
import lib.DetPert

namespace LibIdMinor
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetCol

variable {R : Type} (K : CRing R)

def fi (i r : Nat) : Nat := cond (Nat.blt r i) r (r + 1)

theorem fi_succ (t k : Nat) : cond (Nat.blt (k + 1) (t + 1)) (k + 1) (k + 1 + 1) = fi t k + 1 := by
  show cond (Nat.blt k t) (k + 1) (k + 1 + 1) = cond (Nat.blt k t) k (k + 1) + 1
  cases Nat.blt k t <;> rfl

theorem im2_entry (i t r k : Nat) : cminor (minor (idM K) (t + 1)) i r k = idM K (fi i r) (fi t k) := by
  show idM K (fi i r + 1) (cond (Nat.blt (k + 1) (t + 1)) (k + 1) (k + 1 + 1)) = _
  rw [fi_succ, LibCharLin.idM_succ]

theorem fi_inj (t r k : Nat) (h : fi t r = fi t k) : r = k := by
  unfold fi at h
  cases hr : Nat.blt r t <;> cases hk : Nat.blt k t <;> rw [hr, hk] at h
  · exact Nat.succ.inj h
  · exfalso
    have h' : r + 1 = k := h
    have hr' : t ≤ r := Nat.le_of_not_lt (fun h2 => by rw [LibDetAlt.blt_true h2] at hr; exact Bool.noConfusion hr)
    have hk' : k < t := Nat.lt_of_not_le (fun h2 => by rw [LibDetAlt.blt_false h2] at hk; exact Bool.noConfusion hk)
    have : t ≤ k := h' ▸ Nat.le_trans hr' (Nat.le_succ r)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hk' this)
  · exfalso
    have h' : r = k + 1 := h
    have hr' : r < t := Nat.lt_of_not_le (fun h2 => by rw [LibDetAlt.blt_false h2] at hr; exact Bool.noConfusion hr)
    have hk' : t ≤ k := Nat.le_of_not_lt (fun h2 => by rw [LibDetAlt.blt_true h2] at hk; exact Bool.noConfusion hk)
    have : t ≤ r := h' ▸ Nat.le_trans hk' (Nat.le_succ k)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hr' this)
  · exact h

theorem det_im2_same (n t : Nat) : det K n (cminor (minor (idM K) (t + 1)) t) = K.one := by
  rw [det_ext K n _ (idM K) (fun r k _ _ => by
    rw [im2_entry]
    show indK (toSemi K) (decide (fi t r = fi t k)) = indK (toSemi K) (decide (r = k))
    rw [LibGS.decide_congr (p := fi t r = fi t k) (q := r = k) (fi_inj t r k) (fun h => by rw [h])])]
  exact det_ident K n

theorem fi_ne (t k : Nat) : fi t k ≠ t := by
  unfold fi
  cases hk : Nat.blt k t
  · intro h
    have h' : k + 1 = t := h
    have hk' : t ≤ k := Nat.le_of_not_lt (fun h2 => by rw [LibDetAlt.blt_true h2] at hk; exact Bool.noConfusion hk)
    rw [← h'] at hk'
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk')
  · intro h
    have h' : k = t := h
    have hk' : k < t := Nat.lt_of_not_le (fun h2 => by rw [LibDetAlt.blt_false h2] at hk; exact Bool.noConfusion hk)
    exact Nat.lt_irrefl _ (h' ▸ hk')

theorem det_im2_diff (n i t : Nat) (hit : i ≠ t) (hi : i < n + 1) (ht : t < n + 1) :
    det K n (cminor (minor (idM K) (t + 1)) i) = K.zero := by
  have zrow : ∀ r0, fi i r0 = t → r0 < n → det K n (cminor (minor (idM K) (t + 1)) i) = K.zero := fun r0 hr hn =>
    LibDetRow.det_row_zero K n _ r0 hn (fun k => by
      rw [im2_entry, hr]
      show indK (toSemi K) (decide (t = fi t k)) = K.zero
      rw [decide_eq_false (fun h => fi_ne t k h.symm)]; rfl)
  cases Nat.decLt t i with
  | isTrue h =>
    exact zrow t (by show cond (Nat.blt t i) t (t + 1) = t; rw [LibDetAlt.blt_true h]; rfl)
      (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hi))
  | isFalse h =>
    have hlt : i < t := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) hit
    cases t with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ t' =>
      exact zrow t' (by show cond (Nat.blt t' i) t' (t' + 1) = t' + 1; rw [LibDetAlt.blt_false (Nat.le_of_lt_succ hlt)]; rfl)
        (Nat.lt_of_succ_lt_succ ht)

end LibIdMinor

#print axioms LibIdMinor.im2_entry
#print axioms LibIdMinor.det_im2_same
#print axioms LibIdMinor.det_im2_diff

#print axioms LibIdMinor.fi_succ
#print axioms LibIdMinor.fi_inj
#print axioms LibIdMinor.fi_ne
