/-
  lib/ZPerm4.lean — T46 shared library, cycle 651 (G445b): determinant of a shifted identity matrix with four rows replaced.

  Any commutative ring, Z_i = minor I (i+1), i, r, s, t distinct (all < n):
    sr_congr    the same setRow on two matrices with equal entries
    four_row    det(Z_i with rows i, r, s, t replaced by u, v, w, z) = (−1)^i · d4(u, v, w, z; 0, c_r, c_s, c_t)
  Lean 4 core only, no axioms.
-/
import lib.D3Rows

namespace LibZPerm4
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetDep LibCharLin LibTwoRow LibTwoRowDet LibPermRows LibZPerm LibPermRows4

variable {R : Type} (K : CRing R)

theorem sr_congr (X Y : Nat → Nat → R) (h : ∀ a b, X a b = Y a b) (k : Nat) (v : Nat → R) (a b : Nat) :
    setRow X k v a b = setRow Y k v a b := by
  show cond (Nat.beq a k) (v b) (X a b) = cond (Nat.beq a k) (v b) (Y a b); rw [h a b]

theorem base_eq (i : Nat) (u : Nat → R) (a b : Nat) : setRow (Z K i) i u a b = setRow (zW K i) i u a b := by
  cases Nat.decEq a i with
  | isTrue e => subst e; rw [sr_i, sr_i]
  | isFalse e => rw [sr_o _ _ _ _ _ e, sr_o _ _ _ _ _ e]; unfold zW; rw [sr_o _ _ _ _ _ e]

/-- **det(Z_i with rows i, r, s, t replaced by u, v, w, z) = (−1)^i d4(u, v, w, z; 0, c_r, c_s, c_t).** -/
theorem four_row (n i r s t : Nat) (hi : i < n) (hr : r < n) (hs : s < n) (ht : t < n)
    (hir : i ≠ r) (his : i ≠ s) (hit : i ≠ t) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (u v w z : Nat → R) :
    det K n (setRow (setRow (setRow (setRow (Z K i) i u) r v) s w) t z)
      = K.mul (sg K i) (d4 K u v w z 0 (cr i r) (cr i s) (cr i t)) := by
  have e : det K n (setRow (setRow (setRow (setRow (Z K i) i u) r v) s w) t z) = det K n (setRow (setRow (setRow (setRow (zW K i) i u) r v) s w) t z) :=
    det_ext K n _ _ (fun a b _ _ => sr_congr _ _ (sr_congr _ _ (sr_congr _ _ (base_eq K i u) r v) s w) t z a b)
  rw [e, perm4 K n (zW K i) (zp i) (fun ρ c _ => LibZPerm.hW K i ρ c) (zp_surj n i hi) (fun a b _ _ h => zp_inj i a b h)
    i r s t hi hr hs ht hir his hit hrs hrt hst (zp_lt n i i hi hi) (zp_lt n i r hi hr) (zp_lt n i s hi hs) (zp_lt n i t hi ht) u v w z,
    det_zW K n i hi, zp_i, zp_o i r (fun h => hir h.symm), zp_o i s (fun h => his h.symm), zp_o i t (fun h => hit h.symm)]
  generalize sg K i = g; generalize d4 K u v w z 0 (cr i r) (cr i s) (cr i t) = d; lib_ring

end LibZPerm4

#print axioms LibZPerm4.four_row

#print axioms LibZPerm4.sr_congr
#print axioms LibZPerm4.base_eq
