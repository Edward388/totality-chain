/-
  lib/DetRowsAdd.lean — T46 shared library: adding to each lower row (index ≥ n) its own combination of the
  first n rows leaves the determinant unchanged (any commutative ring).  The row-wise form of lib/ResRed.det_unip
  used to reduce every row x^j g of a Sylvester matrix modulo a monic f.
    Eh, eh_lower, eh_diag, eh_entry      E = I + [r ≥ n, s < n] H r s
    det_rows_add                          det (rows r ≥ n replaced by A r + Σ_(k<n) H r k · A k) = det A
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResRed

namespace LibDetRowsAdd
open DetChain LibRing LibSum LibSemi LibDet LibMat LibResMulA LibResMulB LibResRed

variable {R : Type} (K : CRing R)

def Eh (n : Nat) (H : Nat → Nat → R) : Nat → Nat → R := fun r s =>
  K.add (dl K r s) (cond (Nat.blt r n) K.zero (cond (Nat.blt s n) (H r s) K.zero))

theorem eh_lower (n : Nat) (H : Nat → Nat → R) (r s : Nat) (hrs : r < s) : Eh K n H r s = K.zero := by
  show K.add (cond (Nat.beq r s) K.one K.zero) _ = K.zero
  rw [beq_false (Nat.ne_of_lt hrs)]
  cases e : Nat.blt r n with
  | true => show K.add K.zero K.zero = K.zero; lib_ring
  | false =>
    have hs : Nat.blt s n = false := by
      cases e2 : Nat.blt s n with
      | false => rfl
      | true =>
        have h1 : s < n := Nat.le_of_ble_eq_true e2
        exact absurd (blt_of_lt (Nat.lt_trans hrs h1)) (by rw [e]; exact Bool.noConfusion)
    show K.add K.zero (cond (Nat.blt s n) _ K.zero) = K.zero
    rw [hs]; show K.add K.zero K.zero = K.zero; lib_ring

theorem eh_diag (n : Nat) (H : Nat → Nat → R) (r : Nat) : Eh K n H r r = K.one := by
  show K.add (cond (Nat.beq r r) K.one K.zero) (cond (Nat.blt r n) K.zero (cond (Nat.blt r n) _ K.zero)) = K.one
  rw [LibResLin.beq_self r]
  cases Nat.blt r n with
  | true => show K.add K.one K.zero = K.one; lib_ring
  | false => show K.add K.one K.zero = K.one; lib_ring

/-- the rows after the operation. -/
def rowsAdd (n : Nat) (A H : Nat → Nat → R) : Nat → Nat → R := fun r j =>
  cond (Nat.blt r n) (A r j) (K.add (A r j) (sum (toSemi K) (fun k => K.mul (H r k) (A k j)) (rng n)))

theorem eh_entry (n d : Nat) (A H : Nat → Nat → R) (r j : Nat) (hr : r < n + d) :
    mmul (toSemi K) (n + d) (Eh K n H) A r j = rowsAdd K n A H r j := by
  show sum (toSemi K) (fun s => K.mul (Eh K n H r s) (A s j)) (rng (n + d)) = _
  refine (sum_ext (toSemi K) _ (fun s => K.add (K.mul (dl K r s) (A s j))
    (K.mul (cond (Nat.blt r n) K.zero (cond (Nat.blt s n) (H r s) K.zero)) (A s j)))
    (fun s => by show K.mul (K.add _ _) _ = _; lib_ring) _).trans ?_
  refine (sum_add (toSemi K) _ _ _).trans ?_
  rw [dl_sum K (n + d) r j hr]
  show K.add (A r j) _ = cond (Nat.blt r n) (A r j) _
  cases e : Nat.blt r n with
  | true =>
    rw [sum_none K _ _ (fun s _ => by show K.mul K.zero (A s j) = K.zero; lib_ring)]
    show K.add (A r j) K.zero = A r j; lib_ring
  | false =>
    show K.add (A r j) (sum (toSemi K) (fun s => K.mul (cond (Nat.blt s n) (H r s) K.zero) (A s j)) (rng (n + d))) = _
    rw [sum_rng_add]
    rw [sum_none K (fun t => K.mul (cond (Nat.blt (n + t) n) (H r (n + t)) K.zero) (A (n + t) j)) d (fun t _ => by
      show K.mul (cond (Nat.blt (n + t) n) _ K.zero) _ = K.zero
      rw [blt_false_of_le (Nat.le_add_right n t)]; show K.mul K.zero _ = K.zero; lib_ring)]
    rw [sum_ext_mem (toSemi K) (fun s => K.mul (cond (Nat.blt s n) (H r s) K.zero) (A s j)) (fun k => K.mul (H r k) (A k j)) _
      (fun s hs => by rw [blt_of_lt (LibBinom.mem_rng hs)]; rfl)]
    show K.add (A r j) (K.add (sum (toSemi K) (fun k => K.mul (H r k) (A k j)) (rng n)) K.zero)
      = K.add (A r j) (sum (toSemi K) (fun k => K.mul (H r k) (A k j)) (rng n))
    lib_ring

/-- **Adding to each row r ≥ n a combination Σ_(k<n) H r k · (row k) leaves det unchanged.** -/
theorem det_rows_add (n d : Nat) (A H : Nat → Nat → R) :
    det K (n + d) (rowsAdd K n A H) = det K (n + d) A := by
  rw [← det_unip K (n + d) (Eh K n H) A (fun i j hij _ => eh_lower K n H i j hij) (fun i _ => eh_diag K n H i)]
  exact det_ext K (n + d) _ _ (fun r j hr _ => (eh_entry K n d A H r j hr).symm)

end LibDetRowsAdd

#print axioms LibDetRowsAdd.eh_lower
#print axioms LibDetRowsAdd.eh_diag
#print axioms LibDetRowsAdd.eh_entry
#print axioms LibDetRowsAdd.det_rows_add
