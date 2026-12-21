/-
  lib/acc/AccFFInterp.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3c, step c1):
  interpolation over any finite field given as FFData (e.g. GF(2^f)). The inverse is the power x^(n−1) with n the
  number of nonzero elements (invF), since x^n = 1 (field data fer); invF_mul: invF x · x = 1 for x ≠ 0. So the
  Newton interpolation of lib/Interp applies: for point-value pairs with distinct points, interpF has at most as many
  coefficients as pairs and takes every given value (interpF_ok, len_interpF); every polynomial with at most that
  many coefficients that takes the values agrees with it everywhere (interpF_unique).
    invF, len_pos_of_mem, invF_mul, interpF, interpF_ok, len_interpF, interpF_unique
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMajDecode

namespace LibAccFFInterp
open DetChain LibRing LibPoly LibKumTower LibKumUnits LibInterp

section
variable {R : Type} (F : FFData R)

/-- The inverse as a power. -/
def invF (x : R) : R := pw F.K x ((erase F.dec F.K.zero F.els).length - 1)

theorem len_pos_of_mem {T : Type} (x : T) : ∀ l : List T, x ∈ l → ∃ m, l.length = m + 1
  | [], h => nomatch h
  | _ :: l, _ => ⟨l.length, rfl⟩

theorem invF_mul (x : R) (hx : x ≠ F.K.zero) : F.K.mul (invF F x) x = F.K.one := by
  have hm : x ∈ erase F.dec F.K.zero F.els := mem_erase F.dec F.K.zero hx (F.comp x)
  have h := F.fer x hm
  unfold invF
  match len_pos_of_mem x _ hm with
  | ⟨m, hl⟩ =>
    rw [hl] at h ⊢
    exact h

/-- Interpolation over the field. -/
def interpF (ps : List (R × R)) : List R := interp F.K (invF F) ps

theorem interpF_ok (ps : List (R × R)) (hd : Dist (nodes ps)) (x y : R) (h : (x, y) ∈ ps) :
    ev F.K (interpF F ps) x = y :=
  interp_ok F.K (invF F) F.nozd F.one_ne (invF_mul F) ps hd x y h

theorem len_interpF (ps : List (R × R)) : (interpF F ps).length ≤ ps.length := len_interp F.K (invF F) ps

theorem interpF_unique (ps : List (R × R)) (hd : Dist (nodes ps)) (p : List R) (hp : p.length ≤ ps.length)
    (hv : ∀ x y, (x, y) ∈ ps → ev F.K p x = y) (z : R) : ev F.K p z = ev F.K (interpF F ps) z :=
  interp_unique F.K (invF F) F.nozd F.one_ne (invF_mul F) ps hd p hp hv z

end

end LibAccFFInterp

#print axioms LibAccFFInterp.len_pos_of_mem
#print axioms LibAccFFInterp.invF_mul
#print axioms LibAccFFInterp.interpF_ok
#print axioms LibAccFFInterp.len_interpF
#print axioms LibAccFFInterp.interpF_unique
