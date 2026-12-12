/-
  lang/NormScalar — the norm of a scalar (Trager norms, LGL P2d-0, T4). In Q = S[y]/(G), G = h ++ [1] monic of
  degree m = h.length (lang/PolQuotZ, lang/MulMat), the powers θ^j (j < m) are the monomials y^j, so the
  multiplication matrix of ι(c) is c · I and
      N(ι(c)) = c^m.                                                                          (norm_scalar)
    mono, coef_mono, len_mono, ext_x, pw_mono, coord_pw     θ^j = class of y^j, coord_i(θ^j) = δ_ij for j < m
    z0_cols, map_shc_cols, powK, det_diag, peq_cols2        det_t (c · I) = c^t
    norm_scalar                                             the theorem
  Lean 4 core plus lang/MulMat; proofs by hand, no axioms.
-/
import lang.MulMat

namespace NormScalar

open DetChain DetN DetTri
open Found.Mot57 (coef Ext)
open Found.Mot58 (mulR coef_add)
open Found.Mot60 (ZTest mk mk_eq ext_mk)
open HenselDeg (mk_mul)
open PolQuot (len_trim)
open PolQuotZ (QT qRing qred red red_short)
open AdjRootZ (iota theta qred_mul)
open MulMat (coord coord_scal pwQ Tcol colsF normQ)
open DetMulN (uv)

variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

/-- the monomial y^j. -/
def mono : Nat → List R
  | 0 => [K.one]
  | j + 1 => K.zero :: mono j

theorem coef_mono : ∀ j i : Nat, coef K (mono K j) i = uv K j i
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | j + 1, i + 1 => coef_mono j i

theorem len_mono : ∀ j : Nat, (mono K j).length = j + 1
  | 0 => rfl
  | j + 1 => congrArg (· + 1) (len_mono j)

/-- multiplying by y shifts. -/
theorem ext_x (p : List R) : Ext K (mulR K [K.zero, K.one] p) (K.zero :: p) := fun i => by
  have e := NewtonSplit.ext_split K (K.zero :: p) i
  rw [coef_add] at e
  have z : coef K [coef K (K.zero :: p) 0] i = K.zero := by
    cases i with
    | zero => rfl
    | succ _ => rfl
  rw [z, K.zero_add] at e
  exact e.symm

theorem pw_mono : ∀ j : Nat, pwQ K Z h j = qred K Z h (mk K Z (mono K j))
  | 0 => rfl
  | j + 1 => by
    show (qRing K Z h).mul (pwQ K Z h j) (theta K Z h) = qred K Z h (mk K Z (K.zero :: mono K j))
    rw [pw_mono j, (qRing K Z h).mul_comm]
    show (qRing K Z h).mul (qred K Z h (mk K Z [K.zero, K.one])) (qred K Z h (mk K Z (mono K j))) = _
    rw [← qred_mul, ← mk_mul]
    exact congrArg (qred K Z h) (mk_eq K Z _ _ (ext_x K (mono K j)))

/-- **coord_i (θ^j) = δ_ij** for j < m. -/
theorem coord_pw (i j : Nat) (hj : j + 1 ≤ h.length) : coord K Z h i (pwQ K Z h j) = uv K j i := by
  rw [pw_mono]
  have hs : (mk K Z (mono K j)).1.length ≤ h.length :=
    Nat.le_trans (len_trim Z.isZ _) (Nat.le_trans (Nat.le_of_eq (len_mono K j)) hj)
  show coef K (red K Z h (mk K Z (mono K j))).1 i = _
  rw [red_short K Z h _ hs, ext_mk K Z _ i, coef_mono]

theorem z0_cols : ∀ (t : Nat) (G : Nat → Nat → R), (∀ i, G i 0 = K.zero) → Z0 K (colsF G t)
  | 0, _, _ => trivial
  | t + 1, G, hG => ⟨hG 0, z0_cols t (fun i => G (i + 1)) (fun i => hG (i + 1))⟩

theorem map_shc_cols : ∀ (t : Nat) (G : Nat → Nat → R), (colsF G t).map shc = colsF (fun i j => G i (j + 1)) t
  | 0, _ => rfl
  | t + 1, G => congrArg (List.cons (shc (G 0))) (map_shc_cols t (fun i => G (i + 1)))

/-- c^t. -/
def powK (c : R) : Nat → R
  | 0 => K.one
  | t + 1 => K.mul c (powK c t)

/-- **det_t (c · I) = c^t.** -/
theorem det_diag (c : R) : ∀ t : Nat, det K t (colsF (fun i j => K.mul c (uv K j i)) t) = powK K c t
  | 0 => rfl
  | t + 1 => by
    have hz : Z0 K (colsF (fun i j => K.mul c (uv K j (i + 1))) t) :=
      z0_cols K t _ (fun i => by
        show K.mul c K.zero = K.zero
        exact mul_zero K c)
    show det K (t + 1) ((fun j => K.mul c (uv K j 0)) :: colsF (fun i j => K.mul c (uv K j (i + 1))) t)
      = K.mul c (powK K c t)
    rw [det_first K t _ _ hz, map_shc_cols]
    show K.mul (K.mul c (uv K 0 0)) (det K t (colsF (fun i j => K.mul c (uv K j i)) t)) = _
    rw [det_diag c t]
    show K.mul (K.mul c K.one) (powK K c t) = K.mul c (powK K c t)
    rw [K.mul_comm c K.one, K.one_mul]

theorem peq_cols2 (m : Nat) : ∀ (t : Nat) (F G : Nat → Nat → R), (∀ i j, i < t → j < m → F i j = G i j) →
    PeqB m (colsF F t) (colsF G t)
  | 0, _, _, _ => trivial
  | t + 1, F, G, hFG => ⟨fun r hr => hFG 0 r (Nat.zero_lt_succ t) hr,
      peq_cols2 m t (fun i => F (i + 1)) (fun i => G (i + 1))
        (fun i j hi hj => hFG (i + 1) j (Nat.succ_lt_succ hi) hj)⟩

/-- **N(ι(c)) = c^m.** -/
theorem norm_scalar (c : R) : normQ K Z h ((iota K Z h).f c) = powK K c h.length := by
  show det K h.length (colsF (Tcol K Z h ((iota K Z h).f c)) h.length) = _
  rw [det_congr K h.length _ _ (peq_cols2 h.length h.length (Tcol K Z h ((iota K Z h).f c)) (fun i j => K.mul c (uv K j i))
    (fun i j _ hj => by
      show coord K Z h i ((qRing K Z h).mul ((iota K Z h).f c) (pwQ K Z h j)) = _
      rw [coord_scal, coord_pw K Z h i j (Nat.succ_le_of_lt hj)]))]
  exact det_diag K c h.length

end NormScalar

#print axioms NormScalar.coef_mono
#print axioms NormScalar.len_mono
#print axioms NormScalar.ext_x
#print axioms NormScalar.pw_mono
#print axioms NormScalar.coord_pw
#print axioms NormScalar.z0_cols
#print axioms NormScalar.map_shc_cols
#print axioms NormScalar.det_diag
#print axioms NormScalar.peq_cols2
#print axioms NormScalar.norm_scalar
