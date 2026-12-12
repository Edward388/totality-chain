/-
  lang/PolQuotZ — the quotient ring S[y]/(G) for a monic G = h ++ [1] over any commutative ring S with a zero test
  (Trager norms, LGL P2d-0 T4: S = Q[x], so that the multiplication matrix of g in K[x] = Q[x][y]/(G) has entries in
  Q[x]). lang/PolQuot asks for a field (ResEuclid.FieldT) but uses only its zero test: this is the same construction
  with a zero test (Mot60.ZTest) alone.
    nzLead, topC, topNZ, topNZ_none, topNZ_some     the top nonzero coefficient (ResEuclid, zero test only)
    Gm, uniq                  a multiple of the monic G with at most deg G coefficients is 0
    red, red_spec, red_len, short_sub, red_congr, red_cg, red_short, red_red      the remainder modulo G
    QT, qred, qval_inj, qred_eq, cg_val, qRing      the quotient ring of reduced polynomials
  Lean 4 core plus lang/PolQuot; proofs by hand (lib_ring), no axioms.
-/
import lang.PolQuot

namespace PolQuotZ

open DetChain LibRing
open Found.Mot57 (coef Ext ext_symm ext_trans ext_refl trim cz)
open Found.Mot58 (addR negR scal mulR coef_add coef_scal mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk mk_val)
open HenselDeg (mk_add mk_mul)
open PolQuot (Cg cg_refl cg_symm cg_trans cg_add cg_mul cg_neg cg_of_eq cg_of_spec diff_of_cg eq_of_diff zero_mul_g
  coef_len len_cz len_trim len_addR_le len_negR len_app1 coef_app_len coef_top)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- the leading-coefficient decision for a lone coefficient. -/
def nzLead (a : R) : Bool → Option (List R × R)
  | true => none
  | false => some ([], a)

/-- one step of stripping from the top. -/
def topC (a : R) : Option (List R × R) → Option (List R × R)
  | some bc => some (a :: bc.1, bc.2)
  | none => nzLead a (Z.isZ a)

/-- none if q is coefficient-zero, else some (b, c) with q = b ++ [c] up to trailing zeros and c ≠ 0. -/
def topNZ : List R → Option (List R × R)
  | [] => none
  | a :: l => topC K Z a (topNZ l)

theorem topNZ_none : ∀ q : List R, topNZ K Z q = none → Ext K q []
  | [], _ => ext_refl K _
  | a :: l, h => by
    cases hl : topNZ K Z l with
    | some bc =>
      have e : topNZ K Z (a :: l) = some (a :: bc.1, bc.2) := by
        show topC K Z a (topNZ K Z l) = _
        rw [hl]
        rfl
      rw [e] at h
      exact nomatch h
    | none =>
      cases ha : Z.isZ a with
      | false =>
        have e : topNZ K Z (a :: l) = some ([], a) := by
          show topC K Z a (topNZ K Z l) = _
          rw [hl]
          show nzLead a (Z.isZ a) = _
          rw [ha]
          rfl
        rw [e] at h
        exact nomatch h
      | true =>
        exact fun i => match i with
          | 0 => Z.sound a ha
          | j + 1 => topNZ_none l hl j

theorem topNZ_some : ∀ (q : List R) (bc : List R × R), topNZ K Z q = some bc →
    Z.isZ bc.2 = false ∧ Ext K q (bc.1 ++ [bc.2]) ∧ bc.1.length + 1 ≤ q.length
  | [], _, h => nomatch h
  | a :: l, bc, h => by
    cases hl : topNZ K Z l with
    | some bc' =>
      have e : topNZ K Z (a :: l) = some (a :: bc'.1, bc'.2) := by
        show topC K Z a (topNZ K Z l) = _
        rw [hl]
        rfl
      rw [e] at h
      have hb := Option.some.inj h
      subst hb
      have ih := topNZ_some l bc' hl
      exact ⟨ih.1, fun i => match i with
        | 0 => rfl
        | j + 1 => ih.2.1 j, Nat.succ_le_succ ih.2.2⟩
    | none =>
      cases ha : Z.isZ a with
      | true =>
        have e : topNZ K Z (a :: l) = none := by
          show topC K Z a (topNZ K Z l) = _
          rw [hl]
          show nzLead a (Z.isZ a) = _
          rw [ha]
          rfl
        rw [e] at h
        exact nomatch h
      | false =>
        have e : topNZ K Z (a :: l) = some ([], a) := by
          show topC K Z a (topNZ K Z l) = _
          rw [hl]
          show nzLead a (Z.isZ a) = _
          rw [ha]
          rfl
        rw [e] at h
        have hb := Option.some.inj h
        subst hb
        exact ⟨ha, fun i => match i with
          | 0 => rfl
          | j + 1 => topNZ_none K Z l hl j, Nat.succ_le_succ (Nat.zero_le _)⟩


theorem mk_nil_ext (q : List R) (h : Ext K q []) : mk K Z q = (polRing K Z).zero :=
  mk_eq K Z q [] h

end

/-! ## the quotient ring -/

section
variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

/-- the monic modulus G = h ++ [1] in polRing. -/
abbrev Gm : PolT K Z := mk K Z (h ++ [K.one])

/-- **uniqueness**: a polynomial with at most r = h.length coefficients that is a multiple of G is zero. -/
theorem uniq (z s : PolT K Z) (hz : z.1.length ≤ h.length) (he : z = (polRing K Z).mul s (Gm K Z h)) :
    z = (polRing K Z).zero := by
  cases hs : topNZ K Z s.1 with
  | none =>
    have s0 : s = (polRing K Z).zero := (mk_val K Z s).symm.trans (mk_nil_ext K Z s.1 (topNZ_none K Z s.1 hs))
    rw [s0] at he
    exact zero_mul_g (polRing K Z) (Gm K Z h) z he
  | some bc =>
    have hS := topNZ_some K Z s.1 bc hs
    have e1 : Ext K z.1 (mulR K (bc.1 ++ [bc.2]) (h ++ [K.one])) := by
      have e0 : z.1 = (mk K Z (mulR K s.1 (Gm K Z h).1)).1 := congrArg Subtype.val he
      rw [e0]
      exact ext_trans K _ _ _ (ext_mk K Z _)
        (ext_trans K _ _ _ (mul_congr_r K _ _ (ext_mk K Z (h ++ [K.one])) s.1)
          (mul_congr_l K (h ++ [K.one]) s.1 _ hS.2.1))
    have c0 : bc.2 = K.zero := by
      have t := e1 (h.length + bc.1.length)
      rw [coef_top K h bc.2 bc.1, coef_len K z.1 _ (Nat.le_trans hz (Nat.le_add_right _ _))] at t
      exact t.symm
    have c1 : Z.isZ bc.2 = true := by rw [c0]; exact Z.zero
    have c2 := hS.1
    rw [c1] at c2
    exact nomatch c2

/-- the remainder of the division by G. -/
def red (x : PolT K Z) : PolT K Z := mk K Z (MonicDiv.divM K h x.1).2

theorem red_spec (x : PolT K Z) :
    x = (polRing K Z).add ((polRing K Z).mul (mk K Z (MonicDiv.divM K h x.1).1) (Gm K Z h)) (red K Z h x) := by
  have e : mk K Z x.1 = mk K Z (addR K (mulR K (MonicDiv.divM K h x.1).1 (h ++ [K.one])) (MonicDiv.divM K h x.1).2) :=
    mk_eq K Z _ _ (MonicDiv.divM_ext K h x.1)
  rw [mk_add, mk_mul, mk_val] at e
  exact e

theorem red_len (x : PolT K Z) : (red K Z h x).1.length ≤ h.length :=
  Nat.le_trans (len_trim Z.isZ _) (Nat.le_of_eq (MonicDiv.divM_len K h x.1))

/-- a difference of two short polynomials is short. -/
theorem short_sub (a b : PolT K Z) (ha : a.1.length ≤ h.length) (hb : b.1.length ≤ h.length) :
    ((polRing K Z).add a ((polRing K Z).neg b)).1.length ≤ h.length := by
  have hn : ((polRing K Z).neg b).1.length ≤ h.length :=
    Nat.le_trans (len_trim Z.isZ _) (Nat.le_trans (Nat.le_of_eq (len_negR K b.1)) hb)
  exact Nat.le_trans (len_trim Z.isZ _) (len_addR_le K h.length a.1 _ ha hn)

/-- **congruent polynomials have the same remainder**. -/
theorem red_congr (x y : PolT K Z) (hc : Cg (polRing K Z) (Gm K Z h) x y) : red K Z h x = red K Z h y := by
  have c1 : Cg (polRing K Z) (Gm K Z h) (red K Z h x) (red K Z h y) :=
    cg_trans _ _ _ _ _ (cg_of_spec _ _ _ _ _ (red_spec K Z h x))
      (cg_trans _ _ _ _ _ hc (cg_symm _ _ _ _ (cg_of_spec _ _ _ _ _ (red_spec K Z h y))))
  obtain ⟨s, hs⟩ := diff_of_cg _ _ _ _ c1
  exact eq_of_diff (polRing K Z) _ _
    (uniq K Z h _ s (short_sub K Z h _ _ (red_len K Z h x) (red_len K Z h y)) hs)

theorem red_cg (x : PolT K Z) : Cg (polRing K Z) (Gm K Z h) (red K Z h x) x :=
  cg_of_spec _ _ _ _ _ (red_spec K Z h x)

/-- **a short polynomial is its own remainder**. -/
theorem red_short (x : PolT K Z) (hx : x.1.length ≤ h.length) : red K Z h x = x := by
  obtain ⟨s, hs⟩ := diff_of_cg _ _ _ _ (red_cg K Z h x)
  exact eq_of_diff (polRing K Z) _ _ (uniq K Z h _ s (short_sub K Z h _ _ (red_len K Z h x) hx) hs)

theorem red_red (x : PolT K Z) : red K Z h (red K Z h x) = red K Z h x :=
  red_short K Z h _ (red_len K Z h x)

/-- the reduced polynomials. -/
def QT : Type := { x : PolT K Z // red K Z h x = x }

/-- the class of a polynomial. -/
def qred (x : PolT K Z) : QT K Z h := ⟨red K Z h x, red_red K Z h x⟩

theorem qval_inj (a b : QT K Z h) (e : a.1 = b.1) : a = b := Subtype.ext e

theorem qred_eq (x y : PolT K Z) (hc : Cg (polRing K Z) (Gm K Z h) x y) : qred K Z h x = qred K Z h y :=
  Subtype.ext (red_congr K Z h x y hc)

theorem cg_val (a : QT K Z h) (x : PolT K Z) (hx : Cg (polRing K Z) (Gm K Z h) a.1 x) : qred K Z h x = a :=
  Subtype.ext ((red_congr K Z h x a.1 (cg_symm _ _ _ _ hx)).trans a.2)

/-- **the quotient ring k[y]/(G)**. -/
def qRing : CRing (QT K Z h) where
  add := fun a b => qred K Z h ((polRing K Z).add a.1 b.1)
  mul := fun a b => qred K Z h ((polRing K Z).mul a.1 b.1)
  neg := fun a => qred K Z h ((polRing K Z).neg a.1)
  zero := qred K Z h (polRing K Z).zero
  one := qred K Z h (polRing K Z).one
  add_assoc := fun a b c => qred_eq K Z h _ _
    (cg_trans _ _ _ _ _ (cg_add _ _ _ _ _ _ (red_cg K Z h _) (cg_refl _ _ c.1))
      (cg_trans _ _ _ _ _ (cg_of_eq _ _ _ _ ((polRing K Z).add_assoc a.1 b.1 c.1))
        (cg_symm _ _ _ _ (cg_add _ _ _ _ _ _ (cg_refl _ _ a.1) (red_cg K Z h _)))))
  add_comm := fun a b => qred_eq K Z h _ _ (cg_of_eq _ _ _ _ ((polRing K Z).add_comm a.1 b.1))
  zero_add := fun a => cg_val K Z h a _
    (cg_symm _ _ _ _ (cg_trans _ _ _ _ _ (cg_add _ _ _ _ _ _ (red_cg K Z h _) (cg_refl _ _ a.1))
      (cg_of_eq _ _ _ _ ((polRing K Z).zero_add a.1))))
  add_neg := fun a => qred_eq K Z h _ _
    (cg_trans _ _ _ _ _ (cg_add _ _ _ _ _ _ (cg_refl _ _ a.1) (red_cg K Z h _))
      (cg_of_eq _ _ _ _ ((polRing K Z).add_neg a.1)))
  mul_assoc := fun a b c => qred_eq K Z h _ _
    (cg_trans _ _ _ _ _ (cg_mul _ _ _ _ _ _ (red_cg K Z h _) (cg_refl _ _ c.1))
      (cg_trans _ _ _ _ _ (cg_of_eq _ _ _ _ ((polRing K Z).mul_assoc a.1 b.1 c.1))
        (cg_symm _ _ _ _ (cg_mul _ _ _ _ _ _ (cg_refl _ _ a.1) (red_cg K Z h _)))))
  mul_comm := fun a b => qred_eq K Z h _ _ (cg_of_eq _ _ _ _ ((polRing K Z).mul_comm a.1 b.1))
  one_mul := fun a => cg_val K Z h a _
    (cg_symm _ _ _ _ (cg_trans _ _ _ _ _ (cg_mul _ _ _ _ _ _ (red_cg K Z h _) (cg_refl _ _ a.1))
      (cg_of_eq _ _ _ _ ((polRing K Z).one_mul a.1))))
  distrib := fun a b c => qred_eq K Z h _ _
    (cg_trans _ _ _ _ _ (cg_mul _ _ _ _ _ _ (cg_refl _ _ a.1) (red_cg K Z h _))
      (cg_trans _ _ _ _ _ (cg_of_eq _ _ _ _ ((polRing K Z).distrib a.1 b.1 c.1))
        (cg_symm _ _ _ _ (cg_add _ _ _ _ _ _ (red_cg K Z h _) (red_cg K Z h _)))))

end

end PolQuotZ

#print axioms PolQuotZ.topNZ_none
#print axioms PolQuotZ.topNZ_some
#print axioms PolQuotZ.uniq
#print axioms PolQuotZ.red_spec
#print axioms PolQuotZ.red_len
#print axioms PolQuotZ.short_sub
#print axioms PolQuotZ.red_congr
#print axioms PolQuotZ.red_cg
#print axioms PolQuotZ.red_short
#print axioms PolQuotZ.red_red
#print axioms PolQuotZ.qval_inj
#print axioms PolQuotZ.qred_eq
#print axioms PolQuotZ.cg_val
#print axioms PolQuotZ.mk_nil_ext
