/-
  T333 piece Mot89. found/Mot89 -- over an algebraically closed field, a nonzero polynomial in r
  variables takes a nonzero value at some point of F^r (polynomials are determined by values).

  The zero tests of the tower are exact (isZ_exact: false means nonzero). For p /= 0 in level
  r + 1 some coefficient c passes the test as nonzero (some_nz), by induction c takes a nonzero
  value at a point pt of F^r, so the one-variable polynomial p(pt, x) has a nonzero coefficient;
  among |p| distinct points (Mot74 dlist, Mot87 find_nz, Mot72 roots_zero) one value b gives
  p(pt, b) /= 0 (Mot88 ev_succ).
    * isZ_exact, zero_of_ext, some_nz, nz_point.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot88

namespace Found.Mot89

open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot57 (coef Ext)
open Found.Mot60 (mk_eq mk_val)
open Found.Mot63 (coef_map)
open Found.Mot70 (ne_of_beq)
open Found.Mot72 (roots_zero)
open Found.Mot74 (dlist)
open Found.Mot87 (find_nz)
open Found.Mot88 (fZ tow evT ev_succ)

section
variable {R : Type} (F : Fld R)

/-- The zero tests of the tower are exact. -/
theorem isZ_exact : forall (r : Nat) (c : (tow F r).T), (tow F r).Z.isZ c = false -> c = (tow F r).K.zero -> False
  | 0, c, h => ne_of_beq F c h
  | r + 1, c, h => fun e => by
    have h' : Found.Mot61.isZP (tow F r).K (tow F r).Z c = false := h
    rw [e] at h'
    nomatch h'

/-- All coefficients zero: the polynomial is zero. -/
theorem zero_of_ext (r : Nat) (p : (tow F (r + 1)).T) (h : Ext (tow F r).K p.1 []) : p = (tow F (r + 1)).K.zero :=
  (mk_val (tow F r).K (tow F r).Z p).symm.trans
    ((mk_eq (tow F r).K (tow F r).Z _ _ h).trans (mk_val (tow F r).K (tow F r).Z (tow F (r + 1)).K.zero))

/-- A list passes the zero test everywhere, or has an index whose entry tests nonzero. -/
theorem some_nz (r : Nat) : forall l : List (tow F r).T,
    Ext (tow F r).K l [] \/ Exists fun i => (tow F r).Z.isZ (coef (tow F r).K l i) = false
  | [] => Or.inl (fun _ => rfl)
  | c :: l => by
    cases e : (tow F r).Z.isZ c with
    | false => exact Or.inr ⟨0, e⟩
    | true =>
      cases some_nz r l with
      | inl h => exact Or.inl (fun i => by
          cases i with
          | zero => exact (tow F r).Z.sound c e
          | succ j => exact h j)
      | inr h =>
        have ⟨i, hi⟩ := h
        exact Or.inr ⟨i + 1, hi⟩

/-- A nonzero polynomial in r variables has a point with nonzero value. -/
theorem nz_point (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero) :
    forall (r : Nat) (p : (tow F r).T), (p = (tow F r).K.zero -> False) ->
      Exists fun pt : List R => (evT F r pt).f p = F.zero -> False
  | 0, p, h => ⟨[], h⟩
  | r + 1, p, h => by
    cases some_nz F r p.1 with
    | inl e => exact False.elim (h (zero_of_ext F r p e))
    | inr e =>
      have ⟨i, hi⟩ := e
      have ⟨pt, hpt⟩ := nz_point closed r (coef (tow F r).K p.1 i) (isZ_exact F r _ hi)
      have ⟨L, hd, hl⟩ := dlist F closed (p.1.map (evT F r pt).f).length
      cases find_nz F (p.1.map (evT F r pt).f) L with
      | inl h1 =>
        have E := roots_zero F L _ hd (Nat.le_of_eq hl.symm) h1
        have t := E i
        rw [coef_map] at t
        exact False.elim (hpt t)
      | inr h2 =>
        have ⟨b, hb⟩ := h2
        exact ⟨b :: pt, by rw [ev_succ]; exact hb⟩

end

end Found.Mot89

#print axioms Found.Mot89.isZ_exact
#print axioms Found.Mot89.zero_of_ext
#print axioms Found.Mot89.some_nz
#print axioms Found.Mot89.nz_point
