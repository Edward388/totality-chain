/-
  T333 piece Mot57. found/Mot57 -- dense polynomials in one variable and their canonical form
  (toward the polynomial ring as a commutative ring, so that the resultant of Mot53 is a
  polynomial in the remaining variables).

  A polynomial is a list of coefficients a_0, a_1, ... (coef reads a_i, zero beyond the end); two
  lists are coefficient-equal (Ext) when every coefficient agrees. Given a zero test isZ (sound:
  isZ a = true gives a = 0, and isZ 0 = true), trim removes trailing zero coefficients (cz puts a
  coefficient in front unless it would be a lone zero). trim keeps every coefficient (coef_trim),
  and coefficient-equal lists have the same trimmed form (trim_ext): trim is a canonical form, and
  trim (trim l) = trim l (trim_trim).
    * coef, Ext, cz, trim;
    * ext_refl, ext_symm, ext_trans, coef_cz, coef_trim, ext_trim, trim_nil, trim_ext, trim_trim.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot56

namespace Found.Mot57

open DetChain (CRing)

section
variable {R : Type} (K : CRing R) (isZ : R -> Bool)

/-- The i-th coefficient. -/
def coef : List R -> Nat -> R
  | [], _ => K.zero
  | a :: _, 0 => a
  | _ :: l, i + 1 => coef l i

/-- Coefficient-equal lists. -/
def Ext (p q : List R) : Prop := forall i, coef K p i = coef K q i

theorem ext_refl (p : List R) : Ext K p p := fun _ => rfl
theorem ext_symm (p q : List R) (h : Ext K p q) : Ext K q p := fun i => (h i).symm
theorem ext_trans (p q r : List R) (h1 : Ext K p q) (h2 : Ext K q r) : Ext K p r := fun i => (h1 i).trans (h2 i)

/-- Put a in front, unless the result would be a lone zero. -/
def cz (a : R) : List R -> List R
  | [] => match isZ a with
    | true => []
    | false => [a]
  | b :: t => a :: b :: t

/-- Remove trailing zero coefficients. -/
def trim : List R -> List R
  | [] => []
  | a :: l => cz isZ a (trim l)

theorem coef_cz (hs : forall a, isZ a = true -> a = K.zero) (a : R) :
    forall (l : List R) (i : Nat), coef K (cz isZ a l) i = coef K (a :: l) i
  | [], i => by
    cases e : isZ a with
    | true =>
      have t : cz isZ a [] = [] := by
        show (match isZ a with | true => [] | false => [a]) = []
        rw [e]
      rw [t]
      cases i with
      | zero => exact (hs a e).symm
      | succ i => rfl
    | false =>
      have t : cz isZ a [] = [a] := by
        show (match isZ a with | true => [] | false => [a]) = [a]
        rw [e]
      rw [t]
  | _ :: _, _ => rfl

theorem coef_trim (hs : forall a, isZ a = true -> a = K.zero) : forall (l : List R) (i : Nat), coef K (trim isZ l) i = coef K l i
  | [], _ => rfl
  | a :: l, i => by
    show coef K (cz isZ a (trim isZ l)) i = coef K (a :: l) i
    rw [coef_cz K isZ hs a (trim isZ l) i]
    cases i with
    | zero => rfl
    | succ i => exact coef_trim hs l i

theorem ext_trim (hs : forall a, isZ a = true -> a = K.zero) (l : List R) : Ext K (trim isZ l) l := coef_trim K isZ hs l

theorem trim_nil (hz : isZ K.zero = true) : forall p : List R, Ext K p [] -> trim isZ p = []
  | [], _ => rfl
  | a :: p, h => by
    have h0 : a = K.zero := h 0
    show cz isZ a (trim isZ p) = []
    rw [trim_nil hz p (fun i => h (i + 1)), h0]
    show (match isZ K.zero with | true => [] | false => [K.zero]) = []
    rw [hz]

/-- Coefficient-equal lists have the same trimmed form. -/
theorem trim_ext (hz : isZ K.zero = true) : forall p q : List R, Ext K p q -> trim isZ p = trim isZ q
  | [], q, h => (trim_nil K isZ hz q (ext_symm K _ _ h)).symm
  | a :: p, [], h => trim_nil K isZ hz (a :: p) h
  | a :: p, b :: q, h => by
    have h0 : a = b := h 0
    show cz isZ a (trim isZ p) = cz isZ b (trim isZ q)
    rw [h0, trim_ext hz p q (fun i => h (i + 1))]

theorem trim_trim (hs : forall a, isZ a = true -> a = K.zero) (hz : isZ K.zero = true) (l : List R) :
    trim isZ (trim isZ l) = trim isZ l :=
  trim_ext K isZ hz _ _ (ext_trim K isZ hs l)

end

end Found.Mot57

#print axioms Found.Mot57.ext_refl
#print axioms Found.Mot57.ext_symm
#print axioms Found.Mot57.ext_trans
#print axioms Found.Mot57.coef_cz
#print axioms Found.Mot57.coef_trim
#print axioms Found.Mot57.ext_trim
#print axioms Found.Mot57.trim_nil
#print axioms Found.Mot57.trim_ext
#print axioms Found.Mot57.trim_trim
