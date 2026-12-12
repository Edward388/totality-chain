/-
  T333 piece Mot62. found/Mot62 -- the resultant lies in the ideal (f, g) of K[x]: there are
  polynomials A, B with Res(f, g) = f A + g B as an identity of polynomials.

  Constants give a ring map K -> K[x] (cH, c |-> [c]). Writing X = [0, 1], Horner evaluation at X
  of the constant coefficients of f is f itself (horner: f = c + X f' coefficientwise). Mot54
  (res_comb, over the ring K[x] at the point X) writes the resultant of the constant-coefficient
  copies of f and g as f(X) A + g(X) B, and Mot56 (res_map) identifies that resultant with the
  constant Res(f, g). Hence Res(f, g) = f A + g B in K[x] (res_ideal).
    * cH, X; cons_add, horner, res_ideal.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot61

namespace Found.Mot62

open DetChain (CRing add_zero')
open Found.Mot53 (evalU res)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm ext_refl ext_trans trim trim_nil)
open Found.Mot58 (addR negR mulR add_congr neg_congr cons_congr mul_congr_l mul_congr_r)
open Found.Mot59 (shift_mul one_mul)
open Found.Mot60 (ZTest PolT mk mk_eq ext_mk pAdd pMul pZero polRing)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- Constants: a ring map K -> K[x]. -/
def cH : RHom K (polRing K Z) where
  f := fun c => mk K Z [c]
  add := fun a b => mk_eq K Z _ _ (ext_symm K _ _ (add_congr K _ _ _ _ (ext_mk K Z [a]) (ext_mk K Z [b])))
  mul := fun a b => mk_eq K Z _ _
    (ext_trans K _ _ _ (cons_congr K _ _ _ _ (add_zero' K (K.mul a b)).symm (ext_refl K []))
      (ext_trans K _ _ _ (mul_congr_l K [b] [a] _ (ext_symm K _ _ (ext_mk K Z [a])))
        (mul_congr_r K [b] _ (ext_symm K _ _ (ext_mk K Z [b])) _)))
  neg := fun a => mk_eq K Z _ _ (ext_symm K _ _ (neg_congr K _ _ (ext_mk K Z [a])))
  zero := Subtype.ext (trim_nil K Z.isZ Z.zero [K.zero] (fun i => match i with
    | 0 => rfl
    | _ + 1 => rfl))
  one := rfl

/-- The variable x. -/
def X : PolT K Z := mk K Z [K.zero, K.one]

theorem cons_add (c : R) (f : List R) : Ext K (addR K [c] (K.zero :: f)) (c :: f) :=
  cons_congr K _ _ _ _ (add_zero' K c) (ext_refl K f)

/-- Horner at X of the constant coefficients of f is f. -/
theorem horner : forall f : List R, evalU (polRing K Z) (X K Z) (f.map (cH K Z).f) = mk K Z f
  | [] => Subtype.ext rfl
  | c :: f => by
    show pAdd K Z (mk K Z [c]) (pMul K Z (X K Z) (evalU (polRing K Z) (X K Z) (f.map (cH K Z).f))) = mk K Z (c :: f)
    rw [horner f]
    have E0 : Ext K (mulR K [K.zero, K.one] f) (K.zero :: f) :=
      ext_trans K _ _ _ (shift_mul K [K.one] f) (cons_congr K _ _ _ _ rfl (one_mul K f))
    have E1 : Ext K (pMul K Z (X K Z) (mk K Z f)).1 (K.zero :: f) :=
      ext_trans K _ _ _ (ext_mk K Z _)
        (ext_trans K _ _ _ (mul_congr_l K _ _ _ (ext_mk K Z [K.zero, K.one]))
          (ext_trans K _ _ _ (mul_congr_r K _ _ (ext_mk K Z f) _) E0))
    exact mk_eq K Z _ _ (ext_trans K _ _ _ (add_congr K _ _ _ _ (ext_mk K Z [c]) E1) (cons_add K c f))

/-- Res(f, g) = f A + g B in K[x]. -/
theorem res_ideal (f g : List R) (n m : Nat) (hf : f.length = m + 2) (hgl : g.length = n + 1) :
    Exists fun A : PolT K Z => Exists fun B : PolT K Z =>
      (cH K Z).f (res K f g n (n + (m + 1))) =
        (polRing K Z).add ((polRing K Z).mul (mk K Z f) A) ((polRing K Z).mul (mk K Z g) B) := by
  rw [Found.Mot56.res_map K (polRing K Z) (cH K Z)]
  have hf' : (f.map (cH K Z).f).length = m + 2 := (DetN.len_map' _ f).trans hf
  have hg' : (g.map (cH K Z).f).length = n + 1 := (DetN.len_map' _ g).trans hgl
  have e := Found.Mot54.res_comb (polRing K Z) (X K Z) (f.map (cH K Z).f) (g.map (cH K Z).f) n m hf' hg'
  rw [horner K Z f, horner K Z g] at e
  exact Exists.intro _ (Exists.intro _ e)

end

end Found.Mot62

#print axioms Found.Mot62.cH
#print axioms Found.Mot62.cons_add
#print axioms Found.Mot62.horner
#print axioms Found.Mot62.res_ideal
