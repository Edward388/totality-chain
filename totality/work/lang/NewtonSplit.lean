/-
  lang/NewtonSplit — the splitting at the first break of the Newton polygon (TowerExists step T3, first piece). Over a
  field F (lang/ResEuclid.FieldT), y^r and a polynomial u with u(0) ≠ 0 have an explicit Bezout relation
      a y^r + b u = 1,
  built by induction on r (b is the inverse of u as a power series modulo y^r). With lang/HenselLevel0 this lifts a
  residue factorisation g ≡ y^r u (u(0) a unit) to a factor of degree r at every level: the part of g whose roots
  have positive valuation.
    cm0, cmS          the coefficients of y p
    ext_split         p = p(0) + y (tail p), coefficientwise
    split, C_mul      the same in polRing; constants multiply as constants
    pw_Y              y^r = 0^r ++ [1] in polRing
    alg_ns            the induction step as a ring identity
    bez_y             ∃ a b, a y^r + b u = 1
    bez_y_ext         the coefficientwise form used by lang/HenselLevel0.level0
  Lean 4 core plus lang/ResEuclid and lang/HenselLevel0; proofs by hand (lib_ring), no axioms.
-/
import lang.ResEuclid
import lang.HenselLevel0

namespace NewtonSplit

open DetChain LibRing
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_add coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open HenselDeg (mk_add mk_mul)
open ResEuclid (FieldT)

/-- the induction step as a ring identity. -/
theorem alg_ns {S : Type} (P : CRing S) (c L Y Yr B u0 U' ci : S) (hi : P.mul ci u0 = P.one)
    (hb : P.add (P.mul (P.add c (P.mul Y L)) Yr) (P.mul B (P.add u0 (P.mul Y U'))) = P.one) :
    P.add (P.mul (P.add L (P.neg (P.mul (P.mul c ci) U'))) (P.mul Yr Y))
      (P.mul (P.add B (P.mul (P.mul c ci) Yr)) (P.add u0 (P.mul Y U'))) = P.one := by
  calc _ = P.add (P.add (P.mul (P.add c (P.mul Y L)) Yr) (P.mul B (P.add u0 (P.mul Y U'))))
        (P.mul (P.mul c Yr) (P.add (P.mul ci u0) (P.neg P.one))) := by lib_ring
    _ = P.one := by rw [hi, hb]; lib_ring

/-- X Y = 0 + Y X. -/
theorem alg_comm {S : Type} (P : CRing S) (X Y : S) : P.mul X Y = P.add P.zero (P.mul Y X) := by
  lib_ring

/-- 1 · 1 + 0 · U = 1. -/
theorem alg_one {S : Type} (P : CRing S) (U : S) : P.add (P.mul P.one P.one) (P.mul P.zero U) = P.one := by
  lib_ring

section
variable {R : Type} (K : CRing R)

theorem coef_z0 : ∀ j : Nat, coef K [K.zero] j = K.zero
  | 0 => rfl
  | _ + 1 => rfl

theorem coef_tail : ∀ (p : List R) (j : Nat), coef K p (j + 1) = coef K p.tail j
  | [], _ => rfl
  | _ :: _, _ => rfl

/-- the constant coefficient of y p is 0. -/
theorem cm0 (t : List R) : coef K (mulR K [K.zero, K.one] t) 0 = K.zero := by
  show coef K (addR K (scal K K.zero t) (K.zero :: mulR K [K.one] t)) 0 = K.zero
  rw [coef_add, coef_scal]
  show K.add (K.mul K.zero (coef K t 0)) K.zero = K.zero
  lib_ring

/-- coefficient j + 1 of y p is coefficient j of p. -/
theorem cmS (t : List R) (j : Nat) : coef K (mulR K [K.zero, K.one] t) (j + 1) = coef K t j := by
  show coef K (addR K (scal K K.zero t) (K.zero :: mulR K [K.one] t)) (j + 1) = coef K t j
  rw [coef_add, coef_scal]
  show K.add (K.mul K.zero (coef K t (j + 1))) (coef K (addR K (scal K K.one t) (K.zero :: mulR K [] t)) j)
    = coef K t j
  rw [coef_add, coef_scal, show mulR K [] t = [] from rfl, coef_z0]
  lib_ring

/-- p = p(0) + y (tail p), coefficientwise. -/
theorem ext_split (p : List R) : Ext K p (addR K [coef K p 0] (mulR K [K.zero, K.one] p.tail)) := fun i => by
  rw [coef_add]
  cases i with
  | zero =>
    rw [cm0]
    show coef K p 0 = K.add (coef K p 0) K.zero
    lib_ring
  | succ j =>
    rw [cmS, coef_tail K p j]
    show coef K p.tail j = K.add K.zero (coef K p.tail j)
    lib_ring

/-- the product of two constants in coefficient lists. -/
theorem ext_cmul (x y : R) : Ext K (mulR K [x] [y]) [K.mul x y] := fun i =>
  match i with
  | 0 => by
    show K.add (K.mul x y) K.zero = K.mul x y
    lib_ring
  | _ + 1 => rfl

variable (Z : ZTest K)

/-- p = p(0) + y (tail p) in polRing. -/
theorem split (p : PolT K Z) :
    p = (polRing K Z).add (mk K Z [coef K p.1 0]) ((polRing K Z).mul (mk K Z [K.zero, K.one]) (mk K Z p.1.tail)) := by
  calc p = mk K Z p.1 := (mk_val K Z p).symm
    _ = mk K Z (addR K [coef K p.1 0] (mulR K [K.zero, K.one] p.1.tail)) := mk_eq K Z _ _ (ext_split K p.1)
    _ = _ := by rw [mk_add, mk_mul]

/-- the same for a list. -/
theorem split_l (u0 : R) (u' : List R) :
    mk K Z (u0 :: u') = (polRing K Z).add (mk K Z [u0]) ((polRing K Z).mul (mk K Z [K.zero, K.one]) (mk K Z u')) := by
  calc mk K Z (u0 :: u') = mk K Z (addR K [u0] (mulR K [K.zero, K.one] u')) := mk_eq K Z _ _ (ext_split K (u0 :: u'))
    _ = _ := by rw [mk_add, mk_mul]

/-- constants multiply as constants. -/
theorem C_mul (x y : R) : (polRing K Z).mul (mk K Z [x]) (mk K Z [y]) = mk K Z [K.mul x y] := by
  rw [← mk_mul]
  exact mk_eq K Z _ _ (ext_cmul K x y)

/-- the constant 0 is zero. -/
theorem C_zero : mk K Z [K.zero] = (polRing K Z).zero :=
  (mk_eq K Z [K.zero] [] (coef_z0 K)).trans rfl

/-- y^r = 0^r ++ [1]. -/
theorem pw_Y : ∀ r : Nat, pw (polRing K Z) (mk K Z [K.zero, K.one]) r = mk K Z (List.replicate r K.zero ++ [K.one])
  | 0 => rfl
  | r + 1 => by
    show (polRing K Z).mul (pw (polRing K Z) (mk K Z [K.zero, K.one]) r) (mk K Z [K.zero, K.one])
      = mk K Z (K.zero :: (List.replicate r K.zero ++ [K.one]))
    rw [pw_Y r, split_l K Z K.zero (List.replicate r K.zero ++ [K.one]), C_zero K Z]
    exact alg_comm (polRing K Z) _ _

end

section
variable {R : Type} (K : CRing R) (F : FieldT K)

/-- **Bezout for y^r and u with u(0) ≠ 0**. -/
theorem bez_y (u0 : R) (u' : List R) (h0 : F.Z.isZ u0 = false) : ∀ r : Nat,
    Exists fun a : PolT K F.Z => Exists fun b : PolT K F.Z =>
      (polRing K F.Z).add ((polRing K F.Z).mul a (pw (polRing K F.Z) (mk K F.Z [K.zero, K.one]) r))
        ((polRing K F.Z).mul b (mk K F.Z (u0 :: u'))) = (polRing K F.Z).one
  | 0 => ⟨(polRing K F.Z).one, (polRing K F.Z).zero, alg_one (polRing K F.Z) _⟩
  | r + 1 =>
    match bez_y u0 u' h0 r with
    | ⟨a, b, hb⟩ =>
      ⟨(polRing K F.Z).add (mk K F.Z a.1.tail) ((polRing K F.Z).neg ((polRing K F.Z).mul
          ((polRing K F.Z).mul (mk K F.Z [coef K a.1 0]) (mk K F.Z [F.inv u0])) (mk K F.Z u'))),
        (polRing K F.Z).add b ((polRing K F.Z).mul
          ((polRing K F.Z).mul (mk K F.Z [coef K a.1 0]) (mk K F.Z [F.inv u0]))
          (pw (polRing K F.Z) (mk K F.Z [K.zero, K.one]) r)), by
        have hi : (polRing K F.Z).mul (mk K F.Z [F.inv u0]) (mk K F.Z [u0]) = (polRing K F.Z).one := by
          rw [C_mul K F.Z, F.inv_mul u0 h0]
          rfl
        rw [split K F.Z a, split_l K F.Z u0 u'] at hb
        show (polRing K F.Z).add (_) ((polRing K F.Z).mul _ (mk K F.Z (u0 :: u'))) = _
        rw [split_l K F.Z u0 u']
        exact alg_ns (polRing K F.Z) _ _ _ _ _ _ _ _ hi hb⟩

/-- the coefficientwise form, with y^r as the list 0^r ++ [1]. -/
theorem bez_y_ext (u0 : R) (u' : List R) (h0 : F.Z.isZ u0 = false) (r : Nat) :
    Exists fun a : PolT K F.Z => Exists fun b : PolT K F.Z =>
      Ext K (addR K (mulR K a.1 (List.replicate r K.zero ++ [K.one])) (mulR K b.1 (u0 :: u'))) [K.one] :=
  match bez_y K F u0 u' h0 r with
  | ⟨a, b, h⟩ => ⟨a, b, HenselLevel0.ext_of_bez K F.Z a b _ _ (by rw [← pw_Y K F.Z r]; exact h)⟩

end

end NewtonSplit

#print axioms NewtonSplit.alg_ns
#print axioms NewtonSplit.alg_comm
#print axioms NewtonSplit.alg_one
#print axioms NewtonSplit.coef_z0
#print axioms NewtonSplit.coef_tail
#print axioms NewtonSplit.cm0
#print axioms NewtonSplit.cmS
#print axioms NewtonSplit.ext_split
#print axioms NewtonSplit.ext_cmul
#print axioms NewtonSplit.split
#print axioms NewtonSplit.split_l
#print axioms NewtonSplit.C_mul
#print axioms NewtonSplit.C_zero
#print axioms NewtonSplit.pw_Y
#print axioms NewtonSplit.bez_y
#print axioms NewtonSplit.bez_y_ext
