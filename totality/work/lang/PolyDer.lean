/-
  lang/PolyDer — the formal derivative D x = x' on ℤ[y] (nz ∘ derZ) and its rules (P1j tool J5d-1).
  Coefficientwise cf (D x) i = (i + 1) cf x (i + 1), so D is additive and commutes with constants; D(y x) = x + y D x;
  then the Leibniz rule by induction on the coefficient list (x = c + y q), and D(y^(m+1)) = (m + 1) y^m.
    cf_derAux, cf_derZ, D, cfD, cfNegT           the derivative and its coefficients
    D_add, D_neg, D_mulc, D_cst, D_zero, D_Y   linearity, constants, multiplication by y
    D_mul_list, D_mul                     **Leibniz**: D(xy) = D x · y + x · D y
    D_pwY                                 D(y^(m+1)) = (m + 1) y^m
  Lean 4 core plus lang/CycPkAut, lang/CycSqf; proofs by hand (lib_ring, lib_nat, lib_int), no axioms.
-/
import lang.CycPkAut
import lang.CycSqf

namespace PolyDer

open NumField ZPDeg ZPRing PDiv CycAut

theorem cf_derAux : ∀ (p : ZP) (k i : Nat), cf (derAux k p) i = Int.ofNat (k + i) * cf p i
  | [], k, i => by
    show cf [] i = Int.ofNat (k + i) * cf [] i
    rw [cf_nil]
    lib_int
  | _ :: _, _, 0 => rfl
  | _ :: p, k, i + 1 => by
    show cf (derAux (k + 1) p) i = Int.ofNat (k + (i + 1)) * cf p i
    rw [cf_derAux p (k + 1) i, (by lib_nat : k + 1 + i = k + (i + 1))]

theorem cf_derZ : ∀ (l : ZP) (i : Nat), cf (derZ l) i = Int.ofNat (i + 1) * cf l (i + 1)
  | [], i => by
    show cf [] i = Int.ofNat (i + 1) * cf [] (i + 1)
    rw [cf_nil, cf_nil]
    lib_int
  | _ :: p, i => by
    show cf (derAux 1 p) i = Int.ofNat (i + 1) * cf p i
    rw [cf_derAux, (by lib_nat : 1 + i = i + 1)]

/-- the derivative. -/
def D (x : T) : T := nz (derZ x.1)

theorem cfD (x : T) (i : Nat) : cf (D x).1 i = Int.ofNat (i + 1) * cf x.1 (i + 1) := (cf_nz _ i).trans (cf_derZ _ i)

theorem cfNegT (a : T) (i : Nat) : cf (polyR.neg a).1 i = - cf a.1 i := cfN a i

theorem D_add (x y : T) : D (polyR.add x y) = polyR.add (D x) (D y) := eqT _ _ fun i => by
  rw [cfD, FpPoly.cfAddT, FpPoly.cfAddT, cfD, cfD]
  lib_int

theorem D_neg (x : T) : D (polyR.neg x) = polyR.neg (D x) := eqT _ _ fun i => by
  rw [cfD, cfNegT, cfNegT, cfD]
  lib_int

theorem D_mulc (x : T) (c : Int) : D (polyR.mul x (cst c)) = polyR.mul (D x) (cst c) := eqT _ _ fun i => by
  rw [cfD, FpPoly.cf_mulc, FpPoly.cf_mulc, cfD]
  lib_int

theorem D_cst (c : Int) : D (cst c) = polyR.zero := eqT _ _ fun i => by
  rw [cfD, CycPk.cf_zeroT]
  show Int.ofNat (i + 1) * cf (nz [c]).1 (i + 1) = 0
  rw [cf_nz]
  show Int.ofNat (i + 1) * cf [] i = 0
  rw [cf_nil]
  lib_int

theorem D_zero : D polyR.zero = polyR.zero := eqT _ _ fun i => by
  rw [cfD, CycPk.cf_zeroT, CycPk.cf_zeroT]
  lib_int

theorem D_Y (x : T) : D (polyR.mul Y x) = polyR.add x (polyR.mul Y (D x)) := eqT _ _ fun i =>
  match i with
  | 0 => by
    rw [cfD, CycPk.cfY, FpPoly.cfAddT, CycPkAut.cfY0]
    show (1 : Int) * cf x.1 0 = cf x.1 0 + 0
    lib_int
  | i + 1 => by
    rw [cfD, CycPk.cfY, FpPoly.cfAddT, CycPk.cfY, cfD, (show Int.ofNat (i + 1 + 1) = Int.ofNat (i + 1) + 1 from rfl)]
    lib_int

theorem nz_nil : nz [] = polyR.zero := rfl

theorem D_mul_list : ∀ (l : ZP) (y : T),
    D (polyR.mul (nz l) y) = polyR.add (polyR.mul (D (nz l)) y) (polyR.mul (nz l) (D y))
  | [], y => by
    rw [nz_nil, (by lib_ring : polyR.mul polyR.zero y = polyR.zero), D_zero]
    lib_ring
  | c :: q, y => by
    rw [CycSqf.nz_cons c q,
      (by lib_ring : polyR.mul (polyR.add (cst c) (polyR.mul Y (nz q))) y
        = polyR.add (polyR.mul y (cst c)) (polyR.mul Y (polyR.mul (nz q) y))),
      D_add, D_mulc, D_Y, D_mul_list q y, D_add, D_cst, D_Y]
    lib_ring

/-- **the Leibniz rule**. -/
theorem D_mul (x y : T) : D (polyR.mul x y) = polyR.add (polyR.mul (D x) y) (polyR.mul x (D y)) := by
  have h := D_mul_list x.1 y
  rw [CycSqf.nz_val] at h
  exact h

theorem D_one : D polyR.one = polyR.zero := D_cst 1

/-- D(y^(m+1)) = (m + 1) y^m. -/
theorem D_pwY : ∀ m, D (Frobenius.pw polyR Y (m + 1)) = polyR.mul (cst (Int.ofNat (m + 1))) (Frobenius.pw polyR Y m)
  | 0 => by
    show D (polyR.mul polyR.one Y) = polyR.mul (cst (Int.ofNat 1)) polyR.one
    rw [(by lib_ring : polyR.mul polyR.one Y = polyR.mul Y polyR.one), D_Y, D_one, CycSqf.cst_one]
    lib_ring
  | m + 1 => by
    show D (polyR.mul (Frobenius.pw polyR Y (m + 1)) Y) = polyR.mul (cst (Int.ofNat (m + 1 + 1))) (Frobenius.pw polyR Y (m + 1))
    rw [(by lib_ring : polyR.mul (Frobenius.pw polyR Y (m + 1)) Y = polyR.mul Y (Frobenius.pw polyR Y (m + 1))),
      D_Y, D_pwY m, CycSqf.cst_succ (m + 1), CycSqf.pw_s Y m]
    lib_ring

end PolyDer

#print axioms PolyDer.cf_derAux
#print axioms PolyDer.cf_derZ
#print axioms PolyDer.D
#print axioms PolyDer.cfD
#print axioms PolyDer.cfNegT
#print axioms PolyDer.D_add
#print axioms PolyDer.D_neg
#print axioms PolyDer.D_mulc
#print axioms PolyDer.D_cst
#print axioms PolyDer.D_zero
#print axioms PolyDer.D_Y
#print axioms PolyDer.nz_nil
#print axioms PolyDer.D_mul_list
#print axioms PolyDer.D_mul
#print axioms PolyDer.D_one
#print axioms PolyDer.D_pwY
