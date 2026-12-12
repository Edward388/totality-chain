/-
  lib/Eta27Int.lean — T46 shared library (G1103): 27a-eta over ℤ, coefficientwise.

    int_no2      a + a = 0 ⇒ a = 0 in ℤ
    eta27_int    in ℤ[q]/(q^{M'+1}) (M' ≥ 1): q(q³;q³)²(q⁹;q⁹)² = Σ_{x≡1, y≡0 (3)} x q^{x²−xy+y²}
    eta27_coeff  for every d ≤ M', the coefficients of q^d agree
  (Eta27Final.eta27_full with R = ℤ.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Eta27Final

namespace LibEta27Int
open DetChain LibRing LibSum LibSemi LibInt LibTPoly LibTPChar LibQPoch LibZSum LibLat27Term LibEta27Final

theorem int_no2 (a : Int) (h : LibInt.intR.add a a = LibInt.intR.zero) : a = LibInt.intR.zero := by
  have h' : 2 * a = 2 * 0 := by
    have : a + a = 0 := h
    calc 2 * a = a + a := by lib_int
      _ = 0 := this
      _ = 2 * 0 := by lib_int
  exact LibCl6Term.cancel2 a 0 h'

/-- **27a-eta over ℤ (truncated).** -/
theorem eta27_int (M' : Nat) (hM : 1 ≤ M') :
    (tpR LibInt.intR M').mul (X LibInt.intR M')
      ((tpR LibInt.intR M').mul ((tpR LibInt.intR M').mul (qp (tpR LibInt.intR M') (pw (tpR LibInt.intR M') (X LibInt.intR M') 3) M') (qp (tpR LibInt.intR M') (pw (tpR LibInt.intR M') (X LibInt.intR M') 3) M'))
        ((tpR LibInt.intR M').mul (qp (tpR LibInt.intR M') (pw (tpR LibInt.intR M') (X LibInt.intR M') 9) M') (qp (tpR LibInt.intR M') (pw (tpR LibInt.intR M') (X LibInt.intR M') 9) M')))
    = zs (tpR LibInt.intR M') (fun s => zs (tpR LibInt.intR M') (fun w => L27 (tpR LibInt.intR M') (X LibInt.intR M') s w) (2 * (M' + 1))) (M' + 1) :=
  eta27_full LibInt.intR M' hM int_no2

/-- **27a-eta, coefficient form**: the coefficient of q^d agrees on both sides for every d ≤ M'. -/
theorem eta27_coeff (M' : Nat) (hM : 1 ≤ M') (d : Nat) :
    coeff LibInt.intR M' ((tpR LibInt.intR M').mul (X LibInt.intR M')
      ((tpR LibInt.intR M').mul ((tpR LibInt.intR M').mul (qp (tpR LibInt.intR M') (pw (tpR LibInt.intR M') (X LibInt.intR M') 3) M') (qp (tpR LibInt.intR M') (pw (tpR LibInt.intR M') (X LibInt.intR M') 3) M'))
        ((tpR LibInt.intR M').mul (qp (tpR LibInt.intR M') (pw (tpR LibInt.intR M') (X LibInt.intR M') 9) M') (qp (tpR LibInt.intR M') (pw (tpR LibInt.intR M') (X LibInt.intR M') 9) M')))) d
    = coeff LibInt.intR M' (zs (tpR LibInt.intR M') (fun s => zs (tpR LibInt.intR M') (fun w => L27 (tpR LibInt.intR M') (X LibInt.intR M') s w) (2 * (M' + 1))) (M' + 1)) d :=
  congrArg (fun A => coeff LibInt.intR M' A d) (eta27_int M' hM)

end LibEta27Int

#print axioms LibEta27Int.int_no2
#print axioms LibEta27Int.eta27_int
#print axioms LibEta27Int.eta27_coeff
