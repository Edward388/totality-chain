/-
  lib/OneMinusNorm.lean — T46 shared library (G1633): in ℤ[ζ_ℓ] (ℓ = n + 2, n ≥ 1), if a is invertible mod ℓ
  (a·b = 1 + q·ℓ) then N(1 − ζ^a) = ±ℓ, and 1 − ζ^a = (1 − ζ)·u with u a unit.

    one_sub_pow_assoc   1 − ζ^a and 1 − ζ differ by the unit 1 + ζ + … + ζ^(a−1)
    nP_one_sub_pow      N(1 − ζ^a) = ℓ ∨ N(1 − ζ^a) = −ℓ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CycUnit

namespace LibOneMinusNorm
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibNormPhi LibRootUnity LibNormOneMinus LibCycUnit

/-- **1 − ζ^a = (1 − ζ)·u, u a unit.** -/
theorem one_sub_pow_assoc (n : Nat) (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) :
    ∃ u v : TP Int n, (phiR n).mul u v = (phiR n).one ∧
      (phiR n).add (phiR n).one ((phiR n).neg (pw (phiR n) (tt LibInt.intR n) a)) = (phiR n).mul (oneSubT n) u :=
  ⟨geoS (phiR n) (tt LibInt.intR n) a, geoS (phiR n) (pw (phiR n) (tt LibInt.intR n) a) b, phi_geo_unit n hn a b q hab,
   one_sub_pow n a⟩

/-- **N(1 − ζ^a) = ±ℓ.** -/
theorem nP_one_sub_pow (n : Nat) (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) :
    nP n ((phiR n).add (phiR n).one ((phiR n).neg (pw (phiR n) (tt LibInt.intR n) a))) = Int.ofNat (n + 2) ∨
    nP n ((phiR n).add (phiR n).one ((phiR n).neg (pw (phiR n) (tt LibInt.intR n) a))) = -Int.ofNat (n + 2) := by
  obtain ⟨u, v, huv, he⟩ := one_sub_pow_assoc n hn a b q hab
  rw [he, nP_mul n hn, nP_one_sub_t n hn]
  cases nP_unit n hn u v huv with
  | inl e => left; rw [e]; show LibInt.intR.mul (Int.ofNat (n + 2)) LibInt.intR.one = _; generalize Int.ofNat (n + 2) = x; lib_ring
  | inr e => right; rw [e]; show LibInt.intR.mul (Int.ofNat (n + 2)) (LibInt.intR.neg LibInt.intR.one) = LibInt.intR.neg _
             generalize Int.ofNat (n + 2) = x; lib_ring

end LibOneMinusNorm

#print axioms LibOneMinusNorm.one_sub_pow_assoc
#print axioms LibOneMinusNorm.nP_one_sub_pow
