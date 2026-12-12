/-
  lib/TPowPi.lean — T46 shared library (G1684): powers of ζ modulo π² in ℤ[ζ_ℓ], π = 1 − ζ.

    t_eq          ζ = 1 − π
    tpow_pi       ζ^k = 1 − k·π + π²·W
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormOneMinus

namespace LibTPowPi
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed

variable (n : Nat)

theorem t_eq : tt LibInt.intR n = (phiR n).add (phiR n).one ((phiR n).neg (LibNormOneMinus.oneSubT n)) := by
  show _ = (phiR n).add (phiR n).one ((phiR n).neg ((phiR n).add (phiR n).one ((phiR n).neg (tt LibInt.intR n))))
  generalize tt LibInt.intR n = x; lib_ring

/-- **ζ^k = 1 − kπ + π²W.** -/
theorem tpow_pi : ∀ k, ∃ W : TP Int n, pw (phiR n) (tt LibInt.intR n) k
    = (phiR n).add ((phiR n).add (phiR n).one ((phiR n).neg ((phiR n).mul (castN (phiR n) k) (LibNormOneMinus.oneSubT n))))
        ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) W)
  | 0 => ⟨(phiR n).zero, by show (phiR n).one = _; show _ = (phiR n).add ((phiR n).add (phiR n).one ((phiR n).neg ((phiR n).mul (phiR n).zero _))) _; lib_ring⟩
  | k + 1 => by
    obtain ⟨W, hW⟩ := tpow_pi k
    refine ⟨(phiR n).add (castN (phiR n) k) ((phiR n).add W ((phiR n).neg ((phiR n).mul (LibNormOneMinus.oneSubT n) W))), ?_⟩
    show (phiR n).mul (pw (phiR n) (tt LibInt.intR n) k) (tt LibInt.intR n) = _
    rw [hW, t_eq n]
    show _ = (phiR n).add ((phiR n).add (phiR n).one ((phiR n).neg ((phiR n).mul ((phiR n).add (phiR n).one (castN (phiR n) k)) _))) _
    generalize castN (phiR n) k = c; generalize LibNormOneMinus.oneSubT n = p
    lib_ring

end LibTPowPi

#print axioms LibTPowPi.t_eq
#print axioms LibTPowPi.tpow_pi
