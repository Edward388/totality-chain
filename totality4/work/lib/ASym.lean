/-
  lib/ASym.lean — T46 shared library (G2506–G2507, for agent1 (Sym³ and Rankin–Selberg of the CM newforms)):
  powers of the Frobenius trace in terms of the symmetric power traces V_k (= trace of Sym^k):
    sym2, sym3, sym4    t² = V₂ + p,  t³ = V₃ + 2p V₁,  t⁴ = V₄ + 3p V₂ + 2p²
    aZ_sym2/3/4         the same for aZ(p), aZ(p²), … at every prime p ≠ d
    rs_coeff            Rankin–Selberg:  aZ(p^m)² = H (aZ p) p m 0 = Σ_{l ≤ m} p^l aZ(p^{2(m − l)})-type sum
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AHeckeRel

namespace LibASym
open LibInt LibASum LibARat LibARec LibAVPoly LibAEuler LibAHeckeRel LibSignTable

theorem sym2 (t p : Int) : t * t = V t p 2 + p := by
  show t * t = t * t - p * 1 + p; lib_int

theorem sym3 (t p : Int) : t * t * t = V t p 3 + 2 * p * V t p 1 := by
  show t * t * t = t * (t * t - p * 1) - p * t + 2 * p * t; lib_int

theorem sym4 (t p : Int) : t * t * t * t = V t p 4 + 3 * p * V t p 2 + 2 * p * p := by
  show t * t * t * t = t * (t * (t * t - p * 1) - p * t) - p * (t * t - p * 1) + 3 * p * (t * t - p * 1) + 2 * p * p
  lib_int

section
variable (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) (hE : EulerStmt k e)
  (p : Nat) (hq : LibPrimePow.Prime p) (hpd : p ≠ e + 1)

include h1d hn hE hq hpd in
theorem aZ_sym2 : aZ k e p * aZ k e p = aZ k e (pN p 2) + (p : Int) := by
  rw [aZ_pow_all k e h1d hn hE p hq hpd 2]; exact sym2 _ _

include h1d hn hE hq hpd in
theorem aZ_sym3 : aZ k e p * aZ k e p * aZ k e p = aZ k e (pN p 3) + 2 * (p : Int) * aZ k e p := by
  rw [aZ_pow_all k e h1d hn hE p hq hpd 3]; exact sym3 _ _

include h1d hn hE hq hpd in
theorem aZ_sym4 : aZ k e p * aZ k e p * aZ k e p * aZ k e p =
    aZ k e (pN p 4) + 3 * (p : Int) * aZ k e (pN p 2) + 2 * (p : Int) * (p : Int) := by
  rw [aZ_pow_all k e h1d hn hE p hq hpd 4, aZ_pow_all k e h1d hn hE p hq hpd 2]; exact sym4 _ _

include h1d hn hE hq hpd in
/-- **Rankin–Selberg local coefficients.** -/
theorem rs_coeff (m : Nat) : aZ k e (pN p m) * aZ k e (pN p m) = H (aZ k e p) (p : Int) m 0 := by
  have h := aZ_hecke k e h1d hn hE p hq hpd m 0
  rw [Nat.add_zero] at h; exact h
end

end LibASym

#print axioms LibASym.sym2
#print axioms LibASym.sym3
#print axioms LibASym.sym4
#print axioms LibASym.aZ_sym2
#print axioms LibASym.aZ_sym3
#print axioms LibASym.aZ_sym4
#print axioms LibASym.rs_coeff
