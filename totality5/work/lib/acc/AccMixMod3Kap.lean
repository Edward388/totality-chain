/-
  lib/acc/AccMixMod3Kap.lean — T46 shared library, P vs NP cell 5' (round 800). **Coefficients of a gate in the MOD_3
  part.** If Psi = D1^2 g lies in the kernel of 1 + T + T^2 (AccMixW3.K3), then every coefficient with Nof t = M + 2 is a
  value of Psi: kap g t = Psi (Off t2 t3 + 2 M) (kap_W3). Since Psi has period 3, the coefficient is a single function of
  a residue mod 3 (kap_W3_md). With AccMod3Cover.cover3 this assembles the equal-mod-3 case of the cluster pair
  property. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod3Cover
namespace LibAccMixMod3Kap
set_option autoImplicit false
open LibAccMixDiff (Dpow)
open LibAccMixPow (Dpow_add)
open LibAccMixWin (Nof)
open LibAccMixWindow (Off kap)
open LibAccMixW3 (K3 pow_shift per3)

/-- **A gate whose second difference is in the MOD_3 part: coefficient = a value of that difference.** -/
theorem kap_W3 (g : Nat → Bool) (h : K3 (Dpow 1 2 g)) (t0 t1 t2 t3 M : Nat) (hN : Nof t0 t1 t2 t3 = M + 2) :
    kap g t0 t1 t2 t3 = Dpow 1 2 g (Off t2 t3 + 2 * M) := by
  show Dpow 1 (Nof t0 t1 t2 t3) g (Off t2 t3) = _
  rw [hN, Dpow_add 1 g M 2 (Off t2 t3)]
  exact pow_shift (Dpow 1 2 g) h M (Off t2 t3)

theorem per3_mul (f : Nat → Bool) (h : K3 f) (v : Nat) : ∀ q, f (v + 3 * q) = f v
  | 0 => rfl
  | q + 1 => by
    have e : v + 3 * (q + 1) = v + 3 * q + 3 := by rw [Nat.mul_succ, ← Nat.add_assoc]
    rw [e, per3 f h]; exact per3_mul f h v q

/-- **Two sets whose values Off + 2M agree mod 3 have the same coefficient.** -/
theorem kap_W3_eq (g : Nat → Bool) (h : K3 (Dpow 1 2 g)) (t0 t1 t2 t3 M y0 y1 y2 y3 M' q : Nat)
    (hN : Nof t0 t1 t2 t3 = M + 2) (hN' : Nof y0 y1 y2 y3 = M' + 2)
    (hq : Off y2 y3 + 2 * M' = Off t2 t3 + 2 * M + 3 * q) : kap g y0 y1 y2 y3 = kap g t0 t1 t2 t3 := by
  rw [kap_W3 g h _ _ _ _ _ hN, kap_W3 g h _ _ _ _ _ hN', hq]
  exact per3_mul _ h _ q

end LibAccMixMod3Kap

#print axioms LibAccMixMod3Kap.kap_W3
#print axioms LibAccMixMod3Kap.per3_mul
#print axioms LibAccMixMod3Kap.kap_W3_eq
