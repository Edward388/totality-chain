/-
  lib/SU2Satake.lean — T46 shared library, cycle 576 (G284, G285): inverse of Adams, x coefficient of the Satake local factor for general n.

  Any commutative ring:
    chi_s       χ_{n+2} = s_{n+2} + d χ_n        (inverse of SU2Adams.s_chi)
    satT a d n i = aⁱ d^{n−i}     (diagonal of upper triangular Symⁿ; degree n in the Satake parameters (a, d))
    sat_ps      Σ_{i≤n} aⁱ d^{n−i} = h_n(a, d)
    sat_x       x coefficient (TriCoeff.cf) of P_n(x) = Π_{i≤n}(1 − aⁱd^{n−i} x) = −χ_n(a + d, ad)
  (Symⁿ local factor for general n — in Satake form, without diagonalization or matrix definitions.)
  Lean 4 core only, no axioms.
-/
import lib.RSTrace

namespace LibSU2Satake
open DetChain LibRing LibPsum2 LibSU2Char LibTridiagConst LibTriCoeff

variable {R : Type} (K : CRing R)

/-- **χ_{n+2} = s_{n+2} + dχ_n.** -/
theorem chi_s (t d : R) (n : Nat) : chi K t d (n + 2) = K.add (s K t d (n + 2)) (K.mul d (chi K t d n)) := by
  rw [((LibSU2Adams.s_chi K t d n).1)]
  generalize chi K t d (n + 2) = a; generalize chi K t d n = b; lib_ring

def satT (a d : R) (n : Nat) : Nat → R := fun i => K.mul (pw K a i) (pw K d (n - i))

theorem satT_succ (a d : R) (n i : Nat) (h : i ≤ n) : satT K a d (n + 1) i = K.mul d (satT K a d n i) := by
  obtain ⟨c, rfl⟩ := LibNatSub.le_ex h
  show K.mul (pw K a i) (pw K d (i + c + 1 - i)) = K.mul d (K.mul (pw K a i) (pw K d (i + c - i)))
  rw [show i + c + 1 = i + (c + 1) by lib_nat, LibNatSub.add_sub_l, LibNatSub.add_sub_l]
  show K.mul (pw K a i) (K.mul (pw K d c) d) = _
  generalize pw K a i = p; generalize pw K d c = q; lib_ring

theorem ps_scale (a d : R) (n : Nat) : ∀ M, M ≤ n + 1 →
    LibNewtonTri.ps K (satT K a d (n + 1)) 1 M = K.mul d (LibNewtonTri.ps K (satT K a d n) 1 M)
  | 0, _ => by show K.zero = K.mul d K.zero; lib_ring
  | M + 1, h => by
    show K.add (LibNewtonTri.ps K (satT K a d (n + 1)) 1 M) (pw K (satT K a d (n + 1) M) 1)
      = K.mul d (K.add (LibNewtonTri.ps K (satT K a d n) 1 M) (pw K (satT K a d n M) 1))
    rw [ps_scale a d n M (Nat.le_of_succ_le h), satT_succ K a d n M (Nat.le_of_lt_succ h)]
    show K.add _ (K.mul K.one (K.mul d (satT K a d n M))) = K.mul d (K.add _ (K.mul K.one (satT K a d n M)))
    generalize LibNewtonTri.ps K (satT K a d n) 1 M = P; generalize satT K a d n M = q; lib_ring

/-- **Σ_{i≤n} aⁱd^{n−i} = h_n(a, d).** -/
theorem sat_ps (a d : R) : ∀ n, LibNewtonTri.ps K (satT K a d n) 1 (n + 1) = hS K a d n
  | 0 => by
    show K.add K.zero (K.mul K.one (K.mul K.one K.one)) = K.one; lib_ring
  | n + 1 => by
    show K.add (LibNewtonTri.ps K (satT K a d (n + 1)) 1 (n + 1)) (pw K (satT K a d (n + 1) (n + 1)) 1)
      = K.add (pw K a (n + 1)) (K.mul d (hS K a d n))
    rw [ps_scale K a d n (n + 1) (Nat.le_refl _), sat_ps a d n]
    show K.add _ (K.mul K.one (K.mul (pw K a (n + 1)) (pw K d (n + 1 - (n + 1))))) = _
    rw [Nat.sub_self]
    show K.add _ (K.mul K.one (K.mul (pw K a (n + 1)) K.one)) = _
    generalize pw K a (n + 1) = p; generalize hS K a d n = h; lib_ring

/-- **x coefficient of P_n(x) = Π(1 − aⁱd^{n−i}x) = −χ_n(a+d, ad).** -/
theorem sat_x (a d : R) (n : Nat) :
    cf K (satT K a d n) (n + 1) 1 = K.neg (chi K (K.add a d) (K.mul a d) n) := by
  rw [LibBaseChangeTri.cf_one, sat_ps, LibSU2Char2.chi_h]

end LibSU2Satake

#print axioms LibSU2Satake.chi_s
#print axioms LibSU2Satake.sat_ps
#print axioms LibSU2Satake.sat_x

#print axioms LibSU2Satake.satT_succ
#print axioms LibSU2Satake.ps_scale
