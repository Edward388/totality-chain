/-
  lib/ConvAnti.lean — T46 shared library (G2015, for agent1 T51 weight 2): the Cauchy product `conv` (the same
  recursion as agent1 lang/GLnLocal.conv) is the antidiagonal sum of c j·h k, so the LibAntiTri/AntiSym/AntiHalf
  tools apply to power-series coefficients.

    conv_anti     conv c h T = anti (fun j k => c j·h k) T
    conv_sq_even  [q^{2m}] (Σ c_n q^n)² = 2·Σ_{i<m} c_i c_{2m−i} + c_m²
    conv_sq_odd   [q^{2m+1}] (Σ c_n q^n)² = 2·Σ_{i<m+1} c_i c_{2m+1−i}
    conv_nn       c, h ≥ 0 ⇒ conv c h T ≥ 0
    conv_trunc    c j = 0 (j ≥ n), h k = 0 (k ≥ n) ⇒ (Σ_{j<n} c j)(Σ_{k<n} h k) = Σ_{T<2n} conv c h T
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AntiHalf

namespace LibConvAnti
open DetChain LibRing YMChain LibA0Telescope LibAntiTri LibAntiSym LibAntiHalf

variable {R : Type} (K : CRing R)

/-- Cauchy product (same recursion as GLnLocal.conv). -/
def conv : (Nat → R) → (Nat → R) → Nat → R
  | c, h, 0 => K.mul (c 0) (h 0)
  | c, h, k + 1 => K.add (K.mul (c 0) (h (k + 1))) (conv (fun i => c (i + 1)) h k)

theorem conv_anti : ∀ T (c h : Nat → R), conv K c h T = anti K (fun j k => K.mul (c j) (h k)) T
  | 0, _, _ => rfl
  | T + 1, c, h => by
    show K.add (K.mul (c 0) (h (T + 1))) (conv K (fun i => c (i + 1)) h T)
      = K.add (K.mul (c 0) (h (T + 1))) (anti K (fun j k => K.mul (c (j + 1)) (h k)) T)
    rw [conv_anti T (fun i => c (i + 1)) h]

theorem sym (c : Nat → R) (j k : Nat) : K.mul (c j) (c k) = K.mul (c k) (c j) := by
  generalize c j = a; generalize c k = b; lib_ring

/-- **Even coefficient of a square.** -/
theorem conv_sq_even (c : Nat → R) (m : Nat) :
    conv K c c (m + m) = K.add (K.add (ssum K (fun i => K.mul (c i) (c (m + m - i))) m)
      (ssum K (fun i => K.mul (c i) (c (m + m - i))) m)) (K.mul (c m) (c m)) := by
  rw [conv_anti K (m + m) c c]
  exact anti_even K m (fun j k => K.mul (c j) (c k)) (sym K c)

/-- **Odd coefficient of a square.** -/
theorem conv_sq_odd (c : Nat → R) (m : Nat) :
    conv K c c (m + m + 1) = K.add (ssum K (fun i => K.mul (c i) (c (m + m + 1 - i))) (m + 1))
      (ssum K (fun i => K.mul (c i) (c (m + m + 1 - i))) (m + 1)) := by
  rw [conv_anti K (m + m + 1) c c]
  exact anti_odd K m (fun j k => K.mul (c j) (c k)) (sym K c)

theorem conv_trunc (c h : Nat → R) (n : Nat) (hc : ∀ j, n ≤ j → c j = K.zero) (hh : ∀ k, n ≤ k → h k = K.zero) :
    K.mul (ssum K c n) (ssum K h n) = ssum K (conv K c h) (n + n) := by
  rw [cauchy_trunc K c h n hc hh]
  exact LibAntiSym.ssum_ext K _ _ (fun T => (conv_anti K T c h).symm) (n + n)

variable (O : ORing K)

theorem conv_nn (c h : Nat → R) (hc : ∀ j, O.le K.zero (c j)) (hh : ∀ k, O.le K.zero (h k)) (T : Nat) :
    O.le K.zero (conv K c h T) := by
  rw [conv_anti K T c h]
  exact anti_nn K O T _ (fun j k => O.mul_nonneg _ _ (hc j) (hh k))

end LibConvAnti

#print axioms LibConvAnti.conv_anti
#print axioms LibConvAnti.conv_sq_even
#print axioms LibConvAnti.conv_sq_odd
#print axioms LibConvAnti.conv_trunc
#print axioms LibConvAnti.conv_nn

#print axioms LibConvAnti.sym
