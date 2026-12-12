/-
  ym/HoggarFalse — T45, G44 (A): the "SU(2) Hoggar" form of (A) is false. For a class function with coefficients
  c_n = (n+1) a_n, log-concavity and monotonicity of a alone do NOT make the bond-moving product log-concave in a;
  the v-good hypothesis of LC0 / LCL* is essential.
    (i)  X = [1,2,3] (a = (1,1,1), log-concave, nonincreasing): c = X·X has 4 c₀ c₂ > 3 c₁² (1064 > 768),
         i.e. a₁² < a₀ a₂ at the first index (compare LC0.prod_lc0, which needs v-good).
    (ii) X = [5,8,9] (a = (5,4,3)), Y = [20,34] (a = (20,17)): c = X·Y has 9 c₁ c₃ > 8 c₂², i.e. a₂² < a₁ a₃.
  The natural-number values are checked by the kernel (decide); cgc_cast transfers them to any ring.
  Lean 4 core only, no axioms.
-/
import ym.CertSound

namespace HoggarFalse

open YMChain SU2Char MigdalCone

variable {R : Type} (K : DetChain.CRing R)

theorem dot_congr (f g : Nat → R) (h : ∀ j, f j = g j) : ∀ (m : Nat) (l : List R), dot K m l f = dot K m l g
  | _, [] => rfl
  | m, c :: l => by
    show K.add (K.mul c (f m)) (dot K (m + 1) l f) = K.add (K.mul c (g m)) (dot K (m + 1) l g)
    rw [h m, dot_congr f g h (m + 1) l]

theorem dot_cast (g : Nat → Nat) : ∀ (m : Nat) (l : List Nat),
    dot K m (l.map (cN K)) (fun j => cN K (g j)) = cN K (CertSound.dotN m l g)
  | _, [] => rfl
  | m, c :: l => by
    show K.add (K.mul (cN K c) (cN K (g m))) (dot K (m + 1) (l.map (cN K)) (fun j => cN K (g j)))
      = cN K (c * g m + CertSound.dotN (m + 1) l g)
    rw [dot_cast g (m + 1) l, cN_add, SU2CharExp.cN_mul]

/-- integer lists: the bond-moving product is the cast of the natural-number product -/
theorem cgc_cast (la lb : List Nat) (n : Nat) :
    cgc K (la.map (cN K)) (lb.map (cN K)) n = cN K (CertSound.cgcN la lb n) := by
  show dot K 0 (la.map (cN K)) (fun j => dot K 0 (lb.map (cN K)) (fun k => cN K (Fusion.cg j k n))) = _
  rw [dot_congr K _ (fun j => cN K (CertSound.dotN 0 lb (fun k => Fusion.cg j k n)))
    (fun j => dot_cast K (fun k => Fusion.cg j k n) 0 lb) 0]
  exact dot_cast K _ 0 la

/-- (i) values of X·X for X = [1,2,3] -/
theorem xx_vals : CertSound.cgcN [1, 2, 3] [1, 2, 3] 0 = 14 ∧ CertSound.cgcN [1, 2, 3] [1, 2, 3] 1 = 16 ∧
    CertSound.cgcN [1, 2, 3] [1, 2, 3] 2 = 19 := by decide

/-- (i) a = (1,1,1) is log-concave and nonincreasing, but the product fails log-concavity at n = 0 -/
theorem xx_fails : 3 * (CertSound.cgcN [1, 2, 3] [1, 2, 3] 1 * CertSound.cgcN [1, 2, 3] [1, 2, 3] 1)
    < 4 * (CertSound.cgcN [1, 2, 3] [1, 2, 3] 0 * CertSound.cgcN [1, 2, 3] [1, 2, 3] 2) := by decide

/-- (ii) a = (5,4,3), b = (20,17) (log-concave, nonincreasing): a(X·Y) fails log-concavity at index 2 -/
theorem xy_input : 4 * 4 ≥ 5 * 3 ∧ 5 ≥ 4 ∧ 4 ≥ 3 ∧ 20 ≥ 17 := by decide

theorem xy_fails : 8 * (CertSound.cgcN [5, 8, 9] [20, 34] 2 * CertSound.cgcN [5, 8, 9] [20, 34] 2)
    < 9 * (CertSound.cgcN [5, 8, 9] [20, 34] 1 * CertSound.cgcN [5, 8, 9] [20, 34] 3) := by decide

end HoggarFalse

#print axioms HoggarFalse.dot_congr
#print axioms HoggarFalse.dot_cast
#print axioms HoggarFalse.cgc_cast
#print axioms HoggarFalse.xx_vals
#print axioms HoggarFalse.xx_fails
#print axioms HoggarFalse.xy_input
#print axioms HoggarFalse.xy_fails
