/-
  lib/CharFusion.lean — T46 shared library (G901–G904): character expansion of pointwise products (coupling moves) and fusion coefficients.

  χ_r (r ∈ lr) characters, fusion χ_rχ_s = Σ_t N_rs^t χ_t (hypothesis hN).
    prod_expand     (Σ a_rχ_r)(Σ b_sχ_s) = Σ_t (Σ_rΣ_s a_r b_s N_rs^t) χ_t
    fusion_extract  under the orthogonality hypothesis Σ_g χ_r(g)χ_s(g)χ_t(g⁻¹) = |G|·N_rs^t
    NN, prod_nonneg nonnegativity (a predicate closed under 0, +, ×) on a, b, N passes to the product coefficients
    sq_expand, pow4_expand   f², f⁴ = (f²)² also have character expansions (weight-4 square of the 4D MK coupling move), preserving nonnegative coefficients
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RepAdams

namespace LibCharFusion
open LibSum LibSemi LibGS LibLegSum LibRepOps

variable {R : Type} (K : CSemi R) {G : Type} {J : Type} (lr : List J) (χ : J → G → R) (N : J → J → J → R)
  (hN : ∀ r s g, K.mul (χ r g) (χ s g) = sum K (fun t => K.mul (N r s t) (χ t g)) lr)

/-- Product coefficients. -/
def pc (a b : J → R) (t : J) : R := sum K (fun r => sum K (fun s => K.mul (K.mul (a r) (b s)) (N r s t)) lr) lr

/-- Character expansion. -/
def ex (a : J → R) (g : G) : R := sum K (fun r => K.mul (a r) (χ r g)) lr

include hN in
/-- **Character expansion of a pointwise product.** -/
theorem prod_expand (a b : J → R) (g : G) :
    K.mul (ex K lr χ a g) (ex K lr χ b g) = ex K lr χ (pc K lr N a b) g := by
  unfold ex pc
  rw [sum_mul_sum]
  have e : ∀ r s, K.mul (K.mul (a r) (χ r g)) (K.mul (b s) (χ s g))
      = sum K (fun t => K.mul (K.mul (K.mul (a r) (b s)) (N r s t)) (χ t g)) lr := by
    intro r s
    rw [mul4, hN, mul_sum]
    exact sum_ext K _ _ (fun t => (K.mul_assoc _ _ _).symm) lr
  rw [sum_ext K _ _ (fun r => sum_ext K _ _ (fun s => e r s) lr) lr]
  rw [sum_ext K _ _ (fun r => sum_swap K _ lr lr) lr, sum_swap]
  refine sum_ext K _ _ (fun t => ?_) lr
  rw [sum_mul]
  exact sum_ext K _ _ (fun r => (sum_mul K (χ t g) _ lr).symm) lr

include hN in
/-- **Extracting fusion coefficients.** -/
theorem fusion_extract (Gp : Grp G) (els : List G) [DecidableEq J]
    (orth : ∀ r s, sum K (fun g => K.mul (χ r g) (χ s (Gp.inv g))) els
      = K.mul (sum K (fun _ => K.one) els) (indK K (decide (r = s))))
    (r s t : J) (ht : OneHotK K lr t) :
    sum K (fun g => K.mul (K.mul (χ r g) (χ s g)) (χ t (Gp.inv g))) els = K.mul (sum K (fun _ => K.one) els) (N r s t) := by
  rw [sum_ext K _ _ (fun g => by rw [hN]) els]
  exact coeff_extract K Gp els lr χ orth (N r s) t ht

/-- Nonnegativity: a predicate closed under 0, +, ×. -/
structure NN (K : CSemi R) where
  P : R → Prop
  zero : P K.zero
  add : ∀ a b, P a → P b → P (K.add a b)
  mul : ∀ a b, P a → P b → P (K.mul a b)

theorem sum_nn (Q : NN K) {A : Type} (f : A → R) : ∀ l : List A, (∀ x, x ∈ l → Q.P (f x)) → Q.P (sum K f l)
  | [], _ => Q.zero
  | x :: l, h => Q.add _ _ (h x (List.Mem.head l)) (sum_nn Q f l (fun y hy => h y (List.Mem.tail x hy)))

/-- **Product coefficients are nonnegative.** -/
theorem prod_nonneg (Q : NN K) (a b : J → R) (ha : ∀ r, Q.P (a r)) (hb : ∀ r, Q.P (b r))
    (hNn : ∀ r s t, Q.P (N r s t)) (t : J) : Q.P (pc K lr N a b t) :=
  sum_nn K Q _ lr (fun r _ => sum_nn K Q _ lr (fun s _ => Q.mul _ _ (Q.mul _ _ (ha r) (hb s)) (hNn r s t)))

include hN in
/-- **Square.** f² = ex(pc a a). -/
theorem sq_expand (a : J → R) (g : G) : K.mul (ex K lr χ a g) (ex K lr χ a g) = ex K lr χ (pc K lr N a a) g :=
  prod_expand K lr χ N hN a a g

include hN in
/-- **Fourth power** (weight-4 square of the coupling move): (f²)² = ex(pc (pc a a) (pc a a)), preserving nonnegative coefficients. -/
theorem pow4_expand (a : J → R) (g : G) :
    K.mul (K.mul (ex K lr χ a g) (ex K lr χ a g)) (K.mul (ex K lr χ a g) (ex K lr χ a g))
      = ex K lr χ (pc K lr N (pc K lr N a a) (pc K lr N a a)) g := by
  rw [sq_expand K lr χ N hN a g]
  exact prod_expand K lr χ N hN _ _ g

theorem pow4_nonneg (Q : NN K) (a : J → R) (ha : ∀ r, Q.P (a r)) (hNn : ∀ r s t, Q.P (N r s t)) (t : J) :
    Q.P (pc K lr N (pc K lr N a a) (pc K lr N a a) t) :=
  have h2 : ∀ r, Q.P (pc K lr N a a r) := fun r => prod_nonneg K lr N Q a a ha ha hNn r
  prod_nonneg K lr N Q _ _ h2 h2 hNn t

end LibCharFusion

#print axioms LibCharFusion.prod_expand
#print axioms LibCharFusion.fusion_extract
#print axioms LibCharFusion.sum_nn
#print axioms LibCharFusion.prod_nonneg
#print axioms LibCharFusion.sq_expand
#print axioms LibCharFusion.pow4_expand
#print axioms LibCharFusion.pow4_nonneg
