/-
  lib/CharPlanch.lean — T46 shared library (G866–G869): character normalization, swap trace, Plancherel, convolution of character expansions.

    chr_norm          if intertwiners are only scalars, d·Σ_g χ(g)χ(g⁻¹) = d·|G|
    swap_trace        Σ_{(a,b)} (ρ⊗ρ)(g)_{(b,a),(a,b)} = χ(g²)     (basis for the symmetric/alternating square characters (χ² ± χ(g²))/2)
    plancherel        Σ_g χ_rχ_s(g⁻¹) = |G|δ_rs, f = Σ a_r χ_r ⇒ Σ_g f(g) f̌(g) = |G| Σ_r a_r²   (f̌(g) = Σ a_s χ_s(g⁻¹))
    conv_lin_left     (Σ_r a_r f_r) * h = Σ_r a_r (f_r * h)
    conv_expand       if d_s·(χ_r * χ_s) = |G|δ_rs χ_s (for each r), then d_s·(f * χ_s) = |G| a_s χ_s
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CharConv

namespace LibCharPlanch
open LibSum LibSemi LibGS LibLegSum LibSchur LibSchurTrace LibRepOps LibGroupConv LibCharConv

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) [DecidableEq G] (els : List G) {ι : Type}

include Gp in
omit [DecidableEq G] in
/-- (Form of the swap trace) Σ_{(a,b)} T(g)_{(b,a),(a,b)}. -/
theorem swap_trace (l : List ι) (ρ : G → ι → ι → R)
    (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm K l (ρ g) (ρ h) i j) (g : G) :
    sum K (fun p => tens K ρ ρ g (p.2, p.1) (p.1, p.2)) (pl l l) = chr K l (ρ (Gp.mul g g)) := by
  rw [sum_pl, sum_swap]
  exact sum_ext K _ _ (fun b => (hρ g g b b).symm) l

variable (hall : ∀ z, OneHotK K els z)

include hall in
/-- **Normalization of irreducible characters.** d·Σ_g χ(g)χ(g⁻¹) = d·|G|. -/
theorem chr_norm [DecidableEq ι] (l : List ι) (hl : ∀ a, a ∈ l → OneHotK K l a) (ρ : G → ι → ι → R)
    (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm K l (ρ g) (ρ h) i j)
    (h1 : ∀ a b, ρ Gp.one a b = indK K (decide (a = b)))
    (scal : ∀ T : ι → ι → R, (∀ h i m, mm K l (ρ h) T i m = mm K l T (ρ h) i m) →
      ∃ c : R, ∀ i m, T i m = K.mul c (indK K (decide (i = m)))) :
    K.mul (sum K (fun _ => K.one) l) (sum K (fun g => K.mul (chr K l (ρ g)) (chr K l (ρ (Gp.inv g)))) els)
      = K.mul (sum K (fun _ => K.one) l) (sum K (fun _ => K.one) els) := by
  have e1 : ∀ g, K.mul (chr K l (ρ g)) (chr K l (ρ (Gp.inv g)))
      = sum K (fun i => sum K (fun k => K.mul (ρ g i i) (ρ (Gp.inv g) k k)) l) l :=
    fun g => sum_mul_sum K _ _ l l
  rw [sum_ext K _ _ e1 els, sum_swap, mul_sum, ← sum_const_mul K (sum K (fun _ => K.one) els) l]
  refine sum_ext_mem K _ _ l (fun i hi => ?_)
  rw [sum_swap, mul_sum]
  have ek : ∀ k, k ∈ l → K.mul (sum K (fun _ => K.one) l) (sum K (fun g => K.mul (ρ g i i) (ρ (Gp.inv g) k k)) els)
      = K.mul (indK K (decide (k = i))) (K.mul (sum K (fun _ => K.one) els) (indK K (decide (i = k)))) := by
    intro k hk
    rw [LibSchurTrace.schur_same K Gp els hall l hl ρ hρ h1 scal i i k k (hl i hi) (hl k hk), indK_symm K k i,
      ← K.mul_assoc, K.mul_comm (sum K (fun _ => K.one) els) (indK K (decide (i = k))), K.mul_assoc,
      K.mul_comm (sum K (fun _ => K.one) els) (indK K (decide (i = k)))]
  rw [sum_ext_mem K _ _ l ek, pickK K l i (hl i hi) (fun k => K.mul (sum K (fun _ => K.one) els) (indK K (decide (i = k))))]
  rw [decide_eq_true (rfl : i = i)]
  exact (K.mul_comm _ _).trans (K.one_mul _) |>.trans rfl

section Expand
variable {J : Type} [DecidableEq J] (lr : List J) (χ : J → G → R)

omit [DecidableEq G] [DecidableEq J] in
/-- Convolution is linear in the left argument. -/
theorem conv_lin_left (a : J → R) (h : G → R) (x : G) :
    conv K Gp els (fun g => sum K (fun r => K.mul (a r) (χ r g)) lr) h x
      = sum K (fun r => K.mul (a r) (conv K Gp els (χ r) h x)) lr := by
  unfold conv
  have e : ∀ y, K.mul (sum K (fun r => K.mul (a r) (χ r y)) lr) (h (Gp.mul (Gp.inv y) x))
      = sum K (fun r => K.mul (a r) (K.mul (χ r y) (h (Gp.mul (Gp.inv y) x)))) lr := by
    intro y
    rw [sum_mul]
    exact sum_ext K _ _ (fun r => K.mul_assoc _ _ _) lr
  rw [sum_ext K _ _ e els, sum_swap]
  exact sum_ext K _ _ (fun r => (mul_sum K (a r) _ els).symm) lr

include Gp in
omit [DecidableEq G] in
/-- **Convolution of character expansions.** -/
theorem conv_expand (a : J → R) (s : J) (hs : OneHotK K lr s) (ds : R)
    (cc : ∀ r x, K.mul ds (conv K Gp els (χ r) (χ s) x)
      = K.mul (indK K (decide (r = s))) (K.mul (sum K (fun _ => K.one) els) (χ s x))) (x : G) :
    K.mul ds (conv K Gp els (fun g => sum K (fun r => K.mul (a r) (χ r g)) lr) (χ s) x)
      = K.mul (sum K (fun _ => K.one) els) (K.mul (a s) (χ s x)) := by
  rw [conv_lin_left, mul_sum]
  have e : ∀ r, K.mul ds (K.mul (a r) (conv K Gp els (χ r) (χ s) x))
      = K.mul (indK K (decide (r = s))) (K.mul (sum K (fun _ => K.one) els) (K.mul (a r) (χ s x))) := by
    intro r
    rw [← K.mul_assoc, K.mul_comm ds, K.mul_assoc, cc, ← K.mul_assoc, K.mul_comm (a r), K.mul_assoc,
      ← K.mul_assoc (a r), K.mul_comm (a r), K.mul_assoc]
  rw [sum_ext K _ _ e lr]
  exact pickK K lr s hs (fun r => K.mul (sum K (fun _ => K.one) els) (K.mul (a r) (χ s x)))

include Gp in
omit [DecidableEq G] in
/-- **Plancherel.** -/
theorem plancherel (hlr : ∀ s, s ∈ lr → OneHotK K lr s)
    (orth : ∀ r s, sum K (fun g => K.mul (χ r g) (χ s (Gp.inv g))) els
      = K.mul (sum K (fun _ => K.one) els) (indK K (decide (r = s)))) (a : J → R) :
    sum K (fun g => K.mul (sum K (fun r => K.mul (a r) (χ r g)) lr) (sum K (fun s => K.mul (a s) (χ s (Gp.inv g))) lr)) els
      = K.mul (sum K (fun _ => K.one) els) (sum K (fun s => K.mul (a s) (a s)) lr) := by
  have e : ∀ g, K.mul (sum K (fun r => K.mul (a r) (χ r g)) lr) (sum K (fun s => K.mul (a s) (χ s (Gp.inv g))) lr)
      = sum K (fun s => K.mul (a s) (K.mul (sum K (fun r => K.mul (a r) (χ r g)) lr) (χ s (Gp.inv g)))) lr := by
    intro g
    rw [mul_sum]
    exact sum_ext K _ _ (fun s => by rw [← K.mul_assoc, K.mul_comm _ (a s), K.mul_assoc]) lr
  rw [sum_ext K _ _ e els, sum_swap, mul_sum]
  refine sum_ext_mem K _ _ lr (fun s hs => ?_)
  rw [← mul_sum, coeff_extract K Gp els lr χ orth a s (hlr s hs), ← K.mul_assoc, K.mul_comm (a s), K.mul_assoc]

end Expand

end LibCharPlanch

#print axioms LibCharPlanch.swap_trace
#print axioms LibCharPlanch.chr_norm
#print axioms LibCharPlanch.conv_lin_left
#print axioms LibCharPlanch.conv_expand
#print axioms LibCharPlanch.plancherel
