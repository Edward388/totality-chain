/-
  lib/CharConv.lean — T46 shared library (G863–G864): convolution of characters.

    conv_chr_expand   (χ_ρ * χ_σ)(x) = Σ_i Σ_k Σ_m (Σ_y ρ(y)_ii σ(y⁻¹)_km) σ(x)_mk
    conv_chr_zero     if the only intertwiner is 0 then χ_ρ * χ_σ = 0
    conv_chr_self     if the only intertwiners are scalars then d·(χ * χ) = |G|·χ
  (Gluing plaquettes in 2D gauge theory: characters are eigenfunctions of convolution — finite group version of agent3 ym/Block2D.)
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GroupConv

namespace LibCharConv
open LibSum LibSemi LibGS LibLegSum LibSchur LibSchurTrace LibRepOps LibGroupConv

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) [DecidableEq G] (els : List G) {ι : Type}

theorem indK_symm [DecidableEq ι] (a b : ι) : indK K (decide (a = b)) = indK K (decide (b = a)) := by
  rw [LibGS.decide_congr (p := a = b) (q := b = a) (fun e => e.symm) (fun e => e.symm)]

omit [DecidableEq G] in
theorem conv_chr_expand (la lb : List ι) (ρ σ : G → ι → ι → R)
    (hσ : ∀ g h i j, σ (Gp.mul g h) i j = mm K lb (σ g) (σ h) i j) (x : G) :
    conv K Gp els (fun g => chr K la (ρ g)) (fun g => chr K lb (σ g)) x
      = sum K (fun i => sum K (fun k => sum K (fun m =>
          K.mul (sum K (fun y => K.mul (ρ y i i) (σ (Gp.inv y) k m)) els) (σ x m k)) lb) lb) la := by
  unfold conv
  have e1 : ∀ y, K.mul (chr K la (ρ y)) (chr K lb (σ (Gp.mul (Gp.inv y) x)))
      = sum K (fun i => sum K (fun k => sum K (fun m => K.mul (ρ y i i) (K.mul (σ (Gp.inv y) k m) (σ x m k))) lb) lb) la := by
    intro y
    have : chr K lb (σ (Gp.mul (Gp.inv y) x)) = sum K (fun k => sum K (fun m => K.mul (σ (Gp.inv y) k m) (σ x m k)) lb) lb :=
      sum_ext K _ _ (fun k => hσ _ _ k k) lb
    show K.mul (sum K (fun i => ρ y i i) la) _ = _
    rw [this, sum_mul]
    refine sum_ext K _ _ (fun i => ?_) la
    rw [mul_sum]
    exact sum_ext K _ _ (fun k => mul_sum K _ _ lb) lb
  rw [sum_ext K _ _ e1 els, sum_swap]
  refine sum_ext K _ _ (fun i => ?_) la
  rw [sum_swap]
  refine sum_ext K _ _ (fun k => ?_) lb
  rw [sum_swap]
  refine sum_ext K _ _ (fun m => ?_) lb
  rw [sum_mul]
  exact sum_ext K _ _ (fun y => (K.mul_assoc _ _ _).symm) els

variable (hall : ∀ z, OneHotK K els z)

theorem sum_zero_of {A : Type} (f : A → R) (l : List A) (h : ∀ a, a ∈ l → f a = K.zero) : sum K f l = K.zero := by
  rw [sum_ext_mem K _ _ l h]; exact sum_zero K l

include hall in
/-- **Characters of distinct irreducible representations convolve to 0.** -/
theorem conv_chr_zero [DecidableEq ι] (la lb : List ι) (ρ σ : G → ι → ι → R)
    (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm K la (ρ g) (ρ h) i j)
    (hσ : ∀ g h i j, σ (Gp.mul g h) i j = mm K lb (σ g) (σ h) i j)
    (only0 : ∀ T : ι → ι → R, (∀ h i l, mm K la (ρ h) T i l = mm K lb T (σ h) i l) → ∀ i l, T i l = K.zero)
    (hla : ∀ j, j ∈ la → OneHotK K la j) (hlb : ∀ k, k ∈ lb → OneHotK K lb k) (x : G) :
    conv K Gp els (fun g => chr K la (ρ g)) (fun g => chr K lb (σ g)) x = K.zero := by
  rw [conv_chr_expand K Gp els la lb ρ σ hσ x]
  refine sum_zero_of K _ la (fun i hi => sum_zero_of K _ lb (fun k hk => sum_zero_of K _ lb (fun m _ => ?_)))
  rw [schur_entry K Gp els hall la lb ρ σ hρ hσ only0 i i k m (hla i hi) (hlb k hk), K.zero_mul]

theorem shuf (g a b r : R) : K.mul (K.mul g (K.mul a b)) r = K.mul b (K.mul a (K.mul g r)) :=
  calc K.mul (K.mul g (K.mul a b)) r = K.mul (K.mul a b) (K.mul g r) := by rw [K.mul_comm g, K.mul_assoc]
    _ = K.mul (K.mul b a) (K.mul g r) := by rw [K.mul_comm a b]
    _ = K.mul b (K.mul a (K.mul g r)) := by rw [K.mul_assoc]

include hall in
/-- **Self-convolution of an irreducible character.** d·(χ * χ) = |G|·χ  (d = |l|). -/
theorem conv_chr_self [DecidableEq ι] (l : List ι) (hl : ∀ a, a ∈ l → OneHotK K l a) (ρ : G → ι → ι → R)
    (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm K l (ρ g) (ρ h) i j)
    (h1 : ∀ a b, ρ Gp.one a b = indK K (decide (a = b)))
    (scal : ∀ T : ι → ι → R, (∀ h i m, mm K l (ρ h) T i m = mm K l T (ρ h) i m) →
      ∃ c : R, ∀ i m, T i m = K.mul c (indK K (decide (i = m))))
    (x : G) :
    K.mul (sum K (fun _ => K.one) l) (conv K Gp els (fun g => chr K l (ρ g)) (fun g => chr K l (ρ g)) x)
      = K.mul (sum K (fun _ => K.one) els) (chr K l (ρ x)) := by
  rw [conv_chr_expand K Gp els l l ρ ρ hρ x, mul_sum]
  show _ = K.mul _ (sum K (fun i => ρ x i i) l)
  rw [mul_sum]
  refine sum_ext_mem K _ _ l (fun i hi => ?_)
  rw [mul_sum]
  have ek : ∀ k, k ∈ l → K.mul (sum K (fun _ => K.one) l) (sum K (fun m =>
        K.mul (sum K (fun y => K.mul (ρ y i i) (ρ (Gp.inv y) k m)) els) (ρ x m k)) l)
      = K.mul (indK K (decide (k = i))) (K.mul (sum K (fun _ => K.one) els) (ρ x i k)) := by
    intro k hk
    rw [mul_sum]
    have em : ∀ m, K.mul (sum K (fun _ => K.one) l)
          (K.mul (sum K (fun y => K.mul (ρ y i i) (ρ (Gp.inv y) k m)) els) (ρ x m k))
        = K.mul (indK K (decide (m = i))) (K.mul (indK K (decide (k = i))) (K.mul (sum K (fun _ => K.one) els) (ρ x m k))) := by
      intro m
      rw [← K.mul_assoc, LibSchurTrace.schur_same K Gp els hall l hl ρ hρ h1 scal i i k m (hl i hi) (hl k hk),
        indK_symm K i k, indK_symm K i m]
      exact shuf K _ _ _ _
    rw [sum_ext K _ _ em l]
    exact pickK K l i (hl i hi) (fun m => K.mul (indK K (decide (k = i))) (K.mul (sum K (fun _ => K.one) els) (ρ x m k)))
  rw [sum_ext_mem K _ _ l ek]
  exact pickK K l i (hl i hi) (fun k => K.mul (sum K (fun _ => K.one) els) (ρ x i k))

end LibCharConv

#print axioms LibCharConv.conv_chr_expand
#print axioms LibCharConv.conv_chr_zero
#print axioms LibCharConv.conv_chr_self

#print axioms LibCharConv.indK_symm
#print axioms LibCharConv.sum_zero_of
#print axioms LibCharConv.shuf
