/-
  lib/RepOps.lean — T46 shared library (G856–G859): class functions, duals and tensor products of finite-group representations, coefficients of character expansions.

    chr_class          χ(h g h⁻¹) = χ(g)                       (ρ(1) = I, multiplicativity)
    inv_mul_eq         (gh)⁻¹ = h⁻¹ g⁻¹
    dual_hom           ρ*(g) = ρ(g⁻¹)ᵀ is also multiplicative;  chr_dual: χ_{ρ*}(g) = χ(g⁻¹)
    pl, sum_pl         list of index pairs, Σ_{(a,b)} = Σ_a Σ_b
    tens_hom           (ρ⊗σ)(g)_{(a,b),(c,d)} = ρ(g)_ac σ(g)_bd is also multiplicative
    chr_tens           χ_{ρ⊗σ} = χ_ρ·χ_σ
    coeff_extract      Σ_g χ_r(g)χ_s(g⁻¹) = |G|δ_rs, f = Σ_r a_r χ_r ⇒ Σ_g f(g)χ_s(g⁻¹) = |G|·a_s
  any commutative semiring (multiplicativity is LibSchur.mm). Towards agent3's 2I character expansions (coefficients of the heat kernel and the action).

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SchurTrace

namespace LibRepOps
open LibSum LibSemi LibGS LibLegSum LibSchur LibSchurTrace

variable {R : Type} (K : CSemi R)

section Group
variable {G : Type} (Gp : Grp G)

theorem inv_mul_eq (g h : G) : Gp.inv (Gp.mul g h) = Gp.mul (Gp.inv h) (Gp.inv g) :=
  calc Gp.inv (Gp.mul g h)
      = Gp.mul (Gp.inv (Gp.mul g h)) (Gp.mul g (Gp.inv g)) := by rw [Gp.mul_inv, Gp.mul_one]
    _ = Gp.mul (Gp.mul (Gp.inv (Gp.mul g h)) g) (Gp.inv g) := (Gp.assoc _ _ _).symm
    _ = Gp.mul (Gp.inv h) (Gp.inv g) := by rw [inv_mul_rev Gp g h]

variable {ι : Type} [DecidableEq ι] (l : List ι) (hl : ∀ a, a ∈ l → OneHotK K l a)
  (ρ : G → ι → ι → R)
  (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm K l (ρ g) (ρ h) i j)
  (h1 : ∀ a b, ρ Gp.one a b = indK K (decide (a = b)))

include hl hρ h1 in
/-- **Characters are class functions.** χ(h g h⁻¹) = χ(g). -/
theorem chr_class (g h : G) : chr K l (ρ (Gp.mul (Gp.mul h g) (Gp.inv h))) = chr K l (ρ g) := by
  have e : ∀ a b, ρ (Gp.mul (Gp.mul h g) (Gp.inv h)) a b = mm K l (ρ h) (mm K l (ρ g) (ρ (Gp.inv h))) a b := by
    intro a b
    rw [hρ, ← mm_assoc]
    exact mm_congr K l _ _ _ _ (fun c d => hρ h g c d) (fun _ _ => rfl) a b
  rw [chr_congr K l _ _ e]
  exact chr_conj K Gp l hl ρ hρ h1 h (ρ g)

/-- Dual (contragredient transpose) representation. -/
def dual (g : G) (a b : ι) : R := ρ (Gp.inv g) b a

omit [DecidableEq ι] in
include hρ in
/-- **The dual representation is also multiplicative.** -/
theorem dual_hom (g h : G) (a b : ι) : dual Gp ρ (Gp.mul g h) a b = mm K l (dual Gp ρ g) (dual Gp ρ h) a b := by
  show ρ (Gp.inv (Gp.mul g h)) b a = sum K (fun k => K.mul (ρ (Gp.inv g) k a) (ρ (Gp.inv h) b k)) l
  rw [inv_mul_eq, hρ]
  exact sum_ext K _ _ (fun k => K.mul_comm _ _) l

omit [DecidableEq ι] in
theorem chr_dual (g : G) : chr K l (dual Gp ρ g) = chr K l (ρ (Gp.inv g)) := rfl

end Group

/-! ## Tensor products -/

section Tensor
variable {ι κ : Type}

def pl : List ι → List κ → List (ι × κ)
  | [], _ => []
  | a :: la, lb => lb.map (fun b => (a, b)) ++ pl la lb

theorem sum_pl (f : ι × κ → R) (lb : List κ) : ∀ la : List ι,
    sum K f (pl la lb) = sum K (fun a => sum K (fun b => f (a, b)) lb) la
  | [] => rfl
  | a :: la => by
    show sum K f (lb.map (fun b => (a, b)) ++ pl la lb) = K.add (sum K (fun b => f (a, b)) lb) _
    rw [sum_append, sum_map, sum_pl f lb la]

theorem mul4 (a b c d : R) : K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := by
  rw [K.mul_assoc, ← K.mul_assoc b, K.mul_comm b c, K.mul_assoc c, ← K.mul_assoc]

def tens {G : Type} (ρ : G → ι → ι → R) (σ : G → κ → κ → R) (g : G) (p q : ι × κ) : R :=
  K.mul (ρ g p.1 q.1) (σ g p.2 q.2)

variable {G : Type} (Gp : Grp G) (la : List ι) (lb : List κ) (ρ : G → ι → ι → R) (σ : G → κ → κ → R)
  (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm K la (ρ g) (ρ h) i j)
  (hσ : ∀ g h i j, σ (Gp.mul g h) i j = mm K lb (σ g) (σ h) i j)

include hρ hσ in
/-- **The tensor product representation is also multiplicative.** -/
theorem tens_hom (g h : G) (p q : ι × κ) :
    tens K ρ σ (Gp.mul g h) p q = mm K (pl la lb) (tens K ρ σ g) (tens K ρ σ h) p q := by
  show K.mul (ρ (Gp.mul g h) p.1 q.1) (σ (Gp.mul g h) p.2 q.2) = sum K _ (pl la lb)
  rw [hρ, hσ, sum_pl]
  show K.mul (sum K _ la) (sum K _ lb) = _
  rw [sum_mul_sum]
  exact sum_ext K _ _ (fun e => sum_ext K _ _ (fun f => mul4 K _ _ _ _) lb) la

/-- **Character of a tensor product.** χ_{ρ⊗σ} = χ_ρ χ_σ. -/
theorem chr_tens (g : G) : chr K (pl la lb) (tens K ρ σ g) = K.mul (chr K la (ρ g)) (chr K lb (σ g)) := by
  show sum K (fun p => K.mul (ρ g p.1 p.1) (σ g p.2 p.2)) (pl la lb) = _
  rw [sum_pl]
  exact (sum_mul_sum K (fun a => ρ g a a) (fun b => σ g b b) la lb).symm

end Tensor

/-! ## Coefficients of character expansions -/

section Extract
variable {G J : Type} [DecidableEq J] (Gp : Grp G) (els : List G) (lr : List J) (χ : J → G → R)
  (orth : ∀ r s, sum K (fun g => K.mul (χ r g) (χ s (Gp.inv g))) els
    = K.mul (sum K (fun _ => K.one) els) (indK K (decide (r = s))))

include orth in
/-- **Extracting coefficients.** f = Σ_r a_r χ_r ⇒ Σ_g f(g) χ_s(g⁻¹) = |G|·a_s. -/
theorem coeff_extract (a : J → R) (s : J) (hs : OneHotK K lr s) :
    sum K (fun g => K.mul (sum K (fun r => K.mul (a r) (χ r g)) lr) (χ s (Gp.inv g))) els
      = K.mul (sum K (fun _ => K.one) els) (a s) := by
  have e1 : ∀ g, K.mul (sum K (fun r => K.mul (a r) (χ r g)) lr) (χ s (Gp.inv g))
      = sum K (fun r => K.mul (a r) (K.mul (χ r g) (χ s (Gp.inv g)))) lr := by
    intro g
    rw [sum_mul]
    exact sum_ext K _ _ (fun r => K.mul_assoc _ _ _) lr
  rw [sum_ext K _ _ e1 els, sum_swap]
  have e2 : ∀ r, sum K (fun g => K.mul (a r) (K.mul (χ r g) (χ s (Gp.inv g)))) els
      = K.mul (indK K (decide (r = s))) (K.mul (sum K (fun _ => K.one) els) (a r)) := by
    intro r
    rw [← mul_sum, orth, K.mul_comm (a r), K.mul_assoc, K.mul_comm (indK K _), ← K.mul_assoc]
    rw [K.mul_comm _ (indK K _)]
  rw [sum_ext K _ _ e2 lr]
  exact pickK K lr s hs (fun r => K.mul (sum K (fun _ => K.one) els) (a r))

end Extract

end LibRepOps

#print axioms LibRepOps.inv_mul_eq
#print axioms LibRepOps.chr_class
#print axioms LibRepOps.dual_hom
#print axioms LibRepOps.chr_dual
#print axioms LibRepOps.sum_pl
#print axioms LibRepOps.tens_hom
#print axioms LibRepOps.chr_tens
#print axioms LibRepOps.coeff_extract

#print axioms LibRepOps.mul4
