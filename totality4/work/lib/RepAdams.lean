/-
  lib/RepAdams.lean — T46 shared library (G896–G899): Adams characters, ψ² = Sym² − Λ², Frobenius–Schur sum, Hom(ρ,ρ).

    gpw g k            gᵏ
    conj_pow           (hgh⁻¹)ᵏ = h gᵏ h⁻¹
    adams_class        χ((hgh⁻¹)ᵏ) = χ(gᵏ)                       (the Adams character ψᵏχ is a class function)
    psi2               tr Q(g) − tr Qm(g) = 2χ(g²)               (ψ² = Sym² − Λ², commutative ring)
    fs_sum             Σ_g tr Q − Σ_g tr Qm = 2 Σ_g χ(g²)        (Frobenius–Schur sum)
    hom_chr, hom_norm  χ_{ρ⊗ρ*}(g) = χ(g)χ(g⁻¹);  if irreducible, d·Σ_g χ_{ρ⊗ρ*} = d·|G|
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Sym3Frob

namespace LibRepAdams
open LibSum LibSemi LibGS LibLegSum LibSchur LibSchurTrace LibRepOps LibCharPlanch LibSymSqRep LibAltSqRep

section Pow
variable {G : Type} (Gp : Grp G)

def gpw (g : G) : Nat → G
  | 0 => Gp.one
  | k + 1 => Gp.mul (gpw g k) g

theorem conj_pow (h g : G) : ∀ k, gpw Gp (Gp.mul (Gp.mul h g) (Gp.inv h)) k = Gp.mul (Gp.mul h (gpw Gp g k)) (Gp.inv h)
  | 0 => by show Gp.one = Gp.mul (Gp.mul h Gp.one) (Gp.inv h); rw [Gp.mul_one, Gp.mul_inv]
  | k + 1 => by
    show Gp.mul (gpw Gp (Gp.mul (Gp.mul h g) (Gp.inv h)) k) (Gp.mul (Gp.mul h g) (Gp.inv h))
      = Gp.mul (Gp.mul h (Gp.mul (gpw Gp g k) g)) (Gp.inv h)
    rw [conj_pow h g k]
    -- (h x h⁻¹)(h g h⁻¹) = h (x g) h⁻¹
    rw [Gp.assoc (Gp.mul h (gpw Gp g k)) (Gp.inv h), ← Gp.assoc (Gp.inv h) (Gp.mul h g), ← Gp.assoc (Gp.inv h) h g,
      Gp.inv_mul, Gp.one_mul, ← Gp.assoc (Gp.mul h (gpw Gp g k)) g, Gp.assoc h (gpw Gp g k) g]

end Pow

section Class
variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) {ι : Type} [DecidableEq ι] (l : List ι)
  (hl : ∀ a, a ∈ l → OneHotK K l a) (ρ : G → ι → ι → R)
  (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm K l (ρ g) (ρ h) i j)
  (h1 : ∀ a b, ρ Gp.one a b = indK K (decide (a = b)))

include hl hρ h1 in
/-- **Adams characters are class functions.** -/
theorem adams_class (g h : G) (k : Nat) :
    chr K l (ρ (gpw Gp (Gp.mul (Gp.mul h g) (Gp.inv h)) k)) = chr K l (ρ (gpw Gp g k)) := by
  rw [conj_pow]
  exact chr_class K Gp l hl ρ hρ h1 (gpw Gp g k) h

end Class

section Psi
variable {R : Type} (K : DetChain.CRing R) {G : Type} (Gp : Grp G) {ι : Type} (l : List ι) (ρ : G → ι → ι → R)
  (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm (toSemi K) l (ρ g) (ρ h) i j)

include hρ in
/-- **ψ² = Sym² − Λ².** tr Q(g) − tr Qm(g) = 2χ(g²). -/
theorem psi2 (g : G) :
    K.add (chr (toSemi K) (pl l l) (Q (toSemi K) ρ g)) (K.neg (chr (toSemi K) (pl l l) (Qm K ρ g)))
      = K.add (chr (toSemi K) l (ρ (Gp.mul g g))) (chr (toSemi K) l (ρ (Gp.mul g g))) := by
  rw [symsq_trace (toSemi K) Gp l ρ hρ g, altsq_trace K Gp l ρ hρ g]
  show K.add (K.add (K.mul (chr (toSemi K) l (ρ g)) (chr (toSemi K) l (ρ g))) (chr (toSemi K) l (ρ (Gp.mul g g))))
    (K.neg (K.add (K.mul (chr (toSemi K) l (ρ g)) (chr (toSemi K) l (ρ g))) (K.neg (chr (toSemi K) l (ρ (Gp.mul g g)))))) = _
  lib_ring

include hρ in
/-- **Frobenius–Schur sum.** -/
theorem fs_sum (els : List G) :
    K.add (sum (toSemi K) (fun g => chr (toSemi K) (pl l l) (Q (toSemi K) ρ g)) els)
        (K.neg (sum (toSemi K) (fun g => chr (toSemi K) (pl l l) (Qm K ρ g)) els))
      = K.add (sum (toSemi K) (fun g => chr (toSemi K) l (ρ (Gp.mul g g))) els)
          (sum (toSemi K) (fun g => chr (toSemi K) l (ρ (Gp.mul g g))) els) := by
  rw [← sum_neg]
  show (toSemi K).add _ _ = (toSemi K).add _ _
  rw [← sum_add, ← sum_add]
  exact sum_ext (toSemi K) _ _ (fun g => psi2 K Gp l ρ hρ g) els

end Psi

section Hom
variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) [DecidableEq G] (els : List G) (hall : ∀ z, OneHotK K els z)
  {ι : Type} [DecidableEq ι] (l : List ι) (hl : ∀ a, a ∈ l → OneHotK K l a) (ρ : G → ι → ι → R)
  (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm K l (ρ g) (ρ h) i j)
  (h1 : ∀ a b, ρ Gp.one a b = indK K (decide (a = b)))

omit [DecidableEq G] [DecidableEq ι] in
/-- χ_{ρ⊗ρ*}(g) = χ(g)χ(g⁻¹). -/
theorem hom_chr (g : G) :
    chr K (pl l l) (tens K ρ (dual Gp ρ) g) = K.mul (chr K l (ρ g)) (chr K l (ρ (Gp.inv g))) :=
  chr_tens K l l ρ (dual Gp ρ) g

include hall hl hρ h1 in
/-- **Hom(ρ,ρ) has a one-dimensional space of invariant vectors.** d·Σ_g χ_{ρ⊗ρ*}(g) = d·|G|. -/
theorem hom_norm
    (scal : ∀ T : ι → ι → R, (∀ h i m, mm K l (ρ h) T i m = mm K l T (ρ h) i m) →
      ∃ c : R, ∀ i m, T i m = K.mul c (indK K (decide (i = m)))) :
    K.mul (sum K (fun _ => K.one) l) (sum K (fun g => chr K (pl l l) (tens K ρ (dual Gp ρ) g)) els)
      = K.mul (sum K (fun _ => K.one) l) (sum K (fun _ => K.one) els) := by
  rw [sum_ext K _ _ (fun g => hom_chr K Gp l ρ g) els]
  exact chr_norm K Gp els hall l hl ρ hρ h1 scal

end Hom

end LibRepAdams

#print axioms LibRepAdams.conj_pow
#print axioms LibRepAdams.adams_class
#print axioms LibRepAdams.psi2
#print axioms LibRepAdams.fs_sum
#print axioms LibRepAdams.hom_chr
#print axioms LibRepAdams.hom_norm
