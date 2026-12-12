/-
  ym/Lad3 — T45, cycle 76 (Lad3 closing statement): exact 2D gauge theory for any compact group.

  For a left- and right-invariant normalised linear one-link integral μ (Haar), a class-function plaquette weight w,
  and a representation ρ with scalar commutant (irreducible), on every R × T rectangle of the 2D lattice:
    rect_char     ∃ λ, d λ = μ(w χ_ρ) and
                  IntS(Π w(U_p) · tr ρ(W_{R×T})) = d λ^{RT},   IntS(Π w(U_p)) = μ(w)^{RT}
  i.e. ⟨W_{R×T}⟩ = d (λ/z)^{RT} with λ/z = μ(w χ_ρ)/(d μ(w)) — the character-expansion solution, area law with
  string tension −ln(λ/z). With the heat kernel (λ/z = e^{−C t}, Heat2D) the continuum limit is exact.
  For SU(2) the only inputs not in Lean are the Haar integral (H0) and the heat-kernel character coefficients.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.CharOrthH

namespace Lad3

open YMChain LinkIntegral Strip2D Sites RectInt SchurAvg

variable {R : Type} (K : DetChain.CRing R) {G : Type} (Gp : Grp G) {ι : Type} [DecidableEq ι]

theorem rect_char (Rr : Nat) (w : G → R) (ρ : G → ι → ι → R) (idx : List ι)
    (μ : (G → R) → R) (hμ : Lin K μ) (hμ1 : μ (fun _ => K.one) = K.one)
    (hl : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul x g)) = μ f)
    (hr : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul g x)) = μ f)
    (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (hone : ∀ i j, ρ Gp.one i j = delta K i j)
    (hw : ∀ x y, w (Gp.mul (Gp.mul x y) (Gp.inv x)) = w y)
    (hirr : ∀ M : ι → ι → R, (∀ h i j, sumK K (fun k => K.mul (ρ h i k) (M k j)) idx
      = sumK K (fun k => K.mul (M i k) (ρ h k j)) idx) → ∃ c, ∀ i j, M i j = K.mul c (delta K i j))
    (hsel1 : ∀ (i : ι) (x : ι → R), sumK K (fun k => K.mul (delta K i k) (x k)) idx = x i) :
    ∃ lam, K.mul (sumK K (fun _ => K.one) idx) lam = μ (fun g => K.mul (w g) (sumK K (fun i => ρ g i i) idx)) ∧
      ∀ (T r0 : Nat) (f : S → G),
        IntS μ (sitesR Rr r0 T) (fun f' => K.mul (plaqProd K Gp Rr w (Hf f') (Vf f') r0 T) (trW K Gp Rr ρ idx f' r0 T)) f
          = K.mul (sumK K (fun _ => K.one) idx) (pwR K lam (Rr * T)) ∧
        IntS μ (sitesR Rr r0 T) (fun f' => plaqProd K Gp Rr w (Hf f') (Vf f') r0 T) f = pwR K (μ w) (Rr * T) := by
  obtain ⟨lam, hs, htr⟩ := schur_avg K Gp μ hμ hl hr ρ idx hom w hw hirr hsel1
  exact ⟨lam, htr, fun T r0 f => ⟨rect_W K Gp Rr w ρ idx μ hμ hμ1 hr hom hone lam hs hsel1 T r0 f,
    rect_Z K Gp Rr w μ hμ hμ1 hr (μ w) rfl T r0 f⟩⟩

end Lad3

#print axioms Lad3.rect_char
