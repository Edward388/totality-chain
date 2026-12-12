/-
  ym/SU2Wilson2D — T45, S4: the exact 2D SU(2) Wilson loop, ⟨W⟩ = (c₁/(2c₀))^{Area}, in every volume.

  Take the plaquette weight to be a polynomial class function of y = tr U, w(U) = Σ_i p_i (tr U)^i (every truncation
  Σ_{m<N} t^m/m! y^m of e^{β tr U/2} is one). Its character coefficients (S2/S3) are
      c_n(p) = Σ_i p_i · P(i, 0, n)  = I(p · χ_n)                     (coeff_chi)
  For any normalised two-sided-invariant integral μ on the group whose values on polynomial class functions are the
  S1 integral I (the semicircle law of tr U — for SU(2) this is the Weyl integration formula), and the two-dimensional
  fundamental representation, Lad3.rect_char gives on every R × T rectangle of the 2D lattice, every r0 and boundary f:
      ∫ Π_p w(U_p) · tr(U_W) = 2 λ^{RT},   ∫ Π_p w(U_p) = c₀^{RT},   2λ = c₁
  i.e. ⟨W⟩ = ⟨tr U_W / 2⟩ = (c₁/(2c₀))^{RT} — the area law with string tension −log(c₁/(2c₀)), exactly, in every volume.
    ev_mulL        evaluation of products of class polynomials
    coeff_chi      I(p · χ_n) = Σ_i p_i P(i, 0, n)
    wilson_2d      the statement above

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.SU2CharExp
import ym.Lad3

namespace SU2Wilson2D

open YMChain LinkIntegral Strip2D Sites RectInt SU2Haar SU2Char

variable {R : Type} (K : DetChain.CRing R)

theorem ev_mulL (y : R) (q : List R) : ∀ p : List R, ev K (mulL K p q) y = K.mul (ev K p y) (ev K q y)
  | [] => by show K.zero = K.mul K.zero _; rw [K.mul_comm, DetChain.mul_zero]
  | a :: p => by
    show ev K (addL K (smulL K a q) (K.zero :: mulL K p q)) y = K.mul (K.add a (K.mul y (ev K p y))) (ev K q y)
    rw [ev_addL, ev_smulL]
    show K.add (K.mul a (ev K q y)) (K.add K.zero (K.mul y (ev K (mulL K p q) y))) = _
    rw [ev_mulL y q p]; lib_ring

/-- **Character coefficients of a polynomial class weight.** -/
theorem coeff_chi (p : List R) (n : Nat) : I K (mulL K p (chiC K n)) = dot K 0 p (fun i => cN K (P i 0 n)) := by
  rw [I_mul_dot]
  exact dot_ext K _ _ (fun i => walk_chi K 0 n i) 0 p

theorem ev_chi1 (y : R) : ev K (chiC K 1) y = y := by
  show K.add K.zero (K.mul y (K.add K.one (K.mul y K.zero))) = y
  rw [DetChain.mul_zero, DetChain.add_zero', K.zero_add, K.mul_comm, K.one_mul]

/-- **The exact 2D SU(2) Wilson loop.** -/
theorem wilson_2d {G : Type} (Gp : Grp G) {ι : Type} [DecidableEq ι] (Rr : Nat) (ρ : G → ι → ι → R) (idx : List ι)
    (μ : (G → R) → R) (hμ : Lin K μ) (hμ1 : μ (fun _ => K.one) = K.one)
    (hl : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul x g)) = μ f)
    (hr : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul g x)) = μ f)
    (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (hone : ∀ i j, ρ Gp.one i j = delta K i j)
    (hirr : ∀ M : ι → ι → R, (∀ h i j, sumK K (fun k => K.mul (ρ h i k) (M k j)) idx
      = sumK K (fun k => K.mul (M i k) (ρ h k j)) idx) → ∃ c, ∀ i j, M i j = K.mul c (delta K i j))
    (hsel1 : ∀ (i : ι) (x : ι → R), sumK K (fun k => K.mul (delta K i k) (x k)) idx = x i)
    (hdim : sumK K (fun _ => K.one) idx = K.add K.one K.one)
    (htrc : ∀ x y, sumK K (fun i => ρ (Gp.mul (Gp.mul x y) (Gp.inv x)) i i) idx = sumK K (fun i => ρ y i i) idx)
    (hcompat : ∀ q : List R, μ (fun g => ev K q (sumK K (fun i => ρ g i i) idx)) = I K q)
    (p : List R) :
    let w : G → R := fun g => ev K p (sumK K (fun i => ρ g i i) idx)
    ∃ lam, K.mul (K.add K.one K.one) lam = dot K 0 p (fun i => cN K (P i 0 1)) ∧
      ∀ (T r0 : Nat) (f : S → G),
        IntS μ (sitesR Rr r0 T) (fun f' => K.mul (plaqProd K Gp Rr w (Hf f') (Vf f') r0 T) (trW K Gp Rr ρ idx f' r0 T)) f
          = K.mul (K.add K.one K.one) (pwR K lam (Rr * T)) ∧
        IntS μ (sitesR Rr r0 T) (fun f' => plaqProd K Gp Rr w (Hf f') (Vf f') r0 T) f
          = pwR K (dot K 0 p (fun i => cN K (P i 0 0))) (Rr * T) := by
  intro w
  have hw : ∀ x y, w (Gp.mul (Gp.mul x y) (Gp.inv x)) = w y := fun x y => by
    show ev K p _ = ev K p _; rw [htrc]
  obtain ⟨lam, hlam, hrect⟩ := Lad3.rect_char K Gp Rr w ρ idx μ hμ hμ1 hl hr hom hone hw hirr hsel1
  have c1 : μ (fun g => K.mul (w g) (sumK K (fun i => ρ g i i) idx)) = dot K 0 p (fun i => cN K (P i 0 1)) := by
    rw [← coeff_chi, ← hcompat]
    exact Lin.ext hμ _ _ (fun g => by
      show K.mul (ev K p _) _ = ev K (mulL K p (chiC K 1)) _
      rw [ev_mulL, ev_chi1])
  have c0 : μ w = dot K 0 p (fun i => cN K (P i 0 0)) := by
    rw [hcompat p, I_dot]
  rw [hdim] at hlam
  refine ⟨lam, hlam.trans c1, fun T r0 f => ?_⟩
  have h := hrect T r0 f
  rw [hdim, c0] at h
  exact h

end SU2Wilson2D

#print axioms SU2Wilson2D.ev_mulL
#print axioms SU2Wilson2D.coeff_chi
#print axioms SU2Wilson2D.wilson_2d
