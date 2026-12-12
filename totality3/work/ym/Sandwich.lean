/-
  ym/Sandwich — T45, cycle 67 (Lad3 step 8, any compact group): Schur averages with fixed matrices in between.

  With the iterated integral It of Strip2D (one-link linear functional μ, Schur averages μ(w ρ_ik) = λ δ_ik):
    msand c Ms        (ρ(c_0) M_0 ρ(c_1) M_1 ⋯ ρ(c_{A−1}) M_{A−1})_{ij}
    mlist Ms          (M_0 M_1 ⋯ M_{A−1})_{ij}
    sandwich          It_A(Π w(c_k) · msand c Ms i j) = λ^A · mlist Ms i j
  In the axial gauge of a 2D lattice the Wilson loop, after the right-invariant substitution of the plaquette
  variables, has exactly this form with M_k built from the remaining links; their product is the identity
  (telescoping), so ⟨W⟩ = d (λ/z)^Area without assuming independent plaquettes (next cycles).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Degree

namespace Sandwich

open YMChain LinkIntegral Strip2D

variable {R : Type} (K : DetChain.CRing R) {G : Type} {ι : Type} [DecidableEq ι]

def mlist (idx : List ι) : List (ι → ι → R) → ι → ι → R
  | [], i, j => delta K i j
  | M :: Ms, i, j => sumK K (fun l => K.mul (M i l) (mlist idx Ms l j)) idx

def msand (ρ : G → ι → ι → R) (idx : List ι) : List G → List (ι → ι → R) → ι → ι → R
  | [], _, i, j => delta K i j
  | _ :: _, [], i, j => delta K i j
  | g :: c, M :: Ms, i, j =>
      sumK K (fun k => K.mul (ρ g i k) (sumK K (fun l => K.mul (M k l) (msand ρ idx c Ms l j)) idx)) idx

/-- **Schur sandwich.** -/
theorem sandwich (μ : (G → R) → R) (hμ : Lin K μ) (ρ : G → ι → ι → R) (idx : List ι) (w : G → R) (lam : R)
    (hschur : ∀ i k, μ (fun g => K.mul (w g) (ρ g i k)) = K.mul lam (delta K i k))
    (hsel1 : ∀ (i : ι) (x : ι → R), sumK K (fun k => K.mul (delta K i k) (x k)) idx = x i) :
    ∀ (Ms : List (ι → ι → R)) (i j : ι),
      It μ Ms.length (fun c => K.mul (wprod K w c) (msand K ρ idx c Ms i j)) = K.mul (pwR K lam Ms.length) (mlist K idx Ms i j)
  | [], i, j => by show K.mul K.one (delta K i j) = K.mul K.one (delta K i j); rfl
  | M :: Ms, i, j => by
    show μ (fun g => It μ Ms.length (fun c => K.mul (K.mul (w g) (wprod K w c))
      (sumK K (fun k => K.mul (ρ g i k) (sumK K (fun l => K.mul (M k l) (msand K ρ idx c Ms l j)) idx)) idx))) = _
    -- inner integral over the tail
    have e1 : ∀ g, It μ Ms.length (fun c => K.mul (K.mul (w g) (wprod K w c))
          (sumK K (fun k => K.mul (ρ g i k) (sumK K (fun l => K.mul (M k l) (msand K ρ idx c Ms l j)) idx)) idx))
        = sumK K (fun k => K.mul (K.mul (w g) (ρ g i k))
            (sumK K (fun l => K.mul (M k l) (K.mul (pwR K lam Ms.length) (mlist K idx Ms l j))) idx)) idx := by
      intro g
      rw [It_ext K μ hμ _ _ (fun c => sumK K (fun k => K.mul (K.mul (w g) (ρ g i k))
          (sumK K (fun l => K.mul (M k l) (K.mul (wprod K w c) (msand K ρ idx c Ms l j))) idx)) idx) (fun c => by
          rw [mul_sumK]
          refine sumK_ext K _ _ (fun k => ?_) idx
          rw [mul_sumK, mul_sumK, mul_sumK]
          refine sumK_ext K _ _ (fun l => ?_) idx
          -- (w·W)(ρ (M m)) = (w ρ)(M (W m))
          rw [K.mul_assoc (w g), ← K.mul_assoc (wprod K w c) (ρ g i k), K.mul_comm (wprod K w c) (ρ g i k),
            K.mul_assoc (ρ g i k), ← K.mul_assoc (wprod K w c) (M k l), K.mul_comm (wprod K w c) (M k l),
            K.mul_assoc (M k l), ← K.mul_assoc (w g) (ρ g i k)]),
        It_sum K μ hμ _ _ idx]
      refine sumK_ext K _ _ (fun k => ?_) idx
      rw [It_smul K μ hμ, It_sum K μ hμ _ _ idx]
      congr 1
      refine sumK_ext K _ _ (fun l => ?_) idx
      rw [It_smul K μ hμ, sandwich μ hμ ρ idx w lam hschur hsel1 Ms l j]
    rw [hμ.ext _ _ e1, mu_sum K μ hμ _ idx]
    rw [sumK_ext K _ _ (fun k => by
      rw [hμ.ext _ (fun g => K.mul (sumK K (fun l => K.mul (M k l) (K.mul (pwR K lam Ms.length) (mlist K idx Ms l j))) idx)
        (K.mul (w g) (ρ g i k))) (fun g => K.mul_comm _ _), hμ.smul, hschur])]
    -- Σ_k X_k (λ δ_ik) = λ X_i
    rw [sumK_ext K _ _ (fun k => by rw [K.mul_comm, K.mul_assoc])]
    rw [show (fun k => K.mul lam (K.mul (delta K i k) (sumK K (fun l => K.mul (M k l)
        (K.mul (pwR K lam Ms.length) (mlist K idx Ms l j))) idx)))
        = (fun k => K.mul lam (K.mul (delta K i k) (sumK K (fun l => K.mul (M k l)
        (K.mul (pwR K lam Ms.length) (mlist K idx Ms l j))) idx))) from rfl, ← mul_sumK, hsel1]
    -- λ · Σ_l M_il λ^A mlist = λ^{A+1} Σ_l M_il mlist
    show K.mul lam (sumK K _ idx) = K.mul (K.mul (pwR K lam Ms.length) lam) (sumK K (fun l => K.mul (M i l) (mlist K idx Ms l j)) idx)
    rw [mul_sumK, mul_sumK]
    refine sumK_ext K _ _ (fun l => ?_) idx
    rw [← K.mul_assoc lam, K.mul_comm lam (M i l), K.mul_assoc (M i l), ← K.mul_assoc lam, K.mul_comm lam (pwR K lam _),
      ← K.mul_assoc (K.mul (pwR K lam _) lam) (M i l), K.mul_comm (K.mul (pwR K lam _) lam) (M i l), K.mul_assoc (M i l)]

end Sandwich

#print axioms Sandwich.sandwich
