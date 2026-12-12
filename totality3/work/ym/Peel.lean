/-
  ym/Peel — T45, cycle 70 (Lad3 step 11, any compact group): peeling one row of plaquettes.

    peel        It_R(h ↦ Π_k w(h_k X_k⁻¹) · tr ρ((h_0⋯h_{R−1}) Q)) = λ^R tr ρ((X_0⋯X_{R−1}) Q)
    peelZ       It_R(h ↦ Π_k w(h_k X_k⁻¹)) = z^R
    tr_conj     tr ρ(g W g⁻¹) = tr ρ(W)
  For an R × T rectangle, the bottom-row plaquettes are h_k X_k⁻¹ with X_k = v_k t_k v_{k+1}⁻¹ and the loop is
  (h_0⋯h_{R−1})·Q; after peeling, (X_0⋯X_{R−1})Q is a conjugate of the loop of the rectangle one row lower.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.StripAxial

namespace Peel

open YMChain LinkIntegral Strip2D Sandwich AxialAlg StripAxial

variable {R : Type} (K : DetChain.CRing R) {G : Type} (Gp : Grp G) {ι : Type} [DecidableEq ι]

theorem peel (μ : (G → R) → R) (hμ : Lin K μ) (hr : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul g x)) = μ f)
    (ρ : G → ι → ι → R) (idx : List ι)
    (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (hone : ∀ i j, ρ Gp.one i j = delta K i j)
    (w : G → R) (lam : R)
    (hschur : ∀ i k, μ (fun g => K.mul (w g) (ρ g i k)) = K.mul lam (delta K i k))
    (hsel1 : ∀ (i : ι) (x : ι → R), sumK K (fun k => K.mul (delta K i k) (x k)) idx = x i)
    (Xs : List G) (Q : G) :
    It μ Xs.length (fun h => K.mul (wprod K w (zipMul Gp h (Xs.map Gp.inv))) (sumK K (fun i => ρ (Gp.mul (gprod Gp h) Q) i i) idx))
      = K.mul (pwR K lam Xs.length) (sumK K (fun i => ρ (Gp.mul (gprod Gp Xs) Q) i i) idx) := by
  have hsub : ∀ F : List G → R, It μ Xs.length F = It μ Xs.length (fun c => F (zipMul Gp c Xs)) :=
    fun F => (It_rinv K Gp μ hμ hr Xs F).symm
  rw [hsub]
  rw [It_ext_len K μ hμ _ _ (fun c => sumK K (fun i => sumK K (fun j =>
      K.mul (K.mul (wprod K w c) (msand K ρ idx c (Xs.map ρ) i j)) (ρ Q j i)) idx) idx) (fun c hc => by
      rw [zip_cancel Gp c Xs hc, mul_sumK]
      refine sumK_ext K _ _ (fun i => ?_) idx
      rw [hom, mul_sumK]
      refine sumK_ext K _ _ (fun j => ?_) idx
      rw [rho_interleave K Gp ρ idx hom hone c Xs hc i j, K.mul_assoc])]
  have step : ∀ i, It μ Xs.length (fun c => sumK K (fun j =>
      K.mul (K.mul (wprod K w c) (msand K ρ idx c (Xs.map ρ) i j)) (ρ Q j i)) idx)
      = sumK K (fun j => K.mul (ρ Q j i) (K.mul (pwR K lam Xs.length) (mlist K idx (Xs.map ρ) i j))) idx := by
    intro i
    rw [It_sum K μ hμ _ _ idx]
    refine sumK_ext K _ _ (fun j => ?_) idx
    rw [It_ext K μ hμ _ _ (fun c => K.mul (ρ Q j i) (K.mul (wprod K w c) (msand K ρ idx c (Xs.map ρ) i j)))
      (fun c => K.mul_comm _ _), It_smul K μ hμ]
    have sw := sandwich K μ hμ ρ idx w lam hschur hsel1 (Xs.map ρ) i j
    rw [len_map_g] at sw
    rw [sw]
  rw [It_sum K μ hμ _ _ idx, sumK_ext K _ _ step, mul_sumK]
  refine sumK_ext K _ _ (fun i => ?_) idx
  rw [hom, mul_sumK]
  refine sumK_ext K _ _ (fun j => ?_) idx
  rw [rho_gprod K Gp ρ idx hom hone Xs i j, K.mul_comm (ρ Q j i), K.mul_assoc]

theorem peelZ (μ : (G → R) → R) (hμ : Lin K μ) (hr : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul g x)) = μ f)
    (w : G → R) (z : R) (hz : μ w = z) (Xs : List G) :
    It μ Xs.length (fun h => wprod K w (zipMul Gp h (Xs.map Gp.inv))) = pwR K z Xs.length := by
  rw [(It_rinv K Gp μ hμ hr Xs _).symm, It_ext_len K μ hμ _ _ (wprod K w) (fun c hc => by rw [zip_cancel Gp c Xs hc])]
  generalize Xs.length = A
  induction A with
  | zero => rfl
  | succ A ih =>
    show μ (fun g => It μ A (fun c => K.mul (w g) (wprod K w c))) = K.mul (pwR K z A) z
    rw [hμ.ext _ (fun g => K.mul (w g) (It μ A (wprod K w))) (fun g => It_smul K μ hμ A (w g) _), ih]
    rw [hμ.ext _ (fun g => K.mul (pwR K z A) (w g)) (fun g => K.mul_comm _ _), hμ.smul, hz]

/-- **Trace is conjugation invariant.** -/
theorem tr_conj (ρ : G → ι → ι → R) (idx : List ι)
    (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (hone : ∀ i j, ρ Gp.one i j = delta K i j)
    (hsel1 : ∀ (i : ι) (x : ι → R), sumK K (fun k => K.mul (delta K i k) (x k)) idx = x i) (g W : G) :
    sumK K (fun i => ρ (Gp.mul (Gp.mul g W) (Gp.inv g)) i i) idx = sumK K (fun i => ρ W i i) idx := by
  calc sumK K (fun i => ρ (Gp.mul (Gp.mul g W) (Gp.inv g)) i i) idx
      = sumK K (fun i => sumK K (fun k => K.mul (ρ (Gp.mul g W) i k) (ρ (Gp.inv g) k i)) idx) idx :=
        sumK_ext K _ _ (fun i => hom _ _ i i) idx
    _ = sumK K (fun k => sumK K (fun i => K.mul (ρ (Gp.mul g W) i k) (ρ (Gp.inv g) k i)) idx) idx :=
        sumK_swap K (fun i k => K.mul (ρ (Gp.mul g W) i k) (ρ (Gp.inv g) k i)) idx idx
    _ = sumK K (fun k => ρ (Gp.mul (Gp.inv g) (Gp.mul g W)) k k) idx :=
        sumK_ext K _ _ (fun k => by rw [hom]; exact sumK_ext K _ _ (fun i => K.mul_comm _ _) idx) idx
    _ = sumK K (fun i => ρ W i i) idx :=
        sumK_ext K _ _ (fun k => by rw [← Gp.assoc, Gp.inv_mul, Gp.one_mul]) idx

end Peel

#print axioms Peel.peel
#print axioms Peel.peelZ
#print axioms Peel.tr_conj
