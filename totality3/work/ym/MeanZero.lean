/-
  ym/MeanZero — T45, cycle 44 (Lad2, any finite gauge group): the single-cover rule.

    setG c l g          the field c with link l set to g
    single_cover        f has mean zero along link l (Σ_g f(c[l := g]) = 0 for every c) and H does not depend on
                        link l  ⇒  Σ_c f(c) H(c) = 0
    mean_zero_transl    if, for each c, g ↦ f(c[l := g]) is φ ∘ σ_c for a bijection σ_c of G (a plaquette variable
                        U_p = a U_l b or a U_l⁻¹ b) and Σ_g φ(g) = 0, then f has mean zero along l
  In the plaquette expansion with w_p = c(1 + f_p), ∫ f_p = 0, and the Wilson loop χ(U_W) (∫χ = 0): a polymer A in
  which some link of A ∪ W is covered by only one factor has zero weight. So nonzero polymers cover every link twice.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Indep

namespace MeanZero

open YMChain LinkFactor FiniteRecChain Indep

variable {R : Type} (K : DetChain.CRing R) {G : Type}

def setG : List G → Nat → G → List G
  | [], _, _ => []
  | _ :: c, 0, g => g :: c
  | a :: c, l + 1, g => a :: setG c l g

theorem split_cfg (els : List G) (L : Nat) (Φ : List G → R) :
    sumK K Φ (cfgs els (L + 1)) = sumK K (fun g => sumK K (fun c => Φ (g :: c)) (cfgs els L)) els := by
  show sumK K Φ (joinL (els.map (fun g => (cfgs els L).map (List.cons g)))) = _
  rw [sumK_join, LinkFactor.sumK_map]
  exact sumK_ext K _ _ (fun g => LinkFactor.sumK_map K Φ _ _) els

/-- **Single-cover rule.** -/
theorem single_cover (els : List G) : ∀ (L l : Nat) (T : List Bool) (f H : List G → R),
    l < L → Seeds.nthB T l = false → depOn T H →
    (∀ c, sumK K (fun g => f (setG c l g)) els = K.zero) →
    sumK K (fun c => K.mul (f c) (H c)) (cfgs els L) = K.zero
  | 0, _, _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | L + 1, 0, T, f, H, _, hT, hH, hf => by
    rw [split_cfg]
    cases els with
    | nil => rfl
    | cons g0 rest =>
      have hHg : ∀ g c, H (g :: c) = H (g0 :: c) := fun g c => hH _ _ (fun l hl => by
        cases l with
        | zero => rw [hT] at hl; exact absurd hl Bool.noConfusion
        | succ l => rfl)
      rw [sumK_swap]
      refine (sumK_ext K _ _ (fun c => ?_) _).trans (MaskSum.sum_zero K _)
      rw [sumK_ext K _ _ (fun g => by rw [hHg g c]), ← sumK_mul]
      have := hf (g0 :: c)
      show K.mul (sumK K (fun g => f (g :: c)) (g0 :: rest)) _ = K.zero
      rw [show sumK K (fun g => f (g :: c)) (g0 :: rest) = sumK K (fun g => f (setG (g0 :: c) 0 g)) (g0 :: rest) from rfl,
        this, DetChain.zero_mul']
  | L + 1, l + 1, T, f, H, hl, hT, hH, hf => by
    rw [split_cfg]
    refine (sumK_ext K _ _ (fun g => ?_) _).trans (MaskSum.sum_zero K _)
    cases T with
    | nil =>
      exact single_cover els L l [] (fun c => f (g :: c)) (fun c => H (g :: c)) (Nat.lt_of_succ_lt_succ hl) rfl
        (fun c c' _ => hH _ _ (fun l' hl' => absurd hl' Bool.noConfusion))
        (fun c => hf (g :: c))
    | cons t T =>
      exact single_cover els L l T (fun c => f (g :: c)) (fun c => H (g :: c)) (Nat.lt_of_succ_lt_succ hl) hT
        (dep_tail t T H hH g) (fun c => hf (g :: c))

/-- **Mean zero along a link from translation invariance.** -/
theorem mean_zero_transl [DecidableEq G] (els : List G) (hc : Complete K els) (f : List G → R) (l : Nat) (φ : G → R)
    (hφ : sumK K φ els = K.zero)
    (σ τ : List G → G → G) (hστ : ∀ c x, τ c (σ c x) = x) (hτσ : ∀ c y, σ c (τ c y) = y)
    (hf : ∀ c g, f (setG c l g) = φ (σ c g)) (c : List G) :
    sumK K (fun g => f (setG c l g)) els = K.zero := by
  rw [sumK_ext K _ _ (fun g => hf c g), reindex K els hc (σ c) (τ c) (hστ c) (hτσ c) φ]
  exact hφ

end MeanZero

#print axioms MeanZero.split_cfg
#print axioms MeanZero.single_cover
#print axioms MeanZero.mean_zero_transl
