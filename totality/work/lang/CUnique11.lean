/-
  lang/CUnique11 — T51 / G4 (b2), (E1b uniform) step (U1′), the O/p count: **for β ∈ O/p with N β ≠ 0 and any α,
  exactly one c ∈ O/p = 𝔽_p² has c β = α**.  Multiplication by β is a bijection of 𝔽_p² with inverse
  y ↦ y β̄ (N β)⁻¹ (c β β̄ = c · N β), so Σ_c δ(c β, α) = Σ_c δ(c, α) = 1 (FiniteRecChain.reindex, Pairs.complete_prod).
  Hence a vector (α, β) of Λ/pΛ with N β ≢ 0 lies in exactly one ideal I_c = {α ≡ c β} (lang/Ideal11).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Pairs
import lib.RingTac

namespace CUnique11

open FTAChain ZMod YMChain FiniteRecChain
open LibRing (castZ)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- multiplication in O/p = 𝔽_p[θ], θ² = θ − 3. -/
def mO (x y : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1) :=
  ((𝔽).add ((𝔽).mul x.1 y.1) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul x.2 y.2))),
   (𝔽).add ((𝔽).add ((𝔽).mul x.1 y.2) ((𝔽).mul x.2 y.1)) ((𝔽).mul x.2 y.2))

/-- conjugation and norm in O/p. -/
def cO (x : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1) :=
  ((𝔽).add x.1 x.2, (𝔽).neg x.2)
def nO (x : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) :=
  (𝔽).add ((𝔽).add ((𝔽).mul x.1 x.1) ((𝔽).mul x.1 x.2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul x.2 x.2))

/-- scaling by u. -/
def sO (u : Zp (2 * m + 1 + 1)) (x : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1) :=
  ((𝔽).mul u x.1, (𝔽).mul u x.2)

/-- c β β̄ = (N β) c, componentwise. -/
theorem norm_back (c b : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) (u : Zp (2 * m + 1 + 1))
    (hu : (𝔽).mul u (nO m b) = (𝔽).one) : sO m u (mO m (mO m c b) (cO m b)) = c := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨b1, b2⟩ := b
  unfold sO mO cO
  have hu : (𝔽).mul u ((𝔽).add ((𝔽).add ((𝔽).mul b1 b1) ((𝔽).mul b1 b2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul b2 b2))) = (𝔽).one := hu
  refine Prod.ext ?_ ?_
  · show (𝔽).mul u ((𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).mul c1 b1) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul c2 b2)))) ((𝔽).add b1 b2))
        ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul ((𝔽).add ((𝔽).add ((𝔽).mul c1 b2) ((𝔽).mul c2 b1)) ((𝔽).mul c2 b2)) ((𝔽).neg b2))))) = c1
    calc _ = (𝔽).mul c1 ((𝔽).mul u ((𝔽).add ((𝔽).add ((𝔽).mul b1 b1) ((𝔽).mul b1 b2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul b2 b2)))) := by
          lib_ring
      _ = c1 := by rw [hu]; lib_ring
  · show (𝔽).mul u ((𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).mul c1 b1) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul c2 b2)))) ((𝔽).neg b2))
        ((𝔽).mul ((𝔽).add ((𝔽).add ((𝔽).mul c1 b2) ((𝔽).mul c2 b1)) ((𝔽).mul c2 b2)) ((𝔽).add b1 b2)))
        ((𝔽).mul ((𝔽).add ((𝔽).add ((𝔽).mul c1 b2) ((𝔽).mul c2 b1)) ((𝔽).mul c2 b2)) ((𝔽).neg b2))) = c2
    calc _ = (𝔽).mul c2 ((𝔽).mul u ((𝔽).add ((𝔽).add ((𝔽).mul b1 b1) ((𝔽).mul b1 b2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul b2 b2)))) := by
          lib_ring
      _ = c2 := by rw [hu]; lib_ring

/-- (y β̄ u) β = y. -/
theorem norm_fwd (y b : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) (u : Zp (2 * m + 1 + 1))
    (hu : (𝔽).mul u (nO m b) = (𝔽).one) : mO m (sO m u (mO m y (cO m b))) b = y := by
  obtain ⟨y1, y2⟩ := y
  obtain ⟨b1, b2⟩ := b
  unfold sO mO cO
  have hu : (𝔽).mul u ((𝔽).add ((𝔽).add ((𝔽).mul b1 b1) ((𝔽).mul b1 b2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul b2 b2))) = (𝔽).one := hu
  refine Prod.ext ?_ ?_
  · show (𝔽).add ((𝔽).mul ((𝔽).mul u ((𝔽).add ((𝔽).mul y1 ((𝔽).add b1 b2)) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul y2 ((𝔽).neg b2)))))) b1)
        ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul ((𝔽).mul u ((𝔽).add ((𝔽).add ((𝔽).mul y1 ((𝔽).neg b2)) ((𝔽).mul y2 ((𝔽).add b1 b2))) ((𝔽).mul y2 ((𝔽).neg b2)))) b2))) = y1
    calc _ = (𝔽).mul y1 ((𝔽).mul u ((𝔽).add ((𝔽).add ((𝔽).mul b1 b1) ((𝔽).mul b1 b2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul b2 b2)))) := by
          lib_ring
      _ = y1 := by rw [hu]; lib_ring
  · show (𝔽).add ((𝔽).add ((𝔽).mul ((𝔽).mul u ((𝔽).add ((𝔽).mul y1 ((𝔽).add b1 b2)) ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul y2 ((𝔽).neg b2)))))) b2)
        ((𝔽).mul ((𝔽).mul u ((𝔽).add ((𝔽).add ((𝔽).mul y1 ((𝔽).neg b2)) ((𝔽).mul y2 ((𝔽).add b1 b2))) ((𝔽).mul y2 ((𝔽).neg b2)))) b1))
        ((𝔽).mul ((𝔽).mul u ((𝔽).add ((𝔽).add ((𝔽).mul y1 ((𝔽).neg b2)) ((𝔽).mul y2 ((𝔽).add b1 b2))) ((𝔽).mul y2 ((𝔽).neg b2)))) b2) = y2
    calc _ = (𝔽).mul y2 ((𝔽).mul u ((𝔽).add ((𝔽).add ((𝔽).mul b1 b1) ((𝔽).mul b1 b2)) ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul b2 b2)))) := by
          lib_ring
      _ = y2 := by rw [hu]; lib_ring

/-- **exactly one c with c β = α** (N β ≠ 0). -/
theorem count_c (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (a b : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) (hb : nO m b ≠ (𝔽).zero) :
    sumK LibInt.intR (fun c => delta LibInt.intR (mO m c b) a) (Pairs.pL m) = 1 := by
  have hu : (𝔽).mul (Frobenius.pw (𝔽) (nO m b) (2 * m + 1)) (nO m b) = (𝔽).one :=
    inv_exists (2 * m + 1) hpr (nO m b) hb
  rw [reindex LibInt.intR (Pairs.pL m) (Pairs.complete_prod m) (fun c => mO m c b)
    (fun y => sO m (Frobenius.pw (𝔽) (nO m b) (2 * m + 1)) (mO m y (cO m b)))
    (fun c => norm_back m c b _ hu) (fun y => norm_fwd m y b _ hu) (fun z => delta LibInt.intR z a)]
  exact Pairs.complete_prod m a

end CUnique11

#print axioms CUnique11.mO
#print axioms CUnique11.cO
#print axioms CUnique11.nO
#print axioms CUnique11.sO
#print axioms CUnique11.norm_back
#print axioms CUnique11.norm_fwd
#print axioms CUnique11.count_c
