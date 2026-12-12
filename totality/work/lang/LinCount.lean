/-
  lang/LinCount — T51 / G4 (b1) at all n, tool for (sw1b (ii)) the Hensel lift count: over 𝔽_p (p = 2m + 3),
  **a linear equation a u + b v = c with a ≠ 0 has exactly p solutions (u, v)**:
    Σ_v Σ_u δ(a u + b v, c) = Σ_v Σ_u δ(u, a⁻¹(c − b v)) = Σ_v 1 = p.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Jacobsthal

namespace LinCount

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

theorem ones1 : ∀ k : Nat, sumK LibInt.intR (fun _ => (1 : Int)) (CMInert.allZ (2 * m + 1 + 1) k) = (k : Int)
  | 0 => rfl
  | k + 1 => by
    show sumK LibInt.intR (fun _ => (1 : Int)) (CMInert.allZ (2 * m + 1 + 1) k ++ [ZMod.mk (2 * m + 1 + 1) k]) = ((k + 1 : Nat) : Int)
    rw [CMInert.sumK_app', ones1 k]
    rfl

/-- For fixed v: Σ_u δ(a u + w, c) = 1 (a ≠ 0). -/
theorem inner (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a w c : Zp (2 * m + 1 + 1))
    (ha : a ≠ (𝔽).zero) :
    sumK LibInt.intR (fun u => delta LibInt.intR ((𝔽).add ((𝔽).mul a u) w) c) (L m) = 1 := by
  rw [Jacobsthal.reindex_mul m hpr a ha (fun z => delta LibInt.intR ((𝔽).add z w) c)]
  rw [shift_sum m (fun z => delta LibInt.intR z c) w]
  exact CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR c

/-- **#{(u, v) : a u + b v = c} = p for a ≠ 0.** -/
theorem count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b c : Zp (2 * m + 1 + 1))
    (ha : a ≠ (𝔽).zero) :
    sumK LibInt.intR (fun v => sumK LibInt.intR (fun u => delta LibInt.intR ((𝔽).add ((𝔽).mul a u) ((𝔽).mul b v)) c) (L m)) (L m)
      = ((2 * m + 1 + 1 + 1 : Nat) : Int) := by
  rw [sumK_ext LibInt.intR _ _ (fun v => inner m hpr a ((𝔽).mul b v) c ha)]
  exact ones1 m _

end LinCount

#print axioms LinCount.ones1
#print axioms LinCount.inner
#print axioms LinCount.count
