/-
  lang/ValP — T49/T54 (step 4): **p-adic valuation bookkeeping in ℤ/(M + 1)**, M + 1 = p·k, P = p·1, red : ℤ/(M+1) → 𝔽_p:
    val_one      red x = 0 and x ∉ P²·(ℤ/(M+1)) ⇒ x = P·u with red u ≠ 0          (valuation exactly one)
    val_mul      x = P^a u, y = P^b v, red u, red v ≠ 0 ⇒ x y = P^(a+b) w, red w ≠ 0    (valuations add)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.RedKer
import lang.PowerSum
import lang.HasseCM
import lib.RingTac

namespace ValP

open ZMod YMChain FiniteRecChain Frobenius

variable (J M k : Nat) (hk : M + 1 = (J + 1 + 1) * k)

/-- **valuation exactly one**. -/
theorem val_one (x : Zp M) (h0 : RedP2.red J M x = (ring (J + 1)).zero)
    (h2 : ∀ s, x ≠ (ring M).mul (pw (ring M) (nsm (ring M) (J + 1 + 1) (ring M).one) 2) s) :
    ∃ u, x = (ring M).mul (nsm (ring M) (J + 1 + 1) (ring M).one) u ∧ RedP2.red J M u ≠ (ring (J + 1)).zero := by
  obtain ⟨u, hu⟩ := RedP2.red_ker J M x h0
  refine ⟨u, hu, fun hu0 => ?_⟩
  obtain ⟨s, hs⟩ := RedP2.red_ker J M u hu0
  apply h2 s
  rw [hu, hs]
  show _ = (ring M).mul ((ring M).mul ((ring M).mul (ring M).one (nsm (ring M) (J + 1 + 1) (ring M).one)) (nsm (ring M) (J + 1 + 1) (ring M).one)) s
  lib_ring

include hk in
/-- **valuations add** (𝔽_p has no zero divisors). -/
theorem val_mul (hpr : ∀ d, FTAChain.Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (a b : Nat) (u v : Zp M)
    (hu : RedP2.red J M u ≠ (ring (J + 1)).zero) (hv : RedP2.red J M v ≠ (ring (J + 1)).zero) :
    (ring M).mul ((ring M).mul (pw (ring M) (nsm (ring M) (J + 1 + 1) (ring M).one) a) u)
        ((ring M).mul (pw (ring M) (nsm (ring M) (J + 1 + 1) (ring M).one) b) v) =
      (ring M).mul (pw (ring M) (nsm (ring M) (J + 1 + 1) (ring M).one) (a + b)) ((ring M).mul u v) ∧
    RedP2.red J M ((ring M).mul u v) ≠ (ring (J + 1)).zero := by
  refine ⟨?_, fun h => ?_⟩
  · rw [HasseCM.pw_add']; lib_ring
  · rw [RedP2.red_mul J M k hk] at h
    cases ZMod.nozd J hpr _ _ h with
    | inl e => exact hu e
    | inr e => exact hv e

end ValP

#print axioms ValP.val_one
#print axioms ValP.val_mul
