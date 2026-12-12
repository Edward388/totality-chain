/-
  lang/UStep — T49 (O3') (iii), assembly: **W = c·u + sN and W·W̄ ≡ c² (mod N) ⇒ u = c'N ± σ^k** (ℓ = p + 2 prime).
    uu_one     ⇒ u ū = δ₀ + t·N                     (ModSq.sq_form, ModDiv.mod_div, c ≠ 0)
    u_root     ⇒ the coefficients of u are a constant plus a signed unit vector (UnitCirc4.unit_circ)
  With W = A·σ_(−1)(B), c = p^(ℓ−2) (A Ā = B B̄ = p^(ℓ−2)) this is A = ±ζ^k·B up to the N-part.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.ModSq
import lang.ModDiv
import lang.UnitCirc4

namespace UStep

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing

theorem uu_one (m : Nat) (c s : Int) (hc : c ≠ 0) (W u : V Int (m + 1))
    (hW : ∀ b, gt LibInt.intR m W b = c * gt LibInt.intR m u b + s)
    (hX : ∃ s₂, ∀ b, gt LibInt.intR m (gmul LibInt.intR m W (StickBB.J m W)) b
      = c * c * delta LibInt.intR b (ring m).zero + s₂) :
    ∃ t, ∀ b, gt LibInt.intR m (gmul LibInt.intR m u (StickBB.J m u)) b
      = LibInt.intR.add (delta LibInt.intR b (ring m).zero) t := by
  obtain ⟨s₁, h1⟩ := ModSq.sq_form m c s W u hW
  obtain ⟨s₂, h2⟩ := hX
  have hcc : c * c ≠ 0 := fun h => by
    cases LibInt.int_noZD c c h with
    | inl h' => exact hc h'
    | inr h' => exact hc h'
  exact ⟨_, ModDiv.mod_div (fun b => gt LibInt.intR m (gmul LibInt.intR m W (StickBB.J m W)) b)
    (fun b => gt LibInt.intR m (gmul LibInt.intR m u (StickBB.J m u)) b)
    (fun b => delta LibInt.intR b (ring m).zero) (c * c) s₁ s₂ hcc h1 h2 (ring m).zero⟩

/-- **u = c'N ± σ^k**. -/
theorem u_root (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (c s : Int) (hc : c ≠ 0)
    (W u : V Int (p + 1 + 1))
    (hW : ∀ b, gt LibInt.intR (p + 1) W b = c * gt LibInt.intR (p + 1) u b + s)
    (hX : ∃ s₂, ∀ b, gt LibInt.intR (p + 1) (gmul LibInt.intR (p + 1) W (StickBB.J (p + 1) W)) b
      = c * c * delta LibInt.intR b (ring (p + 1)).zero + s₂) :
    ∃ c' ε, (ε = 1 ∨ ε = -1) ∧
      UnitCirc1.sm (((L (p + 1)).map (gt LibInt.intR (p + 1) u)).map (fun a => a - c')) = ε ∧
      UnitCirc2.OneHot (((L (p + 1)).map (gt LibInt.intR (p + 1) u)).map (fun a => a - c')) := by
  obtain ⟨t, ht⟩ := uu_one (p + 1) c s hc W u hW hX
  exact UnitCirc4.unit_circ p hp u t ht

end UStep

#print axioms UStep.uu_one
#print axioms UStep.u_root
