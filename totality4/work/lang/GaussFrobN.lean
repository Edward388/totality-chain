/-
  lang/GaussFrobN — T49, cycle 602: **the Frobenius of a Gauss sum for an arbitrary multiplicative character** (any order n):
  E a commutative ring of prime characteristic q, ψ : 𝔽_p → E multiplicative with ψ^q = ψ (e.g. values in μ_n ⊂ E, q ≡ 1 mod n),
  G_ψ = Σ_a ψ(a) ζ^a ∈ E[C_p]:
    G_ψ^q = ψ(q⁻¹) G_ψ          (Frobenius + reindex a ↦ q⁻¹a)
  The common first step of the cubic and quartic reciprocity proofs (CubicRecipSplit, QuartRecip; GaussFrob for the quadratic character), now for every n.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.GroupRingFrob

namespace GroupRingFrob

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius

variable {S : Type} (E : CRing S) (j : Nat)

def gauss (ψ : Zp (j + 1) → S) : V S (j + 1 + 1) := sumK (gring E (j + 1)) (fun a => mono E (j + 1) a (ψ a)) (L (j + 1))

theorem gauss_frob (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (k : Nat) (hq : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1)
    (hE : nsm E (k + 1 + 1) E.one = E.zero) (ψ : Zp (j + 1) → S)
    (hmul : ∀ a b, ψ ((ring (j + 1)).mul a b) = E.mul (ψ a) (ψ b)) (hfix : ∀ a, pw E (ψ a) (k + 1 + 1) = ψ a)
    (hQ : nsm (ring (j + 1)) (k + 1 + 1) (ring (j + 1)).one ≠ (ring (j + 1)).zero) :
    pw (gring E (j + 1)) (gauss E j ψ) (k + 1 + 1) =
      gmul E (j + 1) (mono E (j + 1) (ring (j + 1)).zero (ψ (pw (ring (j + 1)) (nsm (ring (j + 1)) (k + 1 + 1) (ring (j + 1)).one) j))) (gauss E j ψ) := by
  generalize hQd : nsm (ring (j + 1)) (k + 1 + 1) (ring (j + 1)).one = Q at hQ
  have hinv := inv_exists j hpr Q hQ
  generalize hQi : pw (ring (j + 1)) Q j = Qi at hinv
  -- LHS = Σ_a mono (Q a) (ψ a)
  have hL : pw (gring E (j + 1)) (gauss E j ψ) (k + 1 + 1) = sumK (gring E (j + 1)) (fun a => mono E (j + 1) ((ring (j + 1)).mul Q a) (ψ a)) (L (j + 1)) := by
    unfold gauss
    rw [frob_sum E (j + 1) k hq hE]
    apply sumK_ext; intro a
    rw [mono_pow, hfix, nsm_eq_mul, hQd]
  -- reindex a = Qi b
  have hc := CMInert.complete_allZ (j + 1) (gring E (j + 1))
  have hre := reindex (gring E (j + 1)) (L (j + 1)) hc (fun b => (ring (j + 1)).mul Qi b) (fun a => (ring (j + 1)).mul Q a)
    (fun b => by show (ring (j + 1)).mul Q ((ring (j + 1)).mul Qi b) = b
                 calc _ = (ring (j + 1)).mul ((ring (j + 1)).mul Qi Q) b := by lib_ring
                   _ = b := by rw [hinv]; lib_ring)
    (fun a => by show (ring (j + 1)).mul Qi ((ring (j + 1)).mul Q a) = a
                 calc _ = (ring (j + 1)).mul ((ring (j + 1)).mul Qi Q) a := by lib_ring
                   _ = a := by rw [hinv]; lib_ring)
    (fun a => mono E (j + 1) ((ring (j + 1)).mul Q a) (ψ a))
  rw [hL, ← hre]
  unfold gauss
  show _ = (gring E (j + 1)).mul (mono E (j + 1) (ring (j + 1)).zero (ψ Qi)) (sumK (gring E (j + 1)) (fun a => mono E (j + 1) a (ψ a)) (L (j + 1)))
  rw [mul_sumK]
  apply sumK_ext; intro b
  show _ = gmul E (j + 1) (mono E (j + 1) (ring (j + 1)).zero (ψ Qi)) (mono E (j + 1) b (ψ b))
  rw [mono_mul, ← hmul]
  have e1 : (ring (j + 1)).mul Q ((ring (j + 1)).mul Qi b) = (ring (j + 1)).add (ring (j + 1)).zero b := by
    calc _ = (ring (j + 1)).mul ((ring (j + 1)).mul Qi Q) b := by lib_ring
      _ = _ := by rw [hinv]; lib_ring
  rw [e1]

end GroupRingFrob

#print axioms GroupRingFrob.gauss_frob
