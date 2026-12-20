/-
  lang/PDTopCap — SC_MAP step S4d: the top cycle of (Δ, ∂Δ) is a cap product. The constant cochain 1 on one-letter
  words is a cocycle (one_coc: cob 1 1 = 1 − 1 = 0). Capping a one-word chain (τ, c) with it in degree 0 gives
  (τ, c), so pairing with ψ gives c ψ(τ) (cap_single), and for c = 1 this is evaluation at τ (top_cap). Hence the
  relative cycle of lang/PDTopCyc.top_cycle is the cap product [τ] ∩ 1 (top_cap_cycle): the class 1 ∈ H^0 is sent
  to the fundamental class of (Δ, ∂Δ), the top-degree base case of the duality ladder.
    one_coc, cap_single, top_cap, top_cap_cycle
  Lean 4 core plus lang/PDTopCyc, lib/SimpCap; proofs by hand (lib_ring), no axioms.
-/
import lang.PDTopCyc
import lib.SimpCap
import lib.RingTac

namespace PDTopCap

open DetChain LibRing LibSum SimpCob MVGlue PDLoc PDRel LibSimpCap PDTopCyc

section
variable {R : Type} (K : CRing R)

/-- **the constant cochain 1 is a cocycle.** -/
theorem one_coc (σ : List Nat) : cob K 1 (fun _ => K.one) σ = K.zero := by
  show sum (toSemi K) (fun i => K.mul (sg K i) K.one) (rng (1 + 1)) = K.zero
  rw [sum_rng_succ (toSemi K) _ 1, sum_rng_succ (toSemi K) _ 0]
  show K.add (K.add K.zero (K.mul K.one K.one)) (K.mul (K.neg K.one) K.one) = K.zero
  lib_ring

/-- capping (τ, c) with 1 in degree 0 and pairing with ψ gives c ψ(τ). -/
theorem cap_single (τ : List Nat) (c : R) (ψ : List Nat → R) :
    ev K ψ (capc K 0 (fun _ => K.one) [(τ, c)]) = K.mul c (evW τ ψ) := by
  show K.add (K.mul (K.mul c K.one) (ψ τ)) K.zero = K.mul c (ψ τ)
  lib_ring

/-- **[τ] ∩ 1 is evaluation at τ.** -/
theorem top_cap (τ : List Nat) (ψ : List Nat → R) : ev K ψ (capc K 0 (fun _ => K.one) [(τ, K.one)]) = evW τ ψ := by
  rw [cap_single K τ K.one ψ]
  show K.mul K.one (ψ τ) = ψ τ
  lib_ring

/-- **the top relative cycle of (X, short X (m + 1)) is the cap product [τ] ∩ 1.** -/
theorem top_cap_cycle (X : List Nat → Bool) (cX : Closed X) (τ : List Nat) (m : Nat) (hτ : X τ = true)
    (hl : τ.length = m + 1) :
    (rel K X (short X (m + 1)) m).Z (fun ψ => ev K ψ (capc K 0 (fun _ => K.one) [(τ, K.one)])) := by
  have h := top_cycle K X cX τ m hτ hl
  have e : ∀ ψ : List Nat → R, evW τ ψ = ev K ψ (capc K 0 (fun _ => K.one) [(τ, K.one)]) :=
    fun ψ => (top_cap K τ ψ).symm
  exact ⟨⟨lin_ext K _ _ e h.1.1, loc_ext X _ _ e h.1.2⟩, loc_ext _ _ _ (fun θ => e (cob K m θ)) h.2⟩

end

end PDTopCap

#print axioms PDTopCap.one_coc
#print axioms PDTopCap.cap_single
#print axioms PDTopCap.top_cap
#print axioms PDTopCap.top_cap_cycle
