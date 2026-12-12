/-
  lib/PrismCohom.lean — T46 shared library: homotopy invariance on cohomology (agent1 SC S4; lib/Prism).
  For a cocycle φ of degree n, the pull-backs along any two vertex maps f, g differ by the coboundary of P φ
  on simplices with n + 1 vertices; in particular g^*φ is a coboundary iff f^*φ is.
    pull_htpy        δφ = 0 ⇒ g^*φ(σ) − f^*φ(σ) = δ(P φ)(σ)
    pull_htpy_cobd   δφ = 0 and f^*φ = δχ on all (n+1)-vertex simplices ⇒ g^*φ = δ(χ + P φ) there
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Prism

namespace LibPrismCohom
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCochainMap LibPrism

variable {R : Type} (K : CRing R) (f g : Nat → Nat)

theorem P_zero_of (N : Nat) (ψ : List Nat → R) (h : ∀ τ, ψ τ = K.zero) (σ : List Nat) : P K f g N ψ σ = K.zero := by
  show sum (toSemi K) (fun i => K.mul (sg K i) (ψ (prism f g σ i))) (rng N) = K.zero
  rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun i => by show K.mul (sg K i) (ψ (prism f g σ i)) = K.zero; rw [h]; lib_ring) _]
  exact sum_zero (toSemi K) _

theorem pull_htpy (n : Nat) (φ : List Nat → R) (hφ : ∀ τ, cob K (n + 1) φ τ = K.zero) (σ : List Nat)
    (hσ : σ.length = n + 1) : sub K (pull g φ σ) (pull f φ σ) = cob K n (P K f g n φ) σ := by
  show sub K (φ (σ.map g)) (φ (σ.map f)) = _
  rw [← prism_htpy K f g n φ σ hσ, P_zero_of K f g (n + 1) _ hφ σ]; lib_ring

theorem cob_add' (n : Nat) (a b : List Nat → R) (σ : List Nat) :
    cob K n (fun τ => K.add (a τ) (b τ)) σ = K.add (cob K n a σ) (cob K n b σ) := by
  refine Eq.trans (sum_ext (toSemi K) _ (fun i => K.add (K.mul (sg K i) (a (del σ i))) (K.mul (sg K i) (b (del σ i))))
    (fun i => by show K.mul (sg K i) (K.add (a (del σ i)) (b (del σ i))) = _; lib_ring) _) ?_
  exact sum_add (toSemi K) _ _ _

theorem pull_htpy_cobd (n : Nat) (φ χ : List Nat → R) (hφ : ∀ τ, cob K (n + 1) φ τ = K.zero) (σ : List Nat)
    (hσ : σ.length = n + 1) (hf : pull f φ σ = cob K n χ σ) :
    pull g φ σ = cob K n (fun τ => K.add (χ τ) (P K f g n φ τ)) σ := by
  rw [cob_add', ← hf, ← pull_htpy K f g n φ hφ σ hσ]; unfold sub; lib_ring

end LibPrismCohom

#print axioms LibPrismCohom.P_zero_of
#print axioms LibPrismCohom.pull_htpy
#print axioms LibPrismCohom.cob_add'
#print axioms LibPrismCohom.pull_htpy_cobd
