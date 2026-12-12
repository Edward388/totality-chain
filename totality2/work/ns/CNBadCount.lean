/-
  ns/CNBadCount.lean — T37 G795-P, lemma P3: the number of bad steps of the projected Crank–Nicolson Fourier–Galerkin
  scheme of 3D Navier–Stokes is bounded by the energy, for every divergence-free datum. With a marking s of the
  steps (s t = true ⇒ λ ≤ D_t, D_t = Σ w|a_t + a_{t+1}|² ≥ 0) and bc s N = #{t < N : s t = true}:
      hν · (λ · bc s N) ≤ E(a_0).
    bc            the count
    sum_ge_count  λ · bc s N ≤ Σ_{t<N} D_t   (D ≥ 0)
    bad_count     the statement (CN3DDissip.dissip_le)

  Lean 4 core plus ns/CN3DDissip. Proofs by hand.
-/
import ns.CN3DDissip
import ns.DyadicLarge

namespace CNBadCount
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce LerayProj PlanarCN
  CN3DGlobal CN3DDissip

def bc (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bc s n + cond (s n) 1 0

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sum_ge_count (s : Nat → Bool) (lam : R) (Dt : Nat → R) (hD : ∀ t, O.nn (Dt t))
    (hs : ∀ t, s t = true → Le K O.toCone lam (Dt t)) :
    ∀ N, Le K O.toCone (K.mul lam (castN K (bc s N))) (sumN K Dt N)
  | 0 => ⟨K.mul K.zero K.zero, O.nn_sq K.zero, by
      show K.add (K.mul lam K.zero) (K.mul K.zero K.zero) = K.zero
      lib_ring⟩
  | N + 1 => by
    have ih := sum_ge_count s lam Dt hD hs N
    show Le K O.toCone (K.mul lam (castN K (bc s N + cond (s N) 1 0))) (K.add (sumN K Dt N) (Dt N))
    cases hb : s N with
    | false =>
      have t := le_add' K O.toCone _ _ _ _ ih ⟨Dt N, hD N, K.zero_add _⟩
      rw [add_zero'] at t
      exact t
    | true =>
      have t := le_add' K O.toCone _ _ _ _ ih (hs N hb)
      have e : K.add (K.mul lam (castN K (bc s N))) lam = K.mul lam (castN K (bc s N + cond true 1 0)) := by
        show _ = K.mul lam (K.add K.one (castN K (bc s N)))
        generalize castN K (bc s N) = c
        lib_ring
      rw [e] at t
      exact t

variable {I : Type}

/-- **Bad-step count for the 3D CN scheme**, every divergence-free datum. -/
theorem bad_count (h10 : K.one ≠ K.zero) (l : List I) (δ : I → I → I → R) (ι h ν : R) (k : I → V3 R) (κ w : I → R)
    (a : Nat → I → V3 R) (hw : ∀ r, O.nn (w r)) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ r, K.mul (dot3 K (k r) (k r)) (κ r) = K.one) (h0 : ∀ r, dot3 K (k r) (a 0 r) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (w r) (a (t + 1) r) (a t r)
      (proj K (κ r) (k r) (Nl K l δ ι k (sv3 K (a t) (a (t + 1))) (sv3 K (a t) (a (t + 1))) r)))
    (s : Nat → Bool) (lam : R) (hs : ∀ t, s t = true → Le K O.toCone lam (D K l w (a t) (a (t + 1)))) (N : Nat) :
    Le K O.toCone (K.mul (K.mul h ν) (K.mul lam (castN K (bc s N)))) (E K l (a 0)) :=
  le_trans' K O.toCone _ _ _
    (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ hh hν)
      (sum_ge_count K O s lam (fun t => D K l w (a t) (a (t + 1)))
        (fun _ => lnn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (d3nn K O.toCone _)) l) hs N))
    (dissip_le K O h10 l δ ι h ν k κ w a hw hh hν hκ h0 htri hsym h2 st N)

end Ord
end CNBadCount

#print axioms CNBadCount.sum_ge_count
#print axioms CNBadCount.bad_count
