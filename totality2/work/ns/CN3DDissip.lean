/-
  ns/CN3DDissip.lean — T37 goal s6g: the discrete energy equality of the projected Crank–Nicolson Fourier–Galerkin
  scheme of 3D Navier–Stokes, summed in time, for every datum and every truncation:
      E(a_T) + hν Σ_{t<T} D_t = E(a_0),   D_t = Σ_r w_r |a_{t+1,r} + a_{t,r}|²,
  so the time-integrated (doubled-midpoint) enstrophy is bounded by the initial energy: hν Σ_t D_t ≤ E(a_0).
    step_eq       E(a_{t+1}) + hν D_t = E(a_t)   (CN3DEnergy.e_sum with zero force term)
    energy_eq     the summed equality
    dissip_le     hν Σ_{t<T} D_t ≤ E(a_0)

  Lean 4 core plus ns/CN3DGlobal. Proofs by hand.
-/
import ns.CN3DGlobal

namespace CN3DDissip
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D GalerkinForce LerayProj LerayProj2 PlanarCN
  DyadicSmallGlobal PlanarInv CN3DEnergy CN3DGlobal

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

def D (l : List I) (w : I → R) (b b' : I → V3 R) : R :=
  lsum K (fun r => K.mul (w r) (dot3 K (add3 K (b' r) (b r)) (add3 K (b' r) (b r)))) l

theorem step_eq (h10 : K.one ≠ K.zero) (l : List I) (δ : I → I → I → R) (ι h ν : R) (k : I → V3 R) (κ w : I → R)
    (a : Nat → I → V3 R) (hw : ∀ r, O.nn (w r)) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ r, K.mul (dot3 K (k r) (k r)) (κ r) = K.one) (h0 : ∀ r, dot3 K (k r) (a 0 r) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (w r) (a (t + 1) r) (a t r)
      (proj K (κ r) (k r) (Nl K l δ ι k (sv3 K (a t) (a (t + 1))) (sv3 K (a t) (a (t + 1))) r)))
    (t : Nat) :
    K.add (E K l (a (t + 1))) (K.mul (K.mul h ν) (D K l w (a t) (a (t + 1)))) = E K l (a t) := by
  have dv := div_all3 K O h10 l δ ι h ν k κ w a hw hh hν hκ h0 st
  have sdiv : ∀ p, dot3 K (add3 K (a (t + 1) p) (a t p)) (k p) = K.zero := fun p => by
    rw [dot3_comm K, dot3_add, dv (t + 1) p, dv t p]
    exact K.zero_add K.zero
  have e := e_sum K w h ν (a t) (a (t + 1)) _ (st t) l
  have en : lsum K (fun r => dot3 K (add3 K (a (t + 1) r) (a t r))
      (proj K (κ r) (k r) (Nl K l δ ι k (sv3 K (a t) (a (t + 1))) (sv3 K (a t) (a (t + 1))) r))) l = K.zero :=
    e_neutral K l δ ι k (sv3 K (a t) (a (t + 1))) κ sdiv htri hsym h2
  rw [en, mul_zero K, add_zero'] at e
  exact e

theorem energy_eq (h10 : K.one ≠ K.zero) (l : List I) (δ : I → I → I → R) (ι h ν : R) (k : I → V3 R) (κ w : I → R)
    (a : Nat → I → V3 R) (hw : ∀ r, O.nn (w r)) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ r, K.mul (dot3 K (k r) (k r)) (κ r) = K.one) (h0 : ∀ r, dot3 K (k r) (a 0 r) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (w r) (a (t + 1) r) (a t r)
      (proj K (κ r) (k r) (Nl K l δ ι k (sv3 K (a t) (a (t + 1))) (sv3 K (a t) (a (t + 1))) r))) :
    ∀ T, K.add (E K l (a T)) (K.mul (K.mul h ν) (sumN K (fun t => D K l w (a t) (a (t + 1))) T)) = E K l (a 0)
  | 0 => by
    show K.add (E K l (a 0)) (K.mul (K.mul h ν) K.zero) = E K l (a 0)
    rw [mul_zero K, add_zero']
  | T + 1 => by
    have ih := energy_eq h10 l δ ι h ν k κ w a hw hh hν hκ h0 htri hsym h2 st T
    have s := step_eq K O h10 l δ ι h ν k κ w a hw hh hν hκ h0 htri hsym h2 st T
    show K.add (E K l (a (T + 1))) (K.mul (K.mul h ν) (K.add (sumN K (fun t => D K l w (a t) (a (t + 1))) T)
      (D K l w (a T) (a (T + 1))))) = E K l (a 0)
    rw [← ih, ← s]
    generalize E K l (a (T + 1)) = x
    generalize sumN K (fun t => D K l w (a t) (a (t + 1))) T = y
    generalize D K l w (a T) (a (T + 1)) = z
    lib_ring

/-- **Integrated enstrophy bound**: hν Σ_{t<T} D_t ≤ E(a_0) for every T. -/
theorem dissip_le (h10 : K.one ≠ K.zero) (l : List I) (δ : I → I → I → R) (ι h ν : R) (k : I → V3 R) (κ w : I → R)
    (a : Nat → I → V3 R) (hw : ∀ r, O.nn (w r)) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ r, K.mul (dot3 K (k r) (k r)) (κ r) = K.one) (h0 : ∀ r, dot3 K (k r) (a 0 r) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (w r) (a (t + 1) r) (a t r)
      (proj K (κ r) (k r) (Nl K l δ ι k (sv3 K (a t) (a (t + 1))) (sv3 K (a t) (a (t + 1))) r))) (T : Nat) :
    Le K O.toCone (K.mul (K.mul h ν) (sumN K (fun t => D K l w (a t) (a (t + 1))) T)) (E K l (a 0)) :=
  ⟨E K l (a T), lnn K O.toCone _ (fun r => d3nn K O.toCone (a T r)) l,
    (K.add_comm _ _).trans (energy_eq K O h10 l δ ι h ν k κ w a hw hh hν hκ h0 htri hsym h2 st T)⟩

end Ord
end CN3DDissip

#print axioms CN3DDissip.step_eq
#print axioms CN3DDissip.energy_eq
#print axioms CN3DDissip.dissip_le
