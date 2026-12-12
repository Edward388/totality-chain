/-
  ns/DissipEZ.lean — T37 goal G795-C3 (small data, input EZ): the enstrophy time sum that the window closeness
  (RateSum.gron_window, SmallClose.small_close) takes as EZ, from the energy inequality of the projected CN run
  (CN3DDissip.dissip_le: hν·Σ_{t<T} D_t ≤ E(a₀), D_t the midpoint dissipation):
    xs_sumN   Σ_{t<n} h·f_t (GoodSum.xs) = h·Σ_{t<n} f_t (NSChain.sumN)
    ez_of     hν·Σ f ≤ E₀  ⇒  Σ_{t<n} h·f_t ≤ iν·E₀
    ez_run    for every truncation and every T: Σ_{t<T} h·D_t ≤ iν·E(a₀)
  Lean 4 core plus ns/CN3DDissip, ns/GoodSum.
-/
import ns.CN3DDissip
import ns.GoodSum

namespace DissipEZ
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D GalerkinForce LerayProj LerayProj2 PlanarCN
  DyadicSmallGlobal PlanarInv CN3DEnergy CN3DGlobal CN3DDissip DyadicLarge GoodSum

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem xs_sumN (h : R) (f : Nat → R) : ∀ n, xs K (fun t => K.mul h (f t)) n = K.mul h (sumN K f n)
  | 0 => by
    show K.zero = K.mul h K.zero
    lib_ring
  | n + 1 => by
    show K.add (K.mul h (f n)) (xs K (fun t => K.mul h (f t)) n) = K.mul h (K.add (sumN K f n) (f n))
    rw [xs_sumN h f n]
    generalize sumN K f n = s
    generalize f n = a
    lib_ring

theorem ez_of (h ν iν E0 : R) (f : Nat → R) (hνi : K.mul ν iν = K.one) (hiν : O.nn iν) (n : Nat)
    (H : Le K O.toCone (K.mul (K.mul h ν) (sumN K f n)) E0) :
    Le K O.toCone (xs K (fun t => K.mul h (f t)) n) (K.mul iν E0) := by
  rw [xs_sumN K h f n]
  have s := le_mul_nn K O.toCone iν _ _ hiν H
  have e : K.mul iν (K.mul (K.mul h ν) (sumN K f n)) = K.mul h (sumN K f n) := by
    generalize sumN K f n = S
    have e1 : K.mul iν (K.mul (K.mul h ν) S) = K.mul (K.mul ν iν) (K.mul h S) := by lib_ring
    rw [e1, hνi]
    lib_ring
  rw [e] at s
  exact s

/-- **EZ from the energy inequality**, uniform in the truncation and in T. -/
theorem ez_run (h10 : K.one ≠ K.zero) (l : List I) (δ : I → I → I → R) (ι h ν iν : R) (k : I → V3 R) (κ w : I → R)
    (a : Nat → I → V3 R) (hw : ∀ r, O.nn (w r)) (hh : O.nn h) (hν : O.nn ν)
    (hνi : K.mul ν iν = K.one) (hiν : O.nn iν)
    (hκ : ∀ r, K.mul (dot3 K (k r) (k r)) (κ r) = K.one) (h0 : ∀ r, dot3 K (k r) (a 0 r) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (w r) (a (t + 1) r) (a t r)
      (proj K (κ r) (k r) (Nl K l δ ι k (sv3 K (a t) (a (t + 1))) (sv3 K (a t) (a (t + 1))) r))) (T : Nat) :
    Le K O.toCone (xs K (fun t => K.mul h (D K l w (a t) (a (t + 1)))) T) (K.mul iν (E K l (a 0))) :=
  ez_of K O h ν iν (E K l (a 0)) (fun t => D K l w (a t) (a (t + 1))) hνi hiν T
    (dissip_le K O h10 l δ ι h ν k κ w a hw hh hν hκ h0 htri hsym h2 st T)

end Ord
end DissipEZ

#print axioms DissipEZ.xs_sumN
#print axioms DissipEZ.ez_of
#print axioms DissipEZ.ez_run
