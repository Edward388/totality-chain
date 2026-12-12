/-
  ns/RealIntegral.lean — T37 cycle 1868 (goal G860b, real layer): the integrated Galerkin equation passes to the
  limit in the Cauchy reals.
    ofO           the NS ordered ring with an inverse as an ordered field of lib/OField (LibOF.OF)
    lim_diff      x, y Cauchy and x_j − y_j = S_j for every j  ⇒  S Cauchy and x − y ≈ S
    lim_integral  for step-halving solutions a_j (StepC with step h_j) and grid times n_j: if j ↦ a_j(n_j) and
                  j ↦ a_j(0) are Cauchy, the Riemann sums S_j = Σ_{k<n_j} h_j(N_{j,k} − νw·a_j(k+1)) are Cauchy and
                  lim a_j(n_j) − lim a_j(0) ≈ lim S_j   (the limit of the Riemann sums is the time integral).
  Lean 4 core plus ns/RealBridge, ns/IntegralForm.
-/
import ns.RealBridge
import ns.IntegralForm
import lib.CReal

namespace RealIntegral
open DetChain NSChain DyadicSmallGlobal LibRing LibCS LibGron LibCauchy RealBridge

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one)

def ofO : LibOF.OF K (posO K O) where
  inv := inv
  mul_inv := mul_inv
  total := fun x => by
    cases O.total K.zero x with
    | inl h =>
      cases h with
      | intro d hd =>
        left
        show O.nn x
        rw [← hd.2, K.zero_add]
        exact hd.1
    | inr h =>
      cases h with
      | intro d hd =>
        right
        show O.nn (K.neg x)
        have e : K.neg x = d := by
          rw [show K.neg x = K.add (K.neg x) (K.add x d) by rw [hd.2]; lib_ring]
          lib_ring
        rw [e]
        exact hd.1
  antisymm := fun x h1 h2 =>
    O.antisym x K.zero ⟨K.neg x, h2, by lib_ring⟩ ⟨x, h1, K.zero_add x⟩

theorem lim_diff (P : Pos K) (F : LibOF.OF K P) (x y S : Nat → R) (hx : Cauchy K P x) (hy : Cauchy K P y)
    (h : ∀ j, K.add (x j) (K.neg (y j)) = S j) :
    Cauchy K P S ∧ Eqv K P (addS K x (negS K y)) S := by
  have c := cauchy_add K P F hx (cauchy_neg K P hy)
  refine ⟨fun e he => ?_, LibCReal.eqv_of_pt K P h⟩
  cases c e he with
  | intro N hN =>
    refine ⟨N, fun m n hm hn => ?_⟩
    have t := hN m n hm hn
    rw [show addS K x (negS K y) m = S m from h m, show addS K x (negS K y) n = S n from h n] at t
    exact t

include mul_inv in
theorem lim_integral (ν w : R) (hj : Nat → R) (a N : Nat → Nat → R) (nT : Nat → Nat)
    (hs : ∀ j k, EnstStep.StepC K (hj j) ν w (a j (k + 1)) (a j k) (N j k))
    (hT : Cauchy K (posO K O) (fun j => a j (nT j))) (h0 : Cauchy K (posO K O) (fun j => a j 0)) :
    Cauchy K (posO K O) (fun j => sumN K (fun k => K.mul (hj j) (K.add (N j k) (K.neg (K.mul (K.mul ν w) (a j (k + 1)))))) (nT j))
    ∧ Eqv K (posO K O) (addS K (fun j => a j (nT j)) (negS K (fun j => a j 0)))
        (fun j => sumN K (fun k => K.mul (hj j) (K.add (N j k) (K.neg (K.mul (K.mul ν w) (a j (k + 1)))))) (nT j)) :=
  lim_diff K (posO K O) (ofO K O inv mul_inv) _ _ _ hT h0
    (fun j => IntegralForm.integral K (hj j) ν w (a j) (N j) (hs j) (nT j))

end Gen
end RealIntegral

#print axioms RealIntegral.ofO
#print axioms RealIntegral.lim_diff
#print axioms RealIntegral.lim_integral
