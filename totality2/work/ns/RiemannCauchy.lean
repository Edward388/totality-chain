/-
  ns/RiemannCauchy.lean — T37 cycle 1888 (goal G860d2c, abstract part): Riemann sums on dyadic grids converge.
  Level j has n_j cells of width 2h'_j (h'_j the step of level j + 1) and integrand f_j; level j + 1 has 2n_j cells of
  width h'_j and integrand f_{j+1} = g_j. If on each coarse cell |g_j(2k) − f_j(k)| ≤ ε_j and |g_j(2k+1) − f_j(k)| ≤ δ_j
  and the budget Σ_{k<n_j} h'_j(ε_j + δ_j) is at most D·hʲ (2h = 1), then j ↦ S_j is Cauchy (Archimedean field):
    riemann_cauchy   (RiemannStep.riemann_step + RealLinear.cauchy_lin)
  The NS instance takes ε_j from the step-size estimate (StepUniformS) and δ_j from one fine step (TimeLip).
  Lean 4 core plus ns/RealLinear.
-/
import ns.RealLinear

namespace RiemannCauchy
open DetChain NSChain DyadicSmallGlobal LibRing LibCS LibGron LibCauchy RealBridge RealArch EnstGronwall DyadicLarge
  RiemannStep RealLinear

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one)

include mul_inv in
theorem riemann_cauchy (arch : ∀ x, ∃ n, Le K O.toCone x (castN K n)) (S : Nat → R) (n : Nat → Nat)
    (hp ε δ : Nat → R) (f : Nat → Nat → R) (D h : R) (hD : O.nn D) (hh : O.nn h) (hh2 : K.mul h (tw K) = K.one)
    (hpn : ∀ j, O.nn (hp j))
    (hS0 : ∀ j, S j = sumN K (fun k => K.mul (K.add (hp j) (hp j)) (f j k)) (n j))
    (hS1 : ∀ j, S (j + 1) = sumN K (fun i => K.mul (hp j) (f (j + 1) i)) (2 * n j))
    (h1 : ∀ j k, k < n j → Close K (posO K O) (ε j) (f (j + 1) (2 * k)) (f j k))
    (h2 : ∀ j k, k < n j → Close K (posO K O) (δ j) (f (j + 1) (2 * k + 1)) (f j k))
    (hb : ∀ j, Le K O.toCone (sumN K (fun _ => K.mul (hp j) (K.add (ε j) (δ j))) (n j)) (K.mul D (pwr K h j))) :
    Cauchy K (posO K O) S := by
  refine cauchy_lin K O inv mul_inv arch S D h hD hh hh2 (fun j => ?_)
  have c := riemann_step K (posO K O) (hp j) (ε j) (δ j) (hpn j) (f j) (f (j + 1)) (n j) (h1 j) (h2 j)
  rw [← hS0 j, ← hS1 j] at c
  exact close_mono K (posO K O) c (le_of_Le K O (hb j))

end Gen
end RiemannCauchy

#print axioms RiemannCauchy.riemann_cauchy
