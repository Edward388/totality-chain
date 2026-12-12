/-
  ns/RealLinear.lean — T37 cycle 1880 (goal G860d2c, piece): a linear geometric rate gives a Cauchy sequence in an
  Archimedean ordered field (lib/CauchySeq's Close, the cone of RealBridge):
    geo_id      2h = 1  ⇒  Σ_{i<J} hⁱ + 2hᴶ = 2
    close_tele  |s_{i+1} − s_i| ≤ D·hⁱ for all i  ⇒  |s_{j+J} − s_j| ≤ Σ_{i<J} D·h^{j+i}
    close_geo   …  ≤ 2D·hʲ
    cauchy_lin  |s_{i+1} − s_i| ≤ D·hⁱ (2h = 1, Archimedean)  ⇒  s is Cauchy
  For the Riemann sums of the step-halving scheme (RiemannStep: |S_{j+1} − S_j| ≤ T(ε_j + δ_j) = O(h_j)).
  Lean 4 core plus ns/RealArch, ns/RiemannStep.
-/
import ns.RealArch
import ns.RiemannStep

namespace RealLinear
open DetChain NSChain DyadicSmallGlobal LibRing LibCS LibGron LibCauchy RealBridge RealArch EnstGronwall DyadicLarge
  RiemannStep

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem geo_id (h : R) (hh2 : K.mul h (tw K) = K.one) : ∀ J,
    K.add (sumN K (fun i => pwr K h i) J) (K.mul (tw K) (pwr K h J)) = tw K
  | 0 => by show K.add K.zero (K.mul (tw K) K.one) = tw K; lib_ring
  | J + 1 => by
    show K.add (K.add (sumN K (fun i => pwr K h i) J) (pwr K h J)) (K.mul (tw K) (K.mul h (pwr K h J))) = tw K
    have e : K.add (K.add (sumN K (fun i => pwr K h i) J) (pwr K h J)) (K.mul (tw K) (K.mul h (pwr K h J)))
        = K.add (K.add (sumN K (fun i => pwr K h i) J) (pwr K h J)) (K.mul (K.mul h (tw K)) (pwr K h J)) := by lib_ring
    rw [e, hh2, ← geo_id h hh2 J]; unfold tw; lib_ring

theorem close_tele (s : Nat → R) (D h : R) (hs : ∀ i, Close K (posO K O) (K.mul D (pwr K h i)) (s (i + 1)) (s i))
    (j : Nat) : ∀ J, Close K (posO K O) (sumN K (fun i => K.mul D (pwr K h (j + i))) J) (s (j + J)) (s j)
  | 0 => close_refl K (posO K O) O.nn_zero (s j)
  | J + 1 => by
    have a := close_tele s D h hs j J
    have b := hs (j + J)
    have c' := close_tri K (posO K O) b a
    show Close K (posO K O) (K.add (sumN K (fun i => K.mul D (pwr K h (j + i))) J) (K.mul D (pwr K h (j + J)))) (s (j + J + 1)) (s j)
    rw [show K.add (sumN K (fun i => K.mul D (pwr K h (j + i))) J) (K.mul D (pwr K h (j + J)))
        = K.add (K.mul D (pwr K h (j + J))) (sumN K (fun i => K.mul D (pwr K h (j + i))) J) by lib_ring]
    exact c'

theorem pwr_add' (h : R) (j : Nat) : ∀ i, pwr K h (j + i) = K.mul (pwr K h j) (pwr K h i)
  | 0 => by show pwr K h j = K.mul (pwr K h j) K.one; lib_ring
  | i + 1 => by
    show K.mul h (pwr K h (j + i)) = K.mul (pwr K h j) (K.mul h (pwr K h i))
    rw [pwr_add' h j i]; lib_ring

theorem sum_scale (D h : R) (j : Nat) : ∀ J,
    sumN K (fun i => K.mul D (pwr K h (j + i))) J = K.mul (K.mul D (pwr K h j)) (sumN K (fun i => pwr K h i) J)
  | 0 => by show K.zero = K.mul (K.mul D (pwr K h j)) K.zero; lib_ring
  | J + 1 => by
    show K.add (sumN K (fun i => K.mul D (pwr K h (j + i))) J) (K.mul D (pwr K h (j + J)))
      = K.mul (K.mul D (pwr K h j)) (K.add (sumN K (fun i => pwr K h i) J) (pwr K h J))
    rw [sum_scale D h j J, pwr_add' K h j J]; lib_ring

theorem sum_nn (h : R) (hh : O.nn h) : ∀ J, O.nn (sumN K (fun i => pwr K h i) J)
  | 0 => O.nn_zero
  | J + 1 => O.nn_add _ _ (sum_nn h hh J) (pwr_nn K O h hh J)

theorem close_geo (s : Nat → R) (D h : R) (hD : O.nn D) (hh : O.nn h) (hh2 : K.mul h (tw K) = K.one)
    (hs : ∀ i, Close K (posO K O) (K.mul D (pwr K h i)) (s (i + 1)) (s i)) (j J : Nat) :
    Close K (posO K O) (K.mul (tw K) (K.mul D (pwr K h j))) (s (j + J)) (s j) := by
  have a := close_tele K O s D h hs j J
  rw [sum_scale K D h j J] at a
  refine close_mono K (posO K O) a (le_of_Le K O ⟨K.mul (K.mul D (pwr K h j)) (K.mul (tw K) (pwr K h J)),
    O.nn_mul _ _ (O.nn_mul _ _ hD (pwr_nn K O h hh j)) (O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone)
      (RatModel.nn_one' K O.toCone)) (pwr_nn K O h hh J)), ?_⟩)
  calc K.add (K.mul (K.mul D (pwr K h j)) (sumN K (fun i => pwr K h i) J)) (K.mul (K.mul D (pwr K h j)) (K.mul (tw K) (pwr K h J)))
      = K.mul (K.mul D (pwr K h j)) (K.add (sumN K (fun i => pwr K h i) J) (K.mul (tw K) (pwr K h J))) := by lib_ring
    _ = K.mul (tw K) (K.mul D (pwr K h j)) := by rw [geo_id K h hh2 J]; lib_ring

variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv in
theorem cauchy_lin (arch : ∀ x, ∃ n, Le K O.toCone x (castN K n)) (s : Nat → R) (D h : R) (hD : O.nn D)
    (hh : O.nn h) (hh2 : K.mul h (tw K) = K.one)
    (hs : ∀ i, Close K (posO K O) (K.mul D (pwr K h i)) (s (i + 1)) (s i)) : Cauchy K (posO K O) s := by
  intro e he
  have hen : O.nn e := he.1
  have hy := mul_inv e he.2
  have ntw : O.nn (tw K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  cases arch (K.mul (K.mul (K.mul (tw K) (tw K)) D) (inv e)) with
  | intro n hn =>
    have h1 := le_trans' K O.toCone _ _ _ hn (cast_le_pow K O n).2
    have m1 := le_mul_nn K O.toCone (K.mul e (pwr K h n)) _ _ (O.nn_mul _ _ hen (pwr_nn K O h hh n)) h1
    have e1 : K.mul (K.mul e (pwr K h n)) (K.mul (K.mul (K.mul (tw K) (tw K)) D) (inv e))
        = K.mul (K.mul (K.mul (K.mul (tw K) (tw K)) D) (pwr K h n)) (K.mul e (inv e)) := by lib_ring
    have e2 : K.mul (K.mul e (pwr K h n)) (pwr K (tw K) n) = K.mul e (pwr K (K.mul h (tw K)) n) := by
      rw [← pwr_mul2 K h (tw K) n]; lib_ring
    rw [e1, hy, e2, hh2, pwr_one'] at m1
    rw [show K.mul (K.mul (K.mul (K.mul (tw K) (tw K)) D) (pwr K h n)) K.one
        = K.mul (K.mul (K.mul (tw K) (tw K)) D) (pwr K h n) by lib_ring, show K.mul e K.one = e by lib_ring] at m1
    refine ⟨n, fun a b ha hb => ?_⟩
    cases le_dest' ha with
    | intro k hk =>
      cases le_dest' hb with
      | intro k' hk' =>
        have c1 := close_geo K O s D h hD hh hh2 hs n k
        have c2 := close_geo K O s D h hD hh hh2 hs n k'
        rw [hk] at c1
        rw [hk'] at c2
        have c := close_tri K (posO K O) c1 (close_symm K (posO K O) c2)
        refine close_mono K (posO K O) c (le_of_Le K O (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ m1))
        show K.add (K.add (K.mul (tw K) (K.mul D (pwr K h n))) (K.mul (tw K) (K.mul D (pwr K h n)))) K.zero
          = K.mul (K.mul (K.mul (tw K) (tw K)) D) (pwr K h n)
        unfold tw; lib_ring

end Gen
end RealLinear

#print axioms RealLinear.geo_id
#print axioms RealLinear.close_tele
#print axioms RealLinear.close_geo
#print axioms RealLinear.cauchy_lin
