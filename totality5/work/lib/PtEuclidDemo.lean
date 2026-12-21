/-
  lib/PtEuclidDemo.lean — T46 shared library: worked example for the Euclidean tools of the polynomial ring
  Pt K of lib/PolyCRing, over a commutative ring without zero divisors and with 1 ≠ 0:
    sq_minus_one         x² − 1 = (x − 1)(x + 1)
    gcd_demo             a monic d = u (x² − 1) + v (x − 1) dividing x − 1 is x − 1
    gcd_demo_exists      with inv: such a monic d exists (Bézout + normalization), hence it is x − 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtGcdMonic

namespace LibPtEuclidDemo
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtFactor
  LibPtMonicProd LibPtBezout LibPtGcdMonic LibPtPow

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- x² − 1. -/
def sqm1 : Pt K := (polyR K).add ((polyR K).mul (Xp K) (Xp K)) ((polyR K).neg (polyR K).one)

theorem sq_minus_one : sqm1 K = (polyR K).mul (linT K K.one) ((polyR K).add (Xp K) (polyR K).one) := by
  show _ = (polyR K).mul ((polyR K).add (Xp K) ((polyR K).neg (Cp K K.one))) _
  rw [Cp_one]; show (polyR K).add ((polyR K).mul (Xp K) (Xp K)) ((polyR K).neg (polyR K).one) = _; lib_ring

/-- **gcd(x² − 1, x − 1) = x − 1 among monic Bézout combinations.** -/
theorem gcd_demo (hK : NoZD K) (h10 : K.one ≠ K.zero) (n : Nat) (u v d : Pt K) (hm : Monic K n d)
    (hd : (polyR K).add ((polyR K).mul u (sqm1 K)) ((polyR K).mul v (linT K K.one)) = d)
    (h2 : PDvd K d (linT K K.one)) : d = linT K K.one := by
  have hl : PDvd K (linT K K.one) d :=
    common_dvd K _ _ _ u v d ⟨_, sq_minus_one K⟩ (pdvd_refl K _) hd
  exact monic_assoc_eq K hK h10 n 1 d (linT K K.one) hm (monic_linT K K.one) h2 hl

/-- **With a constructive inverse the monic gcd exists and is x − 1.** -/
theorem gcd_demo_exists (hK : NoZD K) (h10 : K.one ≠ K.zero) (inv : R → R)
    (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one) :
    ∃ (n : Nat) (u v d : Pt K), Monic K n d ∧
      (polyR K).add ((polyR K).mul u (sqm1 K)) ((polyR K).mul v (linT K K.one)) = d ∧ d = linT K K.one := by
  cases bezout K inv hinv (sqm1 K) (linT K K.one) with
  | intro u h1 =>
    cases h1 with
    | intro v h2 =>
      cases h2 with
      | intro d h3 =>
        have hd0 : d ≠ (polyR K).zero := fun h0 => by
          cases h3.2.2 with
          | intro c hc =>
            rw [h0] at hc
            exact monic_ne_zero K h10 1 _ (monic_linT K K.one) (hc.trans (by lib_ring))
        cases monic_normalize K inv hinv d hd0 with
        | intro n h4 =>
          cases h4 with
          | intro c h5 =>
            cases h5 with
            | intro w h6 =>
              cases h6 with
              | intro g h7 =>
                -- g = w · d is monic, a Bézout combination, and divides both
                have hg : g = (polyR K).mul (Cp K w) d := by
                  rw [h7.2.1]
                  have t : (polyR K).mul (Cp K w) ((polyR K).mul (Cp K c) g)
                      = (polyR K).mul ((polyR K).mul (Cp K c) (Cp K w)) g := by lib_ring
                  rw [t, LibPtChebDemo.Cp_mul, h7.2.2]; show g = (polyR K).mul (polyR K).one g; lib_ring
                have hb : (polyR K).add ((polyR K).mul ((polyR K).mul (Cp K w) u) (sqm1 K))
                    ((polyR K).mul ((polyR K).mul (Cp K w) v) (linT K K.one)) = g := by
                  rw [hg, ← h3.1]; lib_ring
                have dv : ∀ f : Pt K, PDvd K d f → PDvd K g f := fun f hf => by
                  cases hf with
                  | intro e he => exact ⟨(polyR K).mul (Cp K c) e, by rw [he, h7.2.1]; lib_ring⟩
                exact ⟨n, _, _, g, h7.1, hb,
                  gcd_demo K hK h10 n _ _ g h7.1 hb (dv _ h3.2.2)⟩

end LibPtEuclidDemo

#print axioms LibPtEuclidDemo.sq_minus_one
#print axioms LibPtEuclidDemo.gcd_demo
#print axioms LibPtEuclidDemo.gcd_demo_exists
