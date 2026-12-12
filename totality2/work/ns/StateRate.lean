/-
  ns/StateRate.lean — T37 cycle 856 (goal G565): the rate bound at any state of energy ≤ A², for the concrete
  supercritical model over any ordered ring without zero divisors (ℚ included). With w = k = 4ⁿ, c = M = 2ⁿ, ν = 3,
  A = m·1, a_0 = 0, a_{N+1} = 0 and Σ_{n<N} a_{n+1}² ≤ A²:
    Σ_{n<N} 4^{n+1} a_{n+1}(−3·4^{n+1} a_{n+1} + dyN(c, a)_n) ≤ B_head(A², A, n₀ = m).
  This is SemiWDy's rate hypothesis at every step of a scheme whose energy stays ≤ A² (e.g. A² ≥ 2E₀ with
  SemiDyadic), giving a uniform remainder for the CFL-version weighted bound.

  Lean 4 core plus ns/RatModel (P2, P4, crit_g, nn_qq_g, cast lemmas), ns/SqRoot (le_of_sq_le),
  ns/DyCN (mode_E), ns/DyadicLarge (rate_bound).
-/
import ns.SqRoot
import ns.DyCN
import ns.RatModel

namespace StateRate
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge RatModel SqRoot DyCN

theorem state_rate {R : Type} (K : CRing R) (O : OrdR K) (a : Nat → R) (m N : Nat)
    (h0 : a 0 = K.zero) (hN : ∀ i, N + 1 ≤ i → a i = K.zero)
    (hE : Le K O.toCone (sumN K (fun n => K.mul (a (n + 1)) (a (n + 1))) N) (K.mul (castN K m) (castN K m))) :
    Le K O.toCone (sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (a (n + 1))
        (K.add (K.neg (K.mul (castN K 3) (K.mul (P4 K (n + 1)) (a (n + 1))))) (dyN K (P2 K) a n)))) N)
      (sumN K (fun n => if n < m then K.mul (qq K (P4 K) (P2 K) n) (K.mul (K.mul (castN K m) (castN K m)) (castN K m)) else K.zero) N) := by
  have hA : O.nn (castN K m) := nn_cast K O.toCone m
  have mE := mode_E K O.toCone a N h0 hN
  have mEA : ∀ i, Le K O.toCone (K.mul (a i) (a i)) (K.mul (castN K m) (castN K m)) :=
    fun i => le_trans' K O.toCone _ _ _ (mE i) hE
  have aA : ∀ i, Le K O.toCone (a i) (castN K m) := fun i => SqRoot.le_of_sq_le K O (a i) (castN K m) hA (mEA i)
  exact rate_bound K O.toCone (P4 K) (P2 K) (P4 K) a (P2 K) (castN K 3) (castN K m) (K.mul (castN K m) (castN K m)) m N
    h0 (hN (N + 1) (Nat.le_refl _)) (nn_qq_g K O.toCone) (fun n _ => crit_g K n)
    (fun n hn => le_trans' K O.toCone _ _ _ (aA (n + 1))
      (le_trans' K O.toCone _ _ _ (cast_mono K O.toCone m n hn) (cast_le_p2 K O.toCone n)))
    (fun n => aA (n + 1)) hA mEA
    (fun n => O.nn_mul _ _ (nn_cast K O.toCone 3) (O.nn_mul _ _ (nn_pw K O.toCone _ (nn_cast K O.toCone 4) n)
      (O.nn_mul _ _ (nn_pw K O.toCone _ (nn_cast K O.toCone 4) n) (O.nn_sq _))))

end StateRate

#print axioms StateRate.state_rate
