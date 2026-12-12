/-
  ns/CFLBound.lean — T37 cycle 859 (goal G568): the weighted (H¹-type, w = 4ⁿ) bound for the semi-implicit
  concrete model under a CFL condition, over any ordered ring without zero divisors (ℚ included). Hypotheses:
  the semi-implicit steps a_{t+1}(n+1) − a_t(n+1) = −x_n(a_{t+1}(n+1) + a_t(n+1)) + h·dyN(2ⁿ, a_t)_n with
  x_n = h·3·4^{n+1}, 4x_n ≤ 1 (n < N), boundary zeros, energies Σ a_t(n+1)² ≤ A² (A = m; e.g. from SemiDyadic), and
  the remaining step terms h Σ w Δ N + 2 Σ w x (hN)² ≤ ρ'. Then with E_t = Σ 4^{n+1} a_t(n+1)², G_t = Σ 4^{n+1} x_n a_t(n+1)²:
    (4E_T + G_T) + 6 Σ_{t<T} G_{t+1} ≤ (4E_0 + G_0) + 4·T·(2h·B_head + ρ').

  Lean 4 core plus ns/LowCFL (step_low), ns/StateRate (state_rate), ns/TwoLevelConst, ns/LowAssemble (m2).
-/
import ns.LowCFL
import ns.StateRate
import ns.TwoLevelConst

namespace CFLBound
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge RatModel LowAssemble TwoLevel LowCFL StateRate TwoLevelConst

theorem cfl_bound {R : Type} (K : CRing R) (O : OrdR K) (h10 : K.one ≠ K.zero)
    (a : Nat → Nat → R) (h rho : R) (m N T : Nat) (hh : O.nn h)
    (h4 : ∀ n, Le K O.toCone (K.add (K.add (K.mul h (K.mul (castN K 3) (P4 K (n + 1)))) (K.mul h (K.mul (castN K 3) (P4 K (n + 1)))))
      (K.add (K.mul h (K.mul (castN K 3) (P4 K (n + 1)))) (K.mul h (K.mul (castN K 3) (P4 K (n + 1)))))) K.one)
    (st : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.add (K.neg (K.mul (K.mul h (K.mul (castN K 3) (P4 K (n + 1)))) (K.add (a (t + 1) (n + 1)) (a t (n + 1)))))
        (K.mul h (dyN K (P2 K) (a t) n)))
    (h0 : ∀ t, a t 0 = K.zero) (hN : ∀ t i, N + 1 ≤ i → a t i = K.zero)
    (hE : ∀ t, Le K O.toCone (sumN K (fun n => K.mul (a t (n + 1)) (a t (n + 1))) N) (K.mul (castN K m) (castN K m)))
    (hrest : ∀ t, Le K O.toCone
      (K.add (K.mul h (sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1))))
          (dyN K (P2 K) (a t) n))) N))
        (m2 K (sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (K.mul h (K.mul (castN K 3) (P4 K (n + 1))))
          (K.mul (K.mul h (dyN K (P2 K) (a t) n)) (K.mul h (dyN K (P2 K) (a t) n))))) N))) rho) :
    Le K O.toCone
      (K.add (K.add (c4 K (sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (a T (n + 1)) (a T (n + 1)))) N))
          (sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (K.mul h (K.mul (castN K 3) (P4 K (n + 1)))) (K.mul (a T (n + 1)) (a T (n + 1))))) N))
        (c6 K (sumN K (fun t => sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (K.mul h (K.mul (castN K 3) (P4 K (n + 1))))
          (K.mul (a (t + 1) (n + 1)) (a (t + 1) (n + 1))))) N) T)))
      (K.add (K.add (c4 K (sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (a 0 (n + 1)) (a 0 (n + 1)))) N))
          (sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (K.mul h (K.mul (castN K 3) (P4 K (n + 1)))) (K.mul (a 0 (n + 1)) (a 0 (n + 1))))) N))
        (c4 K (K.mul (castN K T) (K.add (K.mul (m2 K h)
          (sumN K (fun n => if n < m then K.mul (qq K (P4 K) (P2 K) n) (K.mul (K.mul (castN K m) (castN K m)) (castN K m)) else K.zero) N))
          rho)))) := by
  let B := sumN K (fun n => if n < m then K.mul (qq K (P4 K) (P2 K) n) (K.mul (K.mul (castN K m) (castN K m)) (castN K m)) else K.zero) N
  have hx : ∀ n, O.nn (K.mul h (K.mul (castN K 3) (P4 K (n + 1)))) := fun n =>
    O.nn_mul _ _ hh (O.nn_mul _ _ (nn_cast K O.toCone 3) (nn_pw K O.toCone _ (nn_cast K O.toCone 4) (n + 1)))
  have hw : ∀ n, O.nn (P4 K (n + 1)) := fun n => nn_pw K O.toCone _ (nn_cast K O.toCone 4) (n + 1)
  refine two_level_const K O.toCone
    (fun t => sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (a t (n + 1)) (a t (n + 1)))) N)
    (fun t => sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (K.mul h (K.mul (castN K 3) (P4 K (n + 1)))) (K.mul (a t (n + 1)) (a t (n + 1))))) N)
    (fun t => K.add (K.add (K.mul (m2 K h) B)
      (K.mul h (sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))) (dyN K (P2 K) (a t) n))) N)))
      (m2 K (sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (K.mul h (K.mul (castN K 3) (P4 K (n + 1))))
        (K.mul (K.mul h (dyN K (P2 K) (a t) n)) (K.mul h (dyN K (P2 K) (a t) n))))) N)))
    (K.add (K.mul (m2 K h) B) rho) ?_ ?_ T
  · intro t
    exact step_low K O h10 (fun n => P4 K (n + 1)) (fun n => P4 K (n + 1)) (fun n => a t (n + 1)) (fun n => a (t + 1) (n + 1))
      (fun n => dyN K (P2 K) (a t) n) h (castN K 3) B N hh hw hx h4 (st t)
      (state_rate K O (a t) m N (h0 t) (hN t) (hE t))
  · intro t
    have e : K.add (K.add (K.mul (m2 K h) B)
        (K.mul h (sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))) (dyN K (P2 K) (a t) n))) N)))
        (m2 K (sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (K.mul h (K.mul (castN K 3) (P4 K (n + 1))))
          (K.mul (K.mul h (dyN K (P2 K) (a t) n)) (K.mul h (dyN K (P2 K) (a t) n))))) N))
        = K.add (K.mul (m2 K h) B) (K.add
          (K.mul h (sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))) (dyN K (P2 K) (a t) n))) N))
          (m2 K (sumN K (fun n => K.mul (P4 K (n + 1)) (K.mul (K.mul h (K.mul (castN K 3) (P4 K (n + 1))))
            (K.mul (K.mul h (dyN K (P2 K) (a t) n)) (K.mul h (dyN K (P2 K) (a t) n))))) N))) := by lib_ring
    rw [e]
    exact le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) (hrest t)

end CFLBound

#print axioms CFLBound.cfl_bound
