/-
  ns/DyadicModelT.lean — T37 cycle 703 (goal G416): the explicit bound of DyadicModelB as a closed form
  and on a time horizon.

  Lean 4 core plus ns/DyadicModelB. For the model w_n = k_n = 4ⁿ, c_n = 2ⁿ, ν = 3 over ℤ with X = 4E₀·A·8^A,
    sumN_const     Σ_{j<t} Y = t·Y
    model_linear   E_w(a_t) ≤ E_w(a_0) + t·(h·X)
    model_horizon  t ≤ T  →  E_w(a_t) ≤ E_w(a_0) + T·(h·X)   (one bound for every t ≤ T and every truncation N).
-/
import ns.DyadicModelB

namespace DyadicModelT
open DetChain NSChain DyadicSmallGlobal LibInt LibRing IntOrd DyadicHs DyadicCN DyadicLarge DyadicLargeCN
  DyadicLargeEnergy DyadicLargeData DyadicModelZ DyadicModelB

theorem sumN_const (Y : Int) : ∀ t, sumN intR (fun _ => Y) t = Int.ofNat t * Y
  | 0 => by show (0 : Int) = 0 * Y; lib_int
  | t + 1 => by
    show intR.add (sumN intR (fun _ => Y) t) Y = (Int.ofNat t + 1) * Y
    rw [sumN_const Y t]; show Int.ofNat t * Y + Y = (Int.ofNat t + 1) * Y; lib_int

theorem nat_mul_le (Y : Int) (hY : NN Y) (t T : Nat) (h : t ≤ T) :
    Le intR intCone (Int.ofNat t * Y) (Int.ofNat T * Y) := by
  cases le_dest h with
  | intro d hd =>
    refine ⟨Int.ofNat d * Y, intCone.nn_mul _ _ ⟨d, rfl⟩ hY, ?_⟩
    rw [← hd]
    show Int.ofNat t * Y + Int.ofNat d * Y = (Int.ofNat t + Int.ofNat d) * Y
    lib_int

theorem nn_X (a : Nat → Nat → Int) (m N : Nat) :
    NN ((four intR (E0 intR a N) * Int.ofNat m) * P8 m) := by
  have e0 : NN (E0 intR a N) := sq_sum_nonneg intR intCone (fun n => a 0 (n + 1)) N
  have hE : NN (four intR (E0 intR a N)) :=
    intCone.nn_add _ _ (intCone.nn_add _ _ e0 e0) (intCone.nn_add _ _ e0 e0)
  exact intCone.nn_mul _ _ (intCone.nn_mul _ _ hE ⟨m, rfl⟩) (nn_p8 m)

theorem model_linear (a : Nat → Nat → Int) (h : Int) (m N : Nat) (hh : NN h)
    (h0 : ∀ t, a t 0 = 0) (hz : ∀ t n, N + 1 ≤ n → a t n = 0)
    (step : ∀ t n, intR.add (a (t + 1) (n + 1)) (intR.neg (a t (n + 1)))
      = intR.mul h (intR.add (intR.neg (intR.mul 3 (intR.mul (k (n + 1)) (intR.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN intR c (fun i => intR.add (a (t + 1) i) (a t i)) n)))
    (hA2 : Le intR intCone (four intR (E0 intR a N)) (intR.mul (Int.ofNat m) (Int.ofNat m))) :
    ∀ t, Le intR intCone (Ew intR w (a t) N)
      (intR.add (Ew intR w (a 0) N) (Int.ofNat t * (h * ((four intR (E0 intR a N) * Int.ofNat m) * P8 m)))) := by
  intro t
  have hb := model_explicit a h m N hh h0 hz step hA2 t
  rw [sumN_const] at hb
  exact hb

theorem model_horizon (a : Nat → Nat → Int) (h : Int) (m N T : Nat) (hh : NN h)
    (h0 : ∀ t, a t 0 = 0) (hz : ∀ t n, N + 1 ≤ n → a t n = 0)
    (step : ∀ t n, intR.add (a (t + 1) (n + 1)) (intR.neg (a t (n + 1)))
      = intR.mul h (intR.add (intR.neg (intR.mul 3 (intR.mul (k (n + 1)) (intR.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN intR c (fun i => intR.add (a (t + 1) i) (a t i)) n)))
    (hA2 : Le intR intCone (four intR (E0 intR a N)) (intR.mul (Int.ofNat m) (Int.ofNat m))) :
    ∀ t, t ≤ T → Le intR intCone (Ew intR w (a t) N)
      (intR.add (Ew intR w (a 0) N) (Int.ofNat T * (h * ((four intR (E0 intR a N) * Int.ofNat m) * P8 m)))) := by
  intro t ht
  exact le_trans' intR intCone _ _ _ (model_linear a h m N hh h0 hz step hA2 t)
    (le_add' intR intCone _ _ _ _ (le_refl' intR intCone _)
      (nat_mul_le _ (intCone.nn_mul _ _ hh (nn_X a m N)) t T ht))

end DyadicModelT

#print axioms DyadicModelT.sumN_const
#print axioms DyadicModelT.nat_mul_le
#print axioms DyadicModelT.nn_X
#print axioms DyadicModelT.model_linear
#print axioms DyadicModelT.model_horizon
