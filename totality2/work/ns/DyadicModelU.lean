/-
  ns/DyadicModelU.lean — T37 cycle 706 (goal G419): the horizon bound of DyadicModelT uniform in the truncation.

  Lean 4 core plus ns/DyadicModelT. For the model w_n = k_n = 4ⁿ, c_n = 2ⁿ, ν = 3 over ℤ:
    le_mul_r       x ≤ y, c ≥ 0  ⇒  x·c ≤ y·c
    model_uniform  E_w(a_0) ≤ W, 4E₀ ≤ F ≤ A²  ⇒  E_w(a_t) ≤ W + T·h·F·A·8^A   for every t ≤ T,
  with W, F, A, T independent of the truncation N: the a priori bound needed to pass N → ∞.
-/
import ns.DyadicModelT

namespace DyadicModelU
open DetChain NSChain DyadicSmallGlobal LibInt LibRing IntOrd DyadicHs DyadicCN DyadicLarge DyadicLargeCN
  DyadicLargeEnergy DyadicLargeData DyadicModelZ DyadicModelB DyadicModelT

theorem le_mul_r (c x y : Int) (hc : NN c) (h : Le intR intCone x y) :
    Le intR intCone (x * c) (y * c) := by
  cases h with
  | intro d h =>
    refine ⟨d * c, intCone.nn_mul _ _ h.1 hc, ?_⟩
    rw [← h.2]
    show x * c + d * c = (x + d) * c
    lib_int

theorem model_uniform (a : Nat → Nat → Int) (h W F : Int) (m N T : Nat) (hh : NN h)
    (h0 : ∀ t, a t 0 = 0) (hz : ∀ t n, N + 1 ≤ n → a t n = 0)
    (step : ∀ t n, intR.add (a (t + 1) (n + 1)) (intR.neg (a t (n + 1)))
      = intR.mul h (intR.add (intR.neg (intR.mul 3 (intR.mul (k (n + 1)) (intR.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN intR c (fun i => intR.add (a (t + 1) i) (a t i)) n)))
    (hW : Le intR intCone (Ew intR w (a 0) N) W)
    (hF : Le intR intCone (four intR (E0 intR a N)) F)
    (hFA : Le intR intCone F (intR.mul (Int.ofNat m) (Int.ofNat m))) :
    ∀ t, t ≤ T → Le intR intCone (Ew intR w (a t) N)
      (intR.add W (Int.ofNat T * (h * ((F * Int.ofNat m) * P8 m)))) := by
  intro t ht
  have hA2 := le_trans' intR intCone _ _ _ hF hFA
  have hb := model_horizon a h m N T hh h0 hz step hA2 t ht
  have hT : NN (Int.ofNat T) := ⟨T, rfl⟩
  have hX : Le intR intCone ((four intR (E0 intR a N) * Int.ofNat m) * P8 m) ((F * Int.ofNat m) * P8 m) :=
    le_mul_r _ _ _ (nn_p8 m) (le_mul_r _ _ _ ⟨m, rfl⟩ hF)
  have hY := le_mul_nn intR intCone (Int.ofNat T) _ _ hT (le_mul_nn intR intCone h _ _ hh hX)
  exact le_trans' intR intCone _ _ _ hb (le_add' intR intCone _ _ _ _ hW hY)

end DyadicModelU

#print axioms DyadicModelU.le_mul_r
#print axioms DyadicModelU.model_uniform
