/-
  ns/DyadicModelMode.lean — T37 cycle 709 (goal G422): mode-by-mode decay from the uniform bound of DyadicModelU.

  Lean 4 core plus ns/DyadicModelU. For any ordered ring with cone P:
    term_le     f ≥ 0 termwise, n < N  ⇒  f n ≤ Σ_{j<N} f j
  and for the model w_n = k_n = 4ⁿ, c_n = 2ⁿ, ν = 3 over ℤ:
    mode_decay  E_w(a_0) ≤ W, 4E₀ ≤ F ≤ A², n < N, t ≤ T  ⇒  4^{n+1}·a_t(n+1)² ≤ W + T·h·F·A·8^A,
  one constant for every mode, every time up to T and every truncation: the shell amplitudes decay like 2^{-n}.
-/
import ns.DyadicModelU

namespace DyadicModelMode
open DetChain NSChain DyadicSmallGlobal LibInt LibRing IntOrd DyadicHs DyadicCN DyadicLarge DyadicLargeCN
  DyadicLargeEnergy DyadicLargeData DyadicModelZ DyadicModelB DyadicModelT DyadicModelU

section Ring
variable {R : Type} (K : CRing R)

theorem term_le (P : Cone K) (f : Nat → R) (hf : ∀ n, P.nn (f n)) (n : Nat) :
    ∀ N, n < N → Le K P (f n) (sumN K f N)
  | 0, h => absurd h (Nat.not_lt_zero n)
  | N + 1, h => by
    cases Nat.lt_or_ge n N with
    | inl l =>
      exact le_trans' K P _ _ _ (term_le P f hf n N l) (le_of_nn_add K P _ _ (hf N))
    | inr g =>
      have e : n = N := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [e]
      exact le_zero_add K P _ _ (sumN_nn K P f hf N)

end Ring

theorem mode_decay (a : Nat → Nat → Int) (h W F : Int) (m N T : Nat) (hh : NN h)
    (h0 : ∀ t, a t 0 = 0) (hz : ∀ t n, N + 1 ≤ n → a t n = 0)
    (step : ∀ t n, intR.add (a (t + 1) (n + 1)) (intR.neg (a t (n + 1)))
      = intR.mul h (intR.add (intR.neg (intR.mul 3 (intR.mul (k (n + 1)) (intR.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN intR c (fun i => intR.add (a (t + 1) i) (a t i)) n)))
    (hW : Le intR intCone (Ew intR w (a 0) N) W)
    (hF : Le intR intCone (four intR (E0 intR a N)) F)
    (hFA : Le intR intCone F (intR.mul (Int.ofNat m) (Int.ofNat m)))
    (n t : Nat) (hn : n < N) (ht : t ≤ T) :
    Le intR intCone (intR.mul (w (n + 1)) (intR.mul (a t (n + 1)) (a t (n + 1))))
      (intR.add W (Int.ofNat T * (h * ((F * Int.ofNat m) * P8 m)))) :=
  le_trans' intR intCone _ _ _
    (term_le intR intCone (fun j => intR.mul (w (j + 1)) (intR.mul (a t (j + 1)) (a t (j + 1))))
      (fun j => intCone.nn_mul _ _ (nn_p4 (j + 1)) (nn_sq' _)) n N hn)
    (model_uniform a h W F m N T hh h0 hz step hW hF hFA t ht)

end DyadicModelMode

#print axioms DyadicModelMode.term_le
#print axioms DyadicModelMode.mode_decay
