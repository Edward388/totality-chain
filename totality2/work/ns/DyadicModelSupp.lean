/-
  ns/DyadicModelSupp.lean — T37 cycle 715 (goal G428): in the integer model the solution lives on finitely many
  shells, the same for every time t ≤ T and every truncation N.

  Lean 4 core plus ns/DyadicModelMode. For the model w_n = k_n = 4ⁿ, c_n = 2ⁿ, ν = 3 over ℤ:
    one_le_sq   a ≠ 0  ⇒  1 ≤ a²
    no_le_pred  ¬ (C + 1 ≤ C)
    contra, zero_of   4ⁿ·a² ≤ C < 4ⁿ  ⇒  a = 0
    support     C = W + T·h·F·A·8^A, C < 4^{n+1}, n < N, t ≤ T  ⇒  a_t(n+1) = 0
  Integrality turns the uniform weighted bound into a uniform cutoff: no energy reaches shells with 4ⁿ > C.
-/
import ns.DyadicModelMode

namespace DyadicModelSupp
open DetChain NSChain DyadicSmallGlobal LibInt LibRing IntOrd DyadicHs DyadicCN DyadicLarge DyadicLargeCN
  DyadicLargeEnergy DyadicLargeData DyadicModelZ DyadicModelB DyadicModelT DyadicModelU DyadicModelMode

theorem one_le_sq : ∀ a : Int, a ≠ 0 → Le intR intCone 1 (a * a)
  | Int.ofNat 0, h => absurd rfl h
  | Int.ofNat (k + 1), _ => by
    refine ⟨Int.ofNat (k * (k + 1) + k), ⟨_, rfl⟩, ?_⟩
    show Int.ofNat (1 + (k * (k + 1) + k)) = Int.ofNat ((k + 1) * (k + 1))
    have e : 1 + (k * (k + 1) + k) = (k + 1) * (k + 1) := by lib_nat
    rw [e]
  | Int.negSucc k, _ => by
    refine ⟨Int.ofNat (k * (k + 1) + k), ⟨_, rfl⟩, ?_⟩
    show Int.ofNat (1 + (k * (k + 1) + k)) = Int.ofNat ((k + 1) * (k + 1))
    have e : 1 + (k * (k + 1) + k) = (k + 1) * (k + 1) := by lib_nat
    rw [e]

theorem no_le_pred (C : Int) : ¬ Le intR intCone (C + 1) C := by
  intro h
  cases h with
  | intro d hd =>
    cases hd.1 with
    | intro n hn =>
      have e : d = -1 := by
        have h2 : C + 1 + d = C := hd.2
        have h3 : d = (C + 1 + d) + -(C + 1) := by lib_int
        rw [h3, h2]; lib_int
      rw [e] at hn
      exact Int.noConfusion hn

theorem contra (C x a : Int) (hx : NN x) (ha : a ≠ 0) (h1 : Le intR intCone (intR.mul x (intR.mul a a)) C)
    (h2 : Le intR intCone (C + 1) x) : False := by
  have l1 : Le intR intCone (intR.mul x 1) (intR.mul x (intR.mul a a)) :=
    le_mul_nn intR intCone x _ _ hx (one_le_sq a ha)
  have ex : intR.mul x 1 = x := by show x * 1 = x; lib_int
  rw [ex] at l1
  exact no_le_pred C (le_trans' intR intCone _ _ _ h2 (le_trans' intR intCone _ _ _ l1 h1))

theorem zero_of (C x : Int) (hx : NN x) : ∀ a : Int, Le intR intCone (intR.mul x (intR.mul a a)) C →
    Le intR intCone (C + 1) x → a = 0
  | Int.ofNat 0, _, _ => rfl
  | Int.ofNat (k + 1), h1, h2 => (contra C x _ hx (fun e => Nat.noConfusion (Int.ofNat.inj (e : Int.ofNat (k + 1) = Int.ofNat 0))) h1 h2).elim
  | Int.negSucc _, h1, h2 => (contra C x _ hx (fun e => Int.noConfusion e) h1 h2).elim

theorem support (a : Nat → Nat → Int) (h W F : Int) (m N T : Nat) (hh : NN h)
    (h0 : ∀ t, a t 0 = 0) (hz : ∀ t n, N + 1 ≤ n → a t n = 0)
    (step : ∀ t n, intR.add (a (t + 1) (n + 1)) (intR.neg (a t (n + 1)))
      = intR.mul h (intR.add (intR.neg (intR.mul 3 (intR.mul (k (n + 1)) (intR.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN intR c (fun i => intR.add (a (t + 1) i) (a t i)) n)))
    (hW : Le intR intCone (Ew intR w (a 0) N) W)
    (hF : Le intR intCone (four intR (E0 intR a N)) F)
    (hFA : Le intR intCone F (intR.mul (Int.ofNat m) (Int.ofNat m)))
    (n t : Nat) (hn : n < N) (ht : t ≤ T)
    (hc : Le intR intCone (intR.add W (Int.ofNat T * (h * ((F * Int.ofNat m) * P8 m))) + 1) (P4 (n + 1))) :
    a t (n + 1) = 0 :=
  zero_of _ _ (nn_p4 (n + 1)) _ (mode_decay a h W F m N T hh h0 hz step hW hF hFA n t hn ht) hc

end DyadicModelSupp

#print axioms DyadicModelSupp.one_le_sq
#print axioms DyadicModelSupp.no_le_pred
#print axioms DyadicModelSupp.contra
#print axioms DyadicModelSupp.zero_of
#print axioms DyadicModelSupp.support
