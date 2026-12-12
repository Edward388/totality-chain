/-
  ns/DyadicModelTail.lean — T37 cycle 712 (goal G425): tightness — the L² energy beyond shell M is ≤ C/4^M,
  uniformly in the truncation and in t ≤ T.

  Lean 4 core plus ns/DyadicModelMode. For the model w_n = k_n = 4ⁿ, c_n = 2ⁿ, ν = 3 over ℤ:
    pow_mono    M ≤ n ⇒ 2^M ≤ 2^n
    p4_mono     M ≤ n ⇒ 4^M ≤ 4^n                                    (in the cone order of ℤ)
    tail_le     4^M · Σ_{j<N, M ≤ j+1} a(j+1)² ≤ E_w(a)
    tail_decay  4^M · Σ_{j<N, M ≤ j+1} a_t(j+1)² ≤ W + T·h·F·A·8^A   (t ≤ T, every N)
  The uniform tail bound is the compactness (tightness) input for N → ∞.
-/
import ns.DyadicModelMode

namespace DyadicModelTail
open DetChain NSChain DyadicSmallGlobal LibInt LibRing IntOrd DyadicHs DyadicCN DyadicLarge DyadicLargeCN
  DyadicLargeEnergy DyadicLargeData DyadicModelZ DyadicModelB DyadicModelT DyadicModelU DyadicModelMode

theorem pow_mono (M : Nat) : ∀ d, 2 ^ M ≤ 2 ^ (M + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    show 2 ^ M ≤ 2 ^ (M + d) * 2
    have e : 2 ^ (M + d) * 2 = 2 ^ (M + d) + 2 ^ (M + d) := by lib_nat
    rw [e]
    exact Nat.le_trans (pow_mono M d) (Nat.le_add_right _ _)

theorem p2_mono (M n : Nat) (h : M ≤ n) : Le intR intCone (P2 M) (P2 n) := by
  cases le_dest h with
  | intro d hd =>
    rw [p2_nat, p2_nat, ← hd]
    exact ofNat_le (pow_mono M d)

theorem p4_mono (M n : Nat) (h : M ≤ n) : Le intR intCone (P4 M) (P4 n) := by
  rw [p4_sq, p4_sq]
  exact le_trans' intR intCone _ _ _ (le_mul_nn intR intCone (P2 M) _ _ (nn_p2 M) (p2_mono M n h))
    (le_mul_r _ _ _ (nn_p2 n) (p2_mono M n h))

def tl (M : Nat) (b : Nat → Int) (j : Nat) : Int :=
  match Nat.ble M (j + 1) with
  | true => intR.mul (b (j + 1)) (b (j + 1))
  | false => 0

theorem term (M : Nat) (b : Nat → Int) (j : Nat) :
    Le intR intCone (intR.mul (P4 M) (tl M b j)) (intR.mul (w (j + 1)) (intR.mul (b (j + 1)) (b (j + 1)))) := by
  unfold tl
  cases e : Nat.ble M (j + 1) with
  | true =>
    have hm := Nat.le_of_ble_eq_true e
    show Le intR intCone (P4 M * intR.mul (b (j + 1)) (b (j + 1))) (P4 (j + 1) * intR.mul (b (j + 1)) (b (j + 1)))
    exact le_mul_r _ _ _ (nn_sq' _) (p4_mono M (j + 1) hm)
  | false =>
    have hx : NN (intR.mul (w (j + 1)) (intR.mul (b (j + 1)) (b (j + 1)))) :=
      intCone.nn_mul _ _ (nn_p4 (j + 1)) (nn_sq' _)
    refine ⟨_, hx, ?_⟩
    show P4 M * 0 + intR.mul (w (j + 1)) (intR.mul (b (j + 1)) (b (j + 1)))
      = intR.mul (w (j + 1)) (intR.mul (b (j + 1)) (b (j + 1)))
    generalize intR.mul (w (j + 1)) (intR.mul (b (j + 1)) (b (j + 1))) = z
    lib_int

theorem tail_le (M N : Nat) (b : Nat → Int) :
    Le intR intCone (intR.mul (P4 M) (sumN intR (tl M b) N)) (Ew intR w b N) := by
  rw [← sumN_mul_left]
  exact sum_le intR intCone _ _ (term M b) N

theorem tail_decay (a : Nat → Nat → Int) (h W F : Int) (m N T M : Nat) (hh : NN h)
    (h0 : ∀ t, a t 0 = 0) (hz : ∀ t n, N + 1 ≤ n → a t n = 0)
    (step : ∀ t n, intR.add (a (t + 1) (n + 1)) (intR.neg (a t (n + 1)))
      = intR.mul h (intR.add (intR.neg (intR.mul 3 (intR.mul (k (n + 1)) (intR.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN intR c (fun i => intR.add (a (t + 1) i) (a t i)) n)))
    (hW : Le intR intCone (Ew intR w (a 0) N) W)
    (hF : Le intR intCone (four intR (E0 intR a N)) F)
    (hFA : Le intR intCone F (intR.mul (Int.ofNat m) (Int.ofNat m)))
    (t : Nat) (ht : t ≤ T) :
    Le intR intCone (intR.mul (P4 M) (sumN intR (tl M (a t)) N))
      (intR.add W (Int.ofNat T * (h * ((F * Int.ofNat m) * P8 m)))) :=
  le_trans' intR intCone _ _ _ (tail_le M N (a t)) (model_uniform a h W F m N T hh h0 hz step hW hF hFA t ht)

end DyadicModelTail

#print axioms DyadicModelTail.pow_mono
#print axioms DyadicModelTail.p2_mono
#print axioms DyadicModelTail.p4_mono
#print axioms DyadicModelTail.term
#print axioms DyadicModelTail.tail_le
#print axioms DyadicModelTail.tail_decay
