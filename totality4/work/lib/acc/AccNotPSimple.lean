/-
  lib/acc/AccNotPSimple.lean — T46 shared library, P vs NP cell 5' (round 1615): Grolmusz–Tardos Lemma 3.6 (SIAM J.
  Comput. 29 (2000), p. 1215). For a prime p = k + 1 the (p^j)-th finite difference of any F : Nat → Int is
  F c − F (c + p^j) modulo p (delta_ppow: Delta^(p^j) = (Delta^(p^(j-1)))^p by sym_split, and each factor is
  I − S^(p^(j-1)) modulo p, so the product is the step-(p^(j-1)) difference of order p, AccDeltaP.symH_p). Hence
  (not_psimple) if a symmetric function f y = F (weight y) on p^j variables is congruent modulo p to a sum of
  functions each missing one coordinate, then F 0 ≡ F (p^j) (mod p); a symmetric Boolean function with
  f(0) ≠ f(p^j) is not p-simple.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDeltaP

namespace LibAccNotPSimple
open LibAccPSimple LibAccPSimSym LibAccDeltaP

/-- Delta^(h n) is the order-n difference with step h, modulo p, once Delta^h is I − S^h modulo p. -/
theorem stack (p : Int) (h : Nat)
    (HJ : ∀ (F : Nat → Int) (c : Nat), ∃ K : Int, symS F c h = F c - F (c + h) + p * K) :
    ∀ (n : Nat) (F : Nat → Int) (c : Nat), ∃ K : Int, symS F c (h * n) = symH F h c n + p * K
  | 0, F, c => ⟨0, by show F c = F c + p * 0; lib_int⟩
  | n + 1, F, c => by
    have e : h * (n + 1) = h * n + h := Nat.mul_succ h n
    rw [e, sym_split F h (h * n) c]
    obtain ⟨K0, h0⟩ := HJ (fun i => symS F i (h * n)) c
    rw [h0]
    obtain ⟨K1, h1⟩ := stack p h HJ n F c
    obtain ⟨K2, h2⟩ := stack p h HJ n F (c + h)
    refine ⟨K0 + K1 - K2, ?_⟩
    show symS F c (h * n) - symS F (c + h) (h * n) + p * K0 = symH F h c n - symH F h (c + h) n + p * (K0 + K1 - K2)
    rw [h1, h2]
    generalize symH F h c n = a
    generalize symH F h (c + h) n = b
    lib_int

/-- **Delta^(p^j) ≡ I − S^(p^j) (mod p) for a prime p = k + 1.** -/
theorem delta_ppow (k : Nat) (hp : LibZp.Prime1 k) :
    ∀ (j : Nat) (F : Nat → Int) (c : Nat), ∃ K : Int, symS F c ((k + 1) ^ j) = F c - F (c + (k + 1) ^ j) + ((k + 1 : Nat) : Int) * K
  | 0, F, c => ⟨0, by show F c - F (c + 1) = F c - F (c + 1) + ((k + 1 : Nat) : Int) * 0; lib_int⟩
  | j + 1, F, c => by
    obtain ⟨K1, h1⟩ := stack ((k + 1 : Nat) : Int) ((k + 1) ^ j) (delta_ppow k hp j) (k + 1) F c
    obtain ⟨K2, h2⟩ := symH_p F ((k + 1) ^ j) c k hp
    have e : (k + 1) ^ (j + 1) = (k + 1) ^ j * (k + 1) := Nat.pow_succ _ _
    have e2 : (k + 1) * (k + 1) ^ j = (k + 1) ^ j * (k + 1) := Nat.mul_comm _ _
    refine ⟨K2 + K1, ?_⟩
    rw [e, h1, h2, ← e2]
    generalize F c = a
    generalize F (c + (k + 1) * (k + 1) ^ j) = b
    generalize ((k + 1 : Nat) : Int) = P
    lib_int

/-- **Grolmusz–Tardos Lemma 3.6.** A symmetric function f y = F (weight y) on n = p^j variables that is congruent
  modulo p (p = k + 1 prime) to a sum of S functions, each missing one of the n coordinates, has F 0 ≡ F n (mod p). -/
theorem not_psimple (k : Nat) (hp : LibZp.Prime1 k) (j S : Nat) (G : Nat → List Bool → Int) (I : Nat → Nat)
    (hG : ∀ i, i < S → I i < (k + 1) ^ j ∧ Indep (I i) (G i)) (F : Nat → Int) (kk : List Bool → Int)
    (hf : ∀ y, F (wt y) = sumF G S y + ((k + 1 : Nat) : Int) * kk y) :
    ∃ K : Int, F 0 - F ((k + 1) ^ j) = ((k + 1 : Nat) : Int) * K := by
  have h1 := alt_psimple ((k + 1 : Nat) : Int) ((k + 1) ^ j) S G I hG (fun y => F (wt y)) kk hf
  rw [alt_congr ((k + 1) ^ j) (fun y => F (wt y)) (fun y => F (0 + wt y)) (fun y => by rw [Nat.zero_add]),
    alt_sym F ((k + 1) ^ j) 0] at h1
  obtain ⟨K, hK⟩ := delta_ppow k hp j F 0
  rw [hK, Nat.zero_add] at h1
  refine ⟨altS kk ((k + 1) ^ j) - K, ?_⟩
  generalize F 0 = a at h1 ⊢
  generalize F ((k + 1) ^ j) = b at h1 ⊢
  generalize ((k + 1 : Nat) : Int) = P at h1 ⊢
  generalize altS kk ((k + 1) ^ j) = A at h1 ⊢
  calc a - b = (a - b + P * K) - P * K := by lib_int
    _ = P * A - P * K := by rw [h1]
    _ = P * (A - K) := by lib_int

end LibAccNotPSimple

#print axioms LibAccNotPSimple.stack
#print axioms LibAccNotPSimple.delta_ppow
#print axioms LibAccNotPSimple.not_psimple
