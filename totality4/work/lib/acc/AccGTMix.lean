/-
  lib/acc/AccGTMix.lean — T46 shared library, P vs NP cell 5' (round 1620): the algebraic core of a deterministic
  form of Grolmusz–Tardos Theorem 3.7 (SIAM J. Comput. 29 (2000), p. 1215). Keep one merged class of m variables
  (coordinate 0, read as m · z_0) and s single variables: mixF F m (z_0 :: y) = F(m · z_0 + weight y). Its signed sum is
  a difference of two s-th finite differences (alt_mix). If it is a mod-p sum of functions that all miss coordinate 0
  (or any coordinate), then for s = p^j: F 0 − F s − F m + F (m + s) ≡ 0 (mod p) (mix_psimple, by
  AccNotPSimple.delta_ppow). For F the AND on m + s variables this is 1 ≢ 0, so AND has no such representation
  (and_not_mix).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNotPSimple
import lib.acc.AccGTForms

namespace LibAccGTMix
open LibAccPSimple LibAccPSimSym LibAccDeltaP LibAccNotPSimple

/-- the merged class (first coordinate, weight m) and single variables. -/
def mixF (F : Nat → Int) (m : Nat) : List Bool → Int
  | [] => F 0
  | b :: y => F (cond b m 0 + wt y)

/-- **the signed sum of mixF is the difference of two s-th finite differences.** -/
theorem alt_mix (F : Nat → Int) (m s : Nat) : altS (mixF F m) (s + 1) = symS F 0 s - symS F m s := by
  show altS (fun y => F (0 + wt y)) s - altS (fun y => F (m + wt y)) s = symS F 0 s - symS F m s
  rw [alt_sym F s 0, alt_sym F s m]

/-- **a p-simple mixF with s = p^j single variables: F 0 − F s − F m + F (m + s) ≡ 0 (mod p).** -/
theorem mix_psimple (k : Nat) (hp : LibZp.Prime1 k) (j m S : Nat) (G : Nat → List Bool → Int) (I : Nat → Nat)
    (hG : ∀ i, i < S → I i < (k + 1) ^ j + 1 ∧ Indep (I i) (G i)) (F : Nat → Int) (kk : List Bool → Int)
    (hf : ∀ y, mixF F m y = sumF G S y + ((k + 1 : Nat) : Int) * kk y) :
    ∃ K : Int, F 0 - F ((k + 1) ^ j) - F m + F (m + (k + 1) ^ j) = ((k + 1 : Nat) : Int) * K := by
  have h1 := alt_psimple ((k + 1 : Nat) : Int) ((k + 1) ^ j + 1) S G I hG (mixF F m) kk hf
  rw [alt_mix F m ((k + 1) ^ j)] at h1
  obtain ⟨K1, e1⟩ := delta_ppow k hp j F 0
  obtain ⟨K2, e2⟩ := delta_ppow k hp j F m
  rw [e1, e2, Nat.zero_add] at h1
  refine ⟨altS kk ((k + 1) ^ j + 1) - K1 + K2, ?_⟩
  generalize F 0 = a at h1 ⊢
  generalize F ((k + 1) ^ j) = b at h1 ⊢
  generalize F m = c at h1 ⊢
  generalize F (m + (k + 1) ^ j) = d at h1 ⊢
  generalize ((k + 1 : Nat) : Int) = P at h1 ⊢
  generalize altS kk ((k + 1) ^ j + 1) = A at h1 ⊢
  calc a - b - c + d = (a - b + P * K1 - (c - d + P * K2)) - P * K1 + P * K2 := by lib_int
    _ = P * A - P * K1 + P * K2 := by rw [h1]
    _ = P * (A - K1 + K2) := by lib_int

/-- 1 is not a multiple of k + 1 when k > 0. -/
theorem one_not_mul (k : Nat) (hk : 0 < k) : ∀ K : Int, (1 : Int) ≠ ((k + 1 : Nat) : Int) * K
  | Int.ofNat 0, h => by
    have h' : (1 : Int) = Int.ofNat ((k + 1) * 0) := h
    rw [Nat.mul_zero] at h'
    exact Int.noConfusion h' (fun e => Nat.noConfusion e)
  | Int.ofNat (n + 1), h => by
    have h' : (1 : Int) = Int.ofNat ((k + 1) * (n + 1)) := h
    have e := Int.ofNat.inj h'
    have e2 : (k + 1) * (n + 1) = k + 1 + (k + 1) * n := by
      generalize (k + 1) = q
      rw [Nat.mul_succ, Nat.add_comm]
    rw [e2] at e
    have h2 : 2 ≤ k + 1 + (k + 1) * n := Nat.le_trans (Nat.succ_le_succ hk) (Nat.le_add_right _ _)
    rw [← e] at h2
    exact absurd h2 (by decide)
  | Int.negSucc n, h => by
    have h' : (1 : Int) = Int.negOfNat ((k + 1) * (n + 1)) := h
    have e2 : (k + 1) * (n + 1) = Nat.succ ((k + 1) * n + k) := by
      rw [Nat.mul_succ]; rfl
    rw [e2] at h'
    exact Int.noConfusion h'

/-- the AND of m + s variables, as a function of the weight. -/
def andF (n : Nat) (w : Nat) : Int := cond (Nat.beq w n) 1 0

theorem andF_ne {n w : Nat} (h : w ≠ n) : andF n w = 0 := by
  unfold andF
  cases hb : Nat.beq w n with
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
  | false => rfl

theorem andF_self (n : Nat) : andF n n = 1 := by
  show cond (Nat.beq n n) 1 0 = 1
  rw [LibMod.beq_self n]
  rfl

/-- **AND on m + p^j variables (m ≥ 1, p = k + 1 prime, k > 0) is not a mod-p sum of functions of the merged form
  that each miss a coordinate.** -/
theorem and_not_mix (k : Nat) (hp : LibZp.Prime1 k) (hk : 0 < k) (j m S : Nat) (hm : 0 < m)
    (G : Nat → List Bool → Int) (I : Nat → Nat) (hG : ∀ i, i < S → I i < (k + 1) ^ j + 1 ∧ Indep (I i) (G i))
    (kk : List Bool → Int)
    (hf : ∀ y, mixF (andF (m + (k + 1) ^ j)) m y = sumF G S y + ((k + 1 : Nat) : Int) * kk y) : False := by
  obtain ⟨K, hK⟩ := mix_psimple k hp j m S G I hG (andF (m + (k + 1) ^ j)) kk hf
  have hs : 0 < (k + 1) ^ j := LibAccGTForms.pow_pos' (k + 1) (Nat.succ_pos k) j
  have n0 : (0 : Nat) ≠ m + (k + 1) ^ j := Nat.ne_of_lt (Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _))
  have n1 : (k + 1) ^ j ≠ m + (k + 1) ^ j := by
    intro e
    have e' : (k + 1) ^ j + 0 = (k + 1) ^ j + m := e.trans (Nat.add_comm m _)
    exact absurd (LibAccGTForms.cancel_l _ 0 m e').symm (Nat.ne_of_gt hm)
  have n2 : m ≠ m + (k + 1) ^ j := by
    intro e
    have e' : m + 0 = m + (k + 1) ^ j := e
    exact absurd (LibAccGTForms.cancel_l m 0 _ e').symm (Nat.ne_of_gt hs)
  rw [andF_ne n0, andF_ne n1, andF_ne n2, andF_self] at hK
  have h1 : (1 : Int) = ((k + 1 : Nat) : Int) * K := by
    have e : (0 : Int) - 0 - 0 + 1 = 1 := rfl
    rw [← e]; exact hK
  exact one_not_mul k hk K h1

end LibAccGTMix

#print axioms LibAccGTMix.alt_mix
#print axioms LibAccGTMix.mix_psimple
#print axioms LibAccGTMix.one_not_mul
#print axioms LibAccGTMix.andF_ne
#print axioms LibAccGTMix.andF_self
#print axioms LibAccGTMix.and_not_mix
