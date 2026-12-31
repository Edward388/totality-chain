/-
  lib/acc/AccFq.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, short seeds of window 5, step 1): finite
  fields of order p^(p^k) for every k, as an Artin–Schreier tower over any finite-field data F (LibASStep.as_step
  applied k times; no irreducibility argument needed).
    fq_tower    FFData F  ⇒  ∀ k, ∃ T, ∃ G : FFData T, G.p1 = F.p1 ∧ |G| = |F|^(p^k)   (|·| = usz + 1, p = p1 + 1)
    kq, kq_big, kq_small     the least k with N ≤ p^(p^k), and then p^(p^k) ≤ p · (N + 1)^p (p ≥ 2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB3Base
import lib.MixTower

namespace LibAccFq
open LibKumUnits LibKumTower LibKumTowerList LibAccToLCGL

/-- **The Artin–Schreier tower.** -/
theorem fq_tower {R : Type} (F : FFData R) : ∀ k : Nat, ∃ T : Type, ∃ G : FFData T,
    G.p1 = F.p1 ∧ usz G + 1 = (usz F + 1) ^ ((F.p1 + 1) ^ k)
  | 0 => ⟨R, F, rfl, by show usz F + 1 = (usz F + 1) ^ 1; exact (LibMixTower.pow_one' _).symm⟩
  | k + 1 => by
    obtain ⟨T, G, hp, hG⟩ := fq_tower F k
    obtain ⟨H, hp', hH⟩ := LibASStep.as_step G
    refine ⟨_, H, hp'.trans hp, ?_⟩
    show (erase H.dec H.K.zero H.els).length + 1 = _
    rw [hH]
    show (usz G + 1) ^ (G.p1 + 1) = _
    rw [hG, hp, pow_pow]
    rfl

/-- search for the least k ≥ k0 with N ≤ p^(p^k), with fuel. -/
def kq (p N : Nat) : Nat → Nat → Nat
  | 0, k => k
  | f + 1, k =>
    match Nat.ble N (p ^ (p ^ k)) with
    | true => k
    | false => kq p N f (k + 1)

theorem lt_pow_self {p : Nat} (hp : 2 ≤ p) : ∀ n, n < p ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    show n + 1 < p ^ n * p
    have h := lt_pow_self hp n
    have h1 : n + 1 ≤ p ^ n := h
    have h2 : p ^ n * 2 ≤ p ^ n * p := Nat.mul_le_mul_left _ hp
    have h3 : 1 ≤ p ^ n := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) h1
    have e : p ^ n * 2 = p ^ n + p ^ n := by generalize p ^ n = Q; lib_nat
    rw [e] at h2
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 0)
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h3) (Nat.le_refl _))) h2

theorem pow_mono_r {p : Nat} (hp : 1 ≤ p) {a b : Nat} (h : a ≤ b) : p ^ a ≤ p ^ b :=
  LibAccLayerNorm.pow_le_exp' hp h

theorem kq_big {p : Nat} (hp : 2 ≤ p) (N : Nat) : ∀ f k, N ≤ f + k → N ≤ p ^ (p ^ kq p N f k)
  | 0, k, h => by
    show N ≤ p ^ (p ^ k)
    have h1 : k < p ^ k := lt_pow_self hp k
    have h2 : p ^ k < p ^ (p ^ k) := lt_pow_self hp (p ^ k)
    rw [Nat.zero_add] at h
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt h (Nat.lt_trans h1 h2))
  | f + 1, k, h => by
    show N ≤ p ^ (p ^ (match Nat.ble N (p ^ (p ^ k)) with | true => k | false => kq p N f (k + 1)))
    cases hb : Nat.ble N (p ^ (p ^ k)) with
    | true => exact Nat.le_of_ble_eq_true hb
    | false => exact kq_big hp N f (k + 1) (by rw [show f + (k + 1) = f + 1 + k by lib_nat]; exact h)

theorem kq_small {p : Nat} (hp : 2 ≤ p) (N : Nat) : ∀ f k, (k = 0 ∨ ∃ j, k = j + 1 ∧ p ^ (p ^ j) < N) →
    kq p N f k = 0 ∨ ∃ j, kq p N f k = j + 1 ∧ p ^ (p ^ j) < N
  | 0, _, h => h
  | f + 1, k, h => by
    show (match Nat.ble N (p ^ (p ^ k)) with | true => k | false => kq p N f (k + 1)) = 0 ∨
      ∃ j, (match Nat.ble N (p ^ (p ^ k)) with | true => k | false => kq p N f (k + 1)) = j + 1 ∧ p ^ (p ^ j) < N
    cases hb : Nat.ble N (p ^ (p ^ k)) with
    | true => exact h
    | false =>
      have hlt : p ^ (p ^ k) < N := LibAccFold2.ble_false_lt hb
      exact kq_small hp N f (k + 1) (Or.inr ⟨k, rfl, hlt⟩)

/-- **The least k:** N ≤ p^(p^k) ≤ p · (N + 1)^p. -/
theorem kq_spec {p : Nat} (hp : 2 ≤ p) (N : Nat) :
    N ≤ p ^ (p ^ kq p N N 0) ∧ p ^ (p ^ kq p N N 0) ≤ p * (N + 1) ^ p := by
  refine ⟨kq_big hp N N 0 (Nat.le_refl _), ?_⟩
  have h1 : 1 ≤ (N + 1) ^ p := LibAccSubstI.one_le_pow (Nat.succ_le_succ (Nat.zero_le N)) p
  match kq_small hp N N 0 (Or.inl rfl) with
  | Or.inl h0 =>
    rw [h0]; show p ^ 1 ≤ p * (N + 1) ^ p; rw [LibMixTower.pow_one']
    exact Nat.le_mul_of_pos_right _ h1
  | Or.inr ⟨j, hj, hlt⟩ =>
    rw [hj]
    show p ^ (p ^ j * p) ≤ p * (N + 1) ^ p
    rw [(pow_pow p (p ^ j) p).symm]
    exact Nat.le_trans (pow_le_base (Nat.le_of_lt (Nat.lt_trans hlt (Nat.lt_succ_self N))) p)
      (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide) hp))

end LibAccFq

#print axioms LibAccFq.fq_tower
#print axioms LibAccFq.lt_pow_self
#print axioms LibAccFq.kq_big
#print axioms LibAccFq.kq_small
#print axioms LibAccFq.kq_spec

#print axioms LibAccFq.pow_mono_r
