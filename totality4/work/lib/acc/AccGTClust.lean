/-
  lib/acc/AccGTClust.lean — T46 shared library, P vs NP cell 5' (round 1616): the deterministic step of Grolmusz–Tardos
  random clustering (SIAM J. Comput. 29 (2000), Lemma 3.4, p. 1214). Variables 0, …, n−1 are merged into classes by
  σ (variable i goes to class σ i); the factor of x ↦ Σ a_i x_i is z ↦ Σ a_i z(σ i). The coefficient of class c in the
  factor is clS a σ c n = Σ_{σ i = c} a_i (clust_id: changing z at c changes the form by clS times the change), so if
  clS ≡ 0 (mod m) the factor read modulo m does not depend on the class variable z c (clust_indep). When every
  variable of class c has the same coefficient a0, clS = a0 · (class size) (clS_const), which is ≡ 0 (mod m) when
  the class has m members (clust_m).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModN

namespace LibAccGTClust
open LibMod

def bv (b : Bool) : Nat := cond b 1 0

/-- Σ_{i<n} a_i · x_i. -/
def linF (a : Nat → Nat) (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => linF a x n + a n * bv (x n)

/-- the coefficient of class c: Σ_{i<n, σ i = c} a_i. -/
def clS (a σ : Nat → Nat) (c : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => clS a σ c n + cond (Nat.beq (σ n) c) (a n) 0

/-- the size of class c among the first n variables. -/
def clN (σ : Nat → Nat) (c : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => clN σ c n + cond (Nat.beq (σ n) c) 1 0

/-- z with the class variable c set to b. -/
def upd (z : Nat → Bool) (c : Nat) (b : Bool) : Nat → Bool := fun i => cond (Nat.beq i c) b (z i)

/-- **changing the class variable c changes the factor by clS times the change.** -/
theorem clust_id (a σ : Nat → Nat) (z : Nat → Bool) (c : Nat) (b : Bool) : ∀ n,
    linF a (fun i => upd z c b (σ i)) n + clS a σ c n * bv (z c) = linF a (fun i => z (σ i)) n + clS a σ c n * bv b
  | 0 => by
    show 0 + 0 * bv (z c) = 0 + 0 * bv b
    rw [Nat.zero_mul, Nat.zero_mul]
  | n + 1 => by
    have ih := clust_id a σ z c b n
    show linF a (fun i => upd z c b (σ i)) n + a n * bv (cond (Nat.beq (σ n) c) b (z (σ n))) +
        (clS a σ c n + cond (Nat.beq (σ n) c) (a n) 0) * bv (z c) =
      linF a (fun i => z (σ i)) n + a n * bv (z (σ n)) + (clS a σ c n + cond (Nat.beq (σ n) c) (a n) 0) * bv b
    cases hc : Nat.beq (σ n) c with
    | true =>
      have e : σ n = c := Nat.eq_of_beq_eq_true hc
      show linF a (fun i => upd z c b (σ i)) n + a n * bv b + (clS a σ c n + a n) * bv (z c) =
        linF a (fun i => z (σ i)) n + a n * bv (z (σ n)) + (clS a σ c n + a n) * bv b
      rw [e]
      generalize linF a (fun i => upd z c b (σ i)) n = L1 at ih ⊢
      generalize linF a (fun i => z (σ i)) n = L0 at ih ⊢
      generalize clS a σ c n = T at ih ⊢
      generalize bv (z c) = u at ih ⊢
      generalize bv b = v at ih ⊢
      generalize a n = w
      calc L1 + w * v + (T + w) * u = (L1 + T * u) + w * u + w * v := by lib_nat
        _ = (L0 + T * v) + w * u + w * v := by rw [ih]
        _ = L0 + w * u + (T + w) * v := by lib_nat
    | false =>
      show linF a (fun i => upd z c b (σ i)) n + a n * bv (z (σ n)) + (clS a σ c n + 0) * bv (z c) =
        linF a (fun i => z (σ i)) n + a n * bv (z (σ n)) + (clS a σ c n + 0) * bv b
      generalize linF a (fun i => upd z c b (σ i)) n = L1 at ih ⊢
      generalize linF a (fun i => z (σ i)) n = L0 at ih ⊢
      generalize clS a σ c n = T at ih ⊢
      generalize bv (z c) = u at ih ⊢
      generalize bv b = v at ih ⊢
      generalize a n * bv (z (σ n)) = w
      calc L1 + w + (T + 0) * u = (L1 + T * u) + w := by lib_nat
        _ = (L0 + T * v) + w := by rw [ih]
        _ = L0 + w + (T + 0) * v := by lib_nat

/-- **a class whose coefficients sum to 0 modulo m is invisible to the factor read modulo m.** -/
theorem clust_indep (m : Nat) (hm : 0 < m) (a σ : Nat → Nat) (z : Nat → Bool) (c : Nat) (b : Bool) (n : Nat)
    (hT : md m (clS a σ c n) = 0) :
    md m (linF a (fun i => upd z c b (σ i)) n) = md m (linF a (fun i => z (σ i)) n) := by
  obtain ⟨q, hq⟩ := dvd_of_md_zero hT
  have h := clust_id a σ z c b n
  rw [hq] at h
  generalize linF a (fun i => upd z c b (σ i)) n = L1 at h ⊢
  generalize linF a (fun i => z (σ i)) n = L0 at h ⊢
  generalize bv (z c) = u at h
  generalize bv b = v at h
  have e1 : L1 + m * q * u = L1 + m * (q * u) := by lib_nat
  have e2 : L0 + m * q * v = L0 + m * (q * v) := by lib_nat
  rw [e1, e2] at h
  rw [← md_add_mul hm L1 (q * u), h, md_add_mul hm L0 (q * v)]

/-- **equal coefficients in a class: clS = a0 · (class size).** -/
theorem clS_const (a σ : Nat → Nat) (c a0 : Nat) : ∀ n, (∀ i, i < n → σ i = c → a i = a0) →
    clS a σ c n = a0 * clN σ c n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := clS_const a σ c a0 n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    show clS a σ c n + cond (Nat.beq (σ n) c) (a n) 0 = a0 * (clN σ c n + cond (Nat.beq (σ n) c) 1 0)
    rw [ih]
    cases hc : Nat.beq (σ n) c with
    | true =>
      show a0 * clN σ c n + a n = a0 * (clN σ c n + 1)
      rw [h n (Nat.lt_succ_self n) (Nat.eq_of_beq_eq_true hc)]
      generalize clN σ c n = N
      lib_nat
    | false =>
      show a0 * clN σ c n + 0 = a0 * (clN σ c n + 0)
      rfl

/-- **a class of m variables with one common coefficient is invisible modulo m.** -/
theorem clust_m (m : Nat) (hm : 0 < m) (a σ : Nat → Nat) (z : Nat → Bool) (c a0 : Nat) (b : Bool) (n : Nat)
    (hsame : ∀ i, i < n → σ i = c → a i = a0) (hsize : clN σ c n = m) :
    md m (linF a (fun i => upd z c b (σ i)) n) = md m (linF a (fun i => z (σ i)) n) := by
  refine clust_indep m hm a σ z c b n ?_
  rw [clS_const a σ c a0 n hsame, hsize]
  have e : a0 * m = 0 + m * a0 := by lib_nat
  rw [e, md_add_mul hm 0 a0]
  exact md_of_lt hm hm

end LibAccGTClust

#print axioms LibAccGTClust.clust_id
#print axioms LibAccGTClust.clust_indep
#print axioms LibAccGTClust.clS_const
#print axioms LibAccGTClust.clust_m
