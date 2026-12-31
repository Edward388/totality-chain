/-
  lib/acc/AccGTClass.lean — T46 shared library, P vs NP cell 5' (round 1618): one mod-m linear form in N > m(m−1)
  variables can be clustered so that it ignores a merged class (the single-form, deterministic case of Grolmusz–Tardos
  Lemma 3.4, SIAM J. Comput. 29 (2000), p. 1214). By AccGTPigeon.pigeon some residue v occurs m times; isF marks the
  first m variables with residue v, sig sends them to the new class N and keeps every other variable apart. The class
  has exactly m members (clN_sig), all with coefficient ≡ v, so its total coefficient is ≡ m v ≡ 0 (mod m)
  (clS_mod) and AccGTClust.clust_indep makes the factor read modulo m independent of the class variable (one_form).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTClust
import lib.acc.AccGTPigeon

namespace LibAccGTClass
open LibMod LibAccGTClust LibAccGTPigeon

/-- variable i is one of the first m variables whose coefficient is ≡ v (mod m). -/
def isF (m : Nat) (a : Nat → Nat) (v i : Nat) : Bool := Nat.beq (md m (a i)) v && Nat.blt (cntV m a v i) m

/-- the clustering: the chosen variables go to class c, every other variable stays itself. -/
def sig (m : Nat) (a : Nat → Nat) (v c : Nat) (i : Nat) : Nat := cond (isF m a v i) c i

/-- how many of the first N variables are chosen. -/
def nF (m : Nat) (a : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => nF m a v N + cond (isF m a v N) 1 0

theorem blt_true {x y : Nat} (h : x < y) : Nat.blt x y = true := by
  show Nat.ble (x + 1) y = true
  exact Nat.ble_eq_true_of_le h

theorem blt_false {x y : Nat} (h : y ≤ x) : Nat.blt x y = false := by
  cases hb : Nat.blt x y with
  | false => rfl
  | true =>
    have h1 : x + 1 ≤ y := Nat.le_of_ble_eq_true hb
    exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self x) h1) (Nat.not_lt_of_le h)

/-- **the chosen class has min(cntV, m) members.** -/
theorem nF_spec (m : Nat) (a : Nat → Nat) (v : Nat) : ∀ N,
    (cntV m a v N ≤ m ∧ nF m a v N = cntV m a v N) ∨ (m ≤ cntV m a v N ∧ nF m a v N = m)
  | 0 => Or.inl ⟨Nat.zero_le m, rfl⟩
  | N + 1 => by
    have ih := nF_spec m a v N
    show (cntV m a v N + ind (md m (a N)) v ≤ m ∧ nF m a v N + cond (isF m a v N) 1 0 = cntV m a v N + ind (md m (a N)) v) ∨
      (m ≤ cntV m a v N + ind (md m (a N)) v ∧ nF m a v N + cond (isF m a v N) 1 0 = m)
    unfold isF ind
    cases hv : Nat.beq (md m (a N)) v with
    | false =>
      show (cntV m a v N + 0 ≤ m ∧ nF m a v N + 0 = cntV m a v N + 0) ∨ (m ≤ cntV m a v N + 0 ∧ nF m a v N + 0 = m)
      exact ih
    | true =>
      show (cntV m a v N + 1 ≤ m ∧ nF m a v N + cond (Nat.blt (cntV m a v N) m) 1 0 = cntV m a v N + 1) ∨
        (m ≤ cntV m a v N + 1 ∧ nF m a v N + cond (Nat.blt (cntV m a v N) m) 1 0 = m)
      match Nat.lt_or_ge (cntV m a v N) m with
      | Or.inl hlt =>
        rw [blt_true hlt]
        match ih with
        | Or.inl ⟨_, he⟩ =>
          refine Or.inl ⟨hlt, ?_⟩
          show nF m a v N + 1 = cntV m a v N + 1
          rw [he]
        | Or.inr ⟨hge, _⟩ => exact absurd hlt (Nat.not_lt_of_le hge)
      | Or.inr hge =>
        rw [blt_false hge]
        match ih with
        | Or.inl ⟨hle, he⟩ =>
          have e : cntV m a v N = m := Nat.le_antisymm hle hge
          refine Or.inr ⟨Nat.le_trans hge (Nat.le_succ _), ?_⟩
          show nF m a v N + 0 = m
          rw [he, e]; rfl
        | Or.inr ⟨_, he⟩ =>
          refine Or.inr ⟨Nat.le_trans hge (Nat.le_succ _), ?_⟩
          show nF m a v N + 0 = m
          rw [he]; rfl

/-- class N under sig counts exactly the chosen variables among the first N' ≤ N. -/
theorem clN_sig (m : Nat) (a : Nat → Nat) (v N : Nat) : ∀ n, n ≤ N → clN (sig m a v N) N n = nF m a v n
  | 0, _ => rfl
  | n + 1, h => by
    show clN (sig m a v N) N n + cond (Nat.beq (sig m a v N n) N) 1 0 = nF m a v n + cond (isF m a v n) 1 0
    rw [clN_sig m a v N n (Nat.le_of_succ_le h)]
    unfold sig
    cases hf : isF m a v n with
    | true =>
      show nF m a v n + cond (Nat.beq N N) 1 0 = nF m a v n + 1
      rw [beq_self N]; rfl
    | false =>
      have hne : n ≠ N := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) h)
      show nF m a v n + cond (Nat.beq n N) 1 0 = nF m a v n + 0
      cases hb : Nat.beq n N with
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) hne
      | false => rfl

/-- every variable sent to class N by sig (with i < N) is a chosen one, so its coefficient is ≡ v. -/
theorem sig_res (m : Nat) (a : Nat → Nat) (v N i : Nat) (hi : i < N) (h : sig m a v N i = N) : md m (a i) = v := by
  unfold sig at h
  cases hf : isF m a v i with
  | true =>
    unfold isF at hf
    cases hv : Nat.beq (md m (a i)) v with
    | true => exact Nat.eq_of_beq_eq_true hv
    | false => rw [hv] at hf; exact Bool.noConfusion hf
  | false =>
    rw [hf] at h
    exact absurd h (Nat.ne_of_lt hi)

/-- the class coefficient modulo m is v times the class size. -/
theorem clS_mod (m : Nat) (hm : 0 < m) (a σ : Nat → Nat) (c v : Nat) : ∀ n,
    (∀ i, i < n → σ i = c → md m (a i) = v) → md m (clS a σ c n) = md m (v * clN σ c n)
  | 0, _ => rfl
  | n + 1, h => by
    have ih := clS_mod m hm a σ c v n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    show md m (clS a σ c n + cond (Nat.beq (σ n) c) (a n) 0) = md m (v * (clN σ c n + cond (Nat.beq (σ n) c) 1 0))
    cases hc : Nat.beq (σ n) c with
    | true =>
      have hr : md m (a n) = v := h n (Nat.lt_succ_self n) (Nat.eq_of_beq_eq_true hc)
      show md m (clS a σ c n + a n) = md m (v * (clN σ c n + 1))
      have e : v * (clN σ c n + 1) = v * clN σ c n + v := Nat.mul_succ v _
      rw [e, ← md_add_l hm (clS a σ c n) (a n), ih, md_add_l hm, ← md_add_r hm (v * clN σ c n) (a n), hr]
    | false =>
      show md m (clS a σ c n + 0) = md m (v * (clN σ c n + 0))
      exact ih

/-- **one mod-m form in N > m(m−1) variables: some clustering of m variables into one class leaves the form,
  read modulo m, independent of the class variable.** -/
theorem one_form (m : Nat) (hm : 0 < m) (a : Nat → Nat) (k N : Nat) (hk : k + 1 = m) (hN : m * k < N) :
    ∃ v, v < m ∧ clN (sig m a v N) N N = m ∧
      ∀ (z : Nat → Bool) (b : Bool),
        md m (linF a (fun i => upd z N b (sig m a v N i)) N) = md m (linF a (fun i => z (sig m a v N i)) N) := by
  obtain ⟨v, hv, hcnt⟩ := pigeon m hm a k N hN
  have hge : k + 1 ≤ cntV m a v N := hcnt
  rw [hk] at hge
  have hsz : nF m a v N = m := by
    match nF_spec m a v N with
    | Or.inl ⟨hle, he⟩ => rw [he]; exact Nat.le_antisymm hle hge
    | Or.inr ⟨_, he⟩ => exact he
  have hcl : clN (sig m a v N) N N = m := by rw [clN_sig m a v N N (Nat.le_refl N), hsz]
  refine ⟨v, hv, hcl, fun z b => ?_⟩
  refine clust_indep m hm a (sig m a v N) z N b N ?_
  rw [clS_mod m hm a (sig m a v N) N v N (fun i hi h => sig_res m a v N i hi h), hcl]
  have e : v * m = 0 + m * v := by lib_nat
  rw [e, md_add_mul hm 0 v]
  exact md_of_lt hm hm

end LibAccGTClass

#print axioms LibAccGTClass.blt_true
#print axioms LibAccGTClass.blt_false
#print axioms LibAccGTClass.nF_spec
#print axioms LibAccGTClass.clN_sig
#print axioms LibAccGTClass.sig_res
#print axioms LibAccGTClass.clS_mod
#print axioms LibAccGTClass.one_form
