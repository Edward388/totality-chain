/-
  lib/acc/AccGTForms.lean — T46 shared library, P vs NP cell 5' (round 1619): t mod-m linear forms in
  N > m^t (m − 1) variables can be clustered so that all of them ignore one merged class (the deterministic,
  several-forms case of Grolmusz–Tardos Lemma 3.4, SIAM J. Comput. 29 (2000), p. 1214: "call a variable good if its
  coefficient in f_ij is a_j for each value of j"). The key of variable i packs its t coefficients modulo m in base m
  (enc, enc_lt, enc_inj); AccGTPigeon.pigeon with modulus m^t finds a key shared by m variables; the first m of them
  form the class (isFK, sigK, clN_sigK); every form has one residue on the class (enc_inj), so its total coefficient
  is ≡ 0 (mod m) (AccGTClass.clS_mod) and AccGTClust.clust_indep applies (t_forms).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTClass

namespace LibAccGTForms
open LibMod LibAccGTClust LibAccGTPigeon LibAccGTClass

/-- the key of variable i: its coefficients in forms 0, …, t−1 modulo m, packed in base m. -/
def enc (m : Nat) (a : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, i => md m (a t i) + m * enc m a t i

theorem pow_pos' (m : Nat) (hm : 0 < m) : ∀ t, 0 < m ^ t
  | 0 => Nat.lt_succ_self 0
  | t + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (pow_pos' m hm t) hm

theorem enc_lt (m : Nat) (hm : 0 < m) (a : Nat → Nat → Nat) (i : Nat) : ∀ t, enc m a t i < m ^ t
  | 0 => Nat.lt_succ_self 0
  | t + 1 => by
    show md m (a t i) + m * enc m a t i < m ^ (t + 1)
    have h1 : md m (a t i) + m * enc m a t i < m + m * enc m a t i :=
      Nat.add_lt_add_right (md_lt hm (a t i)) _
    have h2 : m + m * enc m a t i = m * (enc m a t i + 1) := by
      generalize enc m a t i = e
      lib_nat
    have h3 : m * (enc m a t i + 1) ≤ m * m ^ t := Nat.mul_le_mul_left m (enc_lt m hm a i t)
    have h4 : m * m ^ t = m ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [← h4]
    exact Nat.lt_of_lt_of_le h1 (h2 ▸ h3)

theorem cancel_l : ∀ (x p q : Nat), x + p = x + q → p = q
  | 0, p, q, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | x + 1, p, q, h => by
    have h' : Nat.succ (x + p) = Nat.succ (x + q) := by
      rw [← Nat.succ_add, ← Nat.succ_add]; exact h
    exact cancel_l x p q (Nat.succ.inj h')

theorem mul_cancel (m : Nat) (hm : 0 < m) : ∀ (y y' : Nat), m * y = m * y' → y = y'
  | 0, 0, _ => rfl
  | 0, y' + 1, h => by
    rw [Nat.mul_zero, Nat.mul_succ] at h
    exact absurd h.symm (Nat.ne_of_gt (Nat.lt_of_lt_of_le hm (Nat.le_add_left m _)))
  | y + 1, 0, h => by
    rw [Nat.mul_zero, Nat.mul_succ] at h
    exact absurd h (Nat.ne_of_gt (Nat.lt_of_lt_of_le hm (Nat.le_add_left m _)))
  | y + 1, y' + 1, h => by
    rw [Nat.mul_succ, Nat.mul_succ] at h
    have h2 : m * y + m = m * y' + m := h
    rw [Nat.add_comm (m * y), Nat.add_comm (m * y')] at h2
    rw [mul_cancel m hm y y' (cancel_l m _ _ h2)]

/-- **equal keys: equal coefficients modulo m in every form.** -/
theorem enc_inj (m : Nat) (hm : 0 < m) (a : Nat → Nat → Nat) (i i' : Nat) : ∀ t,
    enc m a t i = enc m a t i' → ∀ j, j < t → md m (a j i) = md m (a j i')
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | t + 1, h, j, hj => by
    have h0 : md m (a t i) + m * enc m a t i = md m (a t i') + m * enc m a t i' := h
    have hx : md m (a t i) = md m (a t i') := by
      have e1 := congrArg (md m) h0
      rw [md_add_mul hm, md_add_mul hm, md_md hm, md_md hm] at e1
      exact e1
    rw [hx] at h0
    have hy : enc m a t i = enc m a t i' := mul_cancel m hm _ _ (cancel_l _ _ _ h0)
    match Nat.lt_or_ge j t with
    | Or.inl hlt => exact enc_inj m hm a i i' t hy j hlt
    | Or.inr hge =>
      have e : j = t := Nat.le_antisymm (Nat.le_of_lt_succ hj) hge
      rw [e]; exact hx

/-- the first s variables whose key is ≡ v (mod K). -/
def isFK (K s : Nat) (κ : Nat → Nat) (v i : Nat) : Bool := Nat.beq (md K (κ i)) v && Nat.blt (cntV K κ v i) s

def sigK (K s : Nat) (κ : Nat → Nat) (v c : Nat) (i : Nat) : Nat := cond (isFK K s κ v i) c i

def nFK (K s : Nat) (κ : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => nFK K s κ v N + cond (isFK K s κ v N) 1 0

theorem nFK_spec (K s : Nat) (κ : Nat → Nat) (v : Nat) : ∀ N,
    (cntV K κ v N ≤ s ∧ nFK K s κ v N = cntV K κ v N) ∨ (s ≤ cntV K κ v N ∧ nFK K s κ v N = s)
  | 0 => Or.inl ⟨Nat.zero_le s, rfl⟩
  | N + 1 => by
    have ih := nFK_spec K s κ v N
    show (cntV K κ v N + ind (md K (κ N)) v ≤ s ∧ nFK K s κ v N + cond (isFK K s κ v N) 1 0 = cntV K κ v N + ind (md K (κ N)) v) ∨
      (s ≤ cntV K κ v N + ind (md K (κ N)) v ∧ nFK K s κ v N + cond (isFK K s κ v N) 1 0 = s)
    unfold isFK ind
    cases hv : Nat.beq (md K (κ N)) v with
    | false =>
      show (cntV K κ v N + 0 ≤ s ∧ nFK K s κ v N + 0 = cntV K κ v N + 0) ∨ (s ≤ cntV K κ v N + 0 ∧ nFK K s κ v N + 0 = s)
      exact ih
    | true =>
      show (cntV K κ v N + 1 ≤ s ∧ nFK K s κ v N + cond (Nat.blt (cntV K κ v N) s) 1 0 = cntV K κ v N + 1) ∨
        (s ≤ cntV K κ v N + 1 ∧ nFK K s κ v N + cond (Nat.blt (cntV K κ v N) s) 1 0 = s)
      match Nat.lt_or_ge (cntV K κ v N) s with
      | Or.inl hlt =>
        rw [blt_true hlt]
        match ih with
        | Or.inl ⟨_, he⟩ =>
          refine Or.inl ⟨hlt, ?_⟩
          show nFK K s κ v N + 1 = cntV K κ v N + 1
          rw [he]
        | Or.inr ⟨hge, _⟩ => exact absurd hlt (Nat.not_lt_of_le hge)
      | Or.inr hge =>
        rw [blt_false hge]
        match ih with
        | Or.inl ⟨hle, he⟩ =>
          have e : cntV K κ v N = s := Nat.le_antisymm hle hge
          refine Or.inr ⟨Nat.le_trans hge (Nat.le_succ _), ?_⟩
          show nFK K s κ v N + 0 = s
          rw [he, e]; rfl
        | Or.inr ⟨_, he⟩ =>
          refine Or.inr ⟨Nat.le_trans hge (Nat.le_succ _), ?_⟩
          show nFK K s κ v N + 0 = s
          rw [he]; rfl

theorem clN_sigK (K s : Nat) (κ : Nat → Nat) (v N : Nat) : ∀ n, n ≤ N → clN (sigK K s κ v N) N n = nFK K s κ v n
  | 0, _ => rfl
  | n + 1, h => by
    show clN (sigK K s κ v N) N n + cond (Nat.beq (sigK K s κ v N n) N) 1 0 = nFK K s κ v n + cond (isFK K s κ v n) 1 0
    rw [clN_sigK K s κ v N n (Nat.le_of_succ_le h)]
    unfold sigK
    cases hf : isFK K s κ v n with
    | true =>
      show nFK K s κ v n + cond (Nat.beq N N) 1 0 = nFK K s κ v n + 1
      rw [beq_self N]; rfl
    | false =>
      have hne : n ≠ N := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) h)
      show nFK K s κ v n + cond (Nat.beq n N) 1 0 = nFK K s κ v n + 0
      cases hb : Nat.beq n N with
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) hne
      | false => rfl

theorem sigK_key (K s : Nat) (κ : Nat → Nat) (v N i : Nat) (hi : i < N) (h : sigK K s κ v N i = N) : md K (κ i) = v := by
  unfold sigK at h
  cases hf : isFK K s κ v i with
  | true =>
    unfold isFK at hf
    cases hv : Nat.beq (md K (κ i)) v with
    | true => exact Nat.eq_of_beq_eq_true hv
    | false => rw [hv] at hf; exact Bool.noConfusion hf
  | false =>
    rw [hf] at h
    exact absurd h (Nat.ne_of_lt hi)

/-- a nonempty class has a member. -/
theorem mem_of_pos (σ : Nat → Nat) (c : Nat) : ∀ n, 0 < clN σ c n → ∃ i, i < n ∧ σ i = c
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, h => by
    cases hb : Nat.beq (σ n) c with
    | true => exact ⟨n, Nat.lt_succ_self n, Nat.eq_of_beq_eq_true hb⟩
    | false =>
      have h' : 0 < clN σ c n + cond (Nat.beq (σ n) c) 1 0 := h
      rw [hb] at h'
      obtain ⟨i, hi, he⟩ := mem_of_pos σ c n h'
      exact ⟨i, Nat.lt_succ_of_lt hi, he⟩

/-- **t mod-m forms in N > m^t (m − 1) variables: one clustering of m variables into one class leaves every form,
  read modulo m, independent of the class variable.** -/
theorem t_forms (m : Nat) (hm : 0 < m) (t : Nat) (a : Nat → Nat → Nat) (k N : Nat) (hk : k + 1 = m)
    (hN : m ^ t * k < N) :
    ∃ v, clN (sigK (m ^ t) m (enc m a t) v N) N N = m ∧
      ∀ j, j < t → ∀ (z : Nat → Bool) (b : Bool),
        md m (linF (a j) (fun i => upd z N b (sigK (m ^ t) m (enc m a t) v N i)) N) =
          md m (linF (a j) (fun i => z (sigK (m ^ t) m (enc m a t) v N i)) N) := by
  have hK := pow_pos' m hm t
  obtain ⟨v, _, hcnt⟩ := pigeon (m ^ t) hK (enc m a t) k N hN
  have hge : k + 1 ≤ cntV (m ^ t) (enc m a t) v N := hcnt
  rw [hk] at hge
  have hsz : nFK (m ^ t) m (enc m a t) v N = m := by
    match nFK_spec (m ^ t) m (enc m a t) v N with
    | Or.inl ⟨hle, he⟩ => rw [he]; exact Nat.le_antisymm hle hge
    | Or.inr ⟨_, he⟩ => exact he
  have hcl : clN (sigK (m ^ t) m (enc m a t) v N) N N = m := by
    rw [clN_sigK (m ^ t) m (enc m a t) v N N (Nat.le_refl N), hsz]
  refine ⟨v, hcl, fun j hj z b => ?_⟩
  obtain ⟨i0, hi0, he0⟩ := mem_of_pos _ N N (by rw [hcl]; exact hm)
  have hkey : ∀ i, i < N → sigK (m ^ t) m (enc m a t) v N i = N → md m (a j i) = md m (a j i0) := by
    intro i hi h
    have k1 := sigK_key (m ^ t) m (enc m a t) v N i hi h
    have k0 := sigK_key (m ^ t) m (enc m a t) v N i0 hi0 he0
    rw [md_of_lt hK (enc_lt m hm a i t)] at k1
    rw [md_of_lt hK (enc_lt m hm a i0 t)] at k0
    exact enc_inj m hm a i i0 t (k1.trans k0.symm) j hj
  refine clust_indep m hm (a j) _ z N b N ?_
  rw [clS_mod m hm (a j) _ N (md m (a j i0)) N hkey, hcl]
  have e : md m (a j i0) * m = 0 + m * md m (a j i0) := by generalize md m (a j i0) = r; lib_nat
  rw [e, md_add_mul hm 0 _]
  exact md_of_lt hm hm

end LibAccGTForms

#print axioms LibAccGTForms.pow_pos'
#print axioms LibAccGTForms.enc_lt
#print axioms LibAccGTForms.cancel_l
#print axioms LibAccGTForms.mul_cancel
#print axioms LibAccGTForms.enc_inj
#print axioms LibAccGTForms.nFK_spec
#print axioms LibAccGTForms.clN_sigK
#print axioms LibAccGTForms.sigK_key
#print axioms LibAccGTForms.mem_of_pos
#print axioms LibAccGTForms.t_forms
