/-
  lib/acc/AccCoEdNd.lean — T46 shared library, P vs NP cell 5' ((n1) of work/PNP_MAG.md): the complement of element
  distinctness (two of the K+1 blocks of r bits are equal) has a nondeterministic ACC0 formula of size O(K·r·u):
  the witness is two block indices in binary (u bits each, K+1 ≤ 2^u) at positions N0, N0+u; the formula coED checks
  that both indices are in range, that they differ (an OR of MOD_2 gates) and that the selected blocks agree bit by bit
  (selection = OR over k of (index = k) ∧ x_{r·k+t}; agreement = NOT MOD_2).
    co_ed_sound, co_ed_complete, co_ed_nd   dupB (blocks of z) ↔ ∃ w, coED (z below (K+1)·r, w above) = true
    nd_coED         node bound O((K+1)·r·u)
  With ed_lb (no ACC0 formula below m^(2-o(1)) leaves for the same function's complement) this separates linear-size
  nondeterministic ACC0 formulas from deterministic ones of size m^(2-delta), unconditionally.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW4Sum

namespace LibAccCoEdNd
open Found.Pnp815 LibAccNechED LibAccHadAgree

def mkA (f : Nat → AF) : Nat → AFL
  | 0 => .nil
  | n + 1 => .cons (f n) (mkA f n)

theorem all_mk (x : Nat → Bool) (f : Nat → AF) : ∀ n, allA x (mkA f n) = true → ∀ k, k < n → evA x (f k) = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    have h' := and_true_l (show (evA x (f n) && allA x (mkA f n)) = true from h)
    match Nat.le.dest (Nat.le_of_lt_succ hk) with
    | ⟨0, e⟩ => have e0 : k = n := e; rw [e0]; exact h'.1
    | ⟨d + 1, e⟩ => exact all_mk x f n h'.2 k (Nat.le.intro (show k + 1 + d = n by rw [← e]; generalize k = a; generalize d = b; lib_nat))

theorem any_mk (x : Nat → Bool) (f : Nat → AF) : ∀ n, anyA x (mkA f n) = true → ∃ k, k < n ∧ evA x (f k) = true
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    cases e : evA x (f n) with
    | true => exact ⟨n, Nat.lt_succ_self n, e⟩
    | false =>
      have h' : anyA x (mkA f n) = true := by
        have := (show (evA x (f n) || anyA x (mkA f n)) = true from h); rw [e] at this; exact this
      match any_mk x f n h' with
      | ⟨k, hk, hv⟩ => exact ⟨k, Nat.lt_succ_of_lt hk, hv⟩

theorem mk_any (x : Nat → Bool) (f : Nat → AF) : ∀ n k, k < n → evA x (f k) = true → anyA x (mkA f n) = true
  | 0, k, hk, _ => absurd hk (Nat.not_lt_zero k)
  | n + 1, k, hk, hv => by
    show (evA x (f n) || anyA x (mkA f n)) = true
    match Nat.le.dest (Nat.le_of_lt_succ hk) with
    | ⟨0, e⟩ => have e0 : k = n := e; rw [← e0, hv]; rfl
    | ⟨d + 1, e⟩ =>
      rw [mk_any x f n k (Nat.le.intro (show k + 1 + d = n by rw [← e]; generalize k = a; generalize d = b; lib_nat)) hv]
      cases evA x (f n) <;> rfl

theorem mk_all (x : Nat → Bool) (f : Nat → AF) : ∀ n, (∀ k, k < n → evA x (f k) = true) → allA x (mkA f n) = true
  | 0, _ => rfl
  | n + 1, h => by
    show (evA x (f n) && allA x (mkA f n)) = true
    rw [h n (Nat.lt_succ_self n), mk_all x f n (fun k hk => h k (Nat.lt_succ_of_lt hk))]; rfl

def lit (b : Bool) (p : Nat) : AF := cond b (.var p) (.neg (.var p))

theorem ev_lit (z : Nat → Bool) (b : Bool) (p : Nat) (h : evA z (lit b p) = true) : z p = b := by
  cases b with
  | true => exact h
  | false =>
    have h2 : (!z p) = true := h
    cases e : z p with
    | false => rfl
    | true => rw [e] at h2; exact Bool.noConfusion h2

def eqI (u base : Nat) (s : List Bool) : AF := .andG (mkA (fun q => lit (getB s q) (base + q)) u)

theorem lit_of (z : Nat → Bool) (b : Bool) (p : Nat) (h : z p = b) : evA z (lit b p) = true := by
  cases b with
  | true => exact h
  | false => show (!z p) = true; rw [h]; rfl

def Enc (u base : Nat) (z : Nat → Bool) (k : Nat) : Prop := ∀ q, q < u → z (base + q) = getB (binT u k) q

theorem ev_eqI (u base k : Nat) (z : Nat → Bool) (h : evA z (eqI u base (binT u k)) = true) : Enc u base z k :=
  fun q hq => ev_lit z _ _ (all_mk z _ u h q hq)

theorem eqI_of (u base k : Nat) (z : Nat → Bool) (h : Enc u base z k) : evA z (eqI u base (binT u k)) = true :=
  mk_all z _ u (fun q hq => lit_of z _ _ (h q hq))

theorem getB_ext : ∀ (l l' : List Bool), l.length = l'.length → (∀ q, q < l.length → getB l q = getB l' q) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | a :: l, b :: m, h, hq => by
    have h0 : a = b := hq 0 (Nat.succ_pos _)
    have ht : l = m := getB_ext l m (Nat.succ.inj h) (fun q hq' => hq (q + 1) (Nat.succ_lt_succ hq'))
    rw [h0, ht]

theorem enc_uniq (u base : Nat) (z : Nat → Bool) (k k' : Nat) (hk : k < 2 ^ u) (hk' : k' < 2 ^ u)
    (h1 : Enc u base z k) (h2 : Enc u base z k') : k = k' :=
  binT_inj u k k' hk hk' (getB_ext _ _ ((len_binT u k).trans (len_binT u k').symm)
    (fun q hq => by rw [len_binT] at hq; rw [← h1 q hq, ← h2 q hq]))

def xor2 (A B : AF) : AF := .modG 2 (.cons A (.cons B .nil))

theorem ev_xor2 (x : Nat → Bool) (A B : AF) : evA x (xor2 A B) = xor (evA x A) (evA x B) := by
  have e1 : cntM x 2 (.cons B .nil) = cond (evA x B) 1 0 := by
    show (match evA x B with | true => wrapM 2 (cntM x 2 .nil + 1) | false => cntM x 2 .nil) = _
    cases evA x B <;> rfl
  have e2 : cntM x 2 (.cons A (.cons B .nil)) =
      (match evA x A with | true => wrapM 2 (cntM x 2 (.cons B .nil) + 1) | false => cntM x 2 (.cons B .nil)) := rfl
  show (match cntM x 2 (.cons A (.cons B .nil)) with | 0 => false | _ + 1 => true) = xor (evA x A) (evA x B)
  rw [e2, e1]
  cases evA x A <;> cases evA x B <;> rfl

def sel (u r K base t : Nat) : AF :=
  .orG (mkA (fun k => .andG (.cons (eqI u base (binT u k)) (.cons (.var (r * k + t)) .nil))) (K + 1))

theorem ev_sel (u r K base t k : Nat) (hK : K + 1 ≤ 2 ^ u) (z : Nat → Bool) (hk : k < K + 1) (he : Enc u base z k)
    (hsel : evA z (sel u r K base t) = true) : z (r * k + t) = true :=
  match any_mk z _ (K + 1) hsel with
  | ⟨k', hk', hv⟩ =>
    have hv' := and_true_l (show (evA z (eqI u base (binT u k')) && (evA z (.var (r * k' + t)) && true)) = true from hv)
    have e : k' = k := enc_uniq u base z k' k (Nat.lt_of_lt_of_le hk' hK) (Nat.lt_of_lt_of_le hk hK) (ev_eqI u base k' z hv'.1) he
    by rw [← e]; exact (and_true_l hv'.2).1

theorem sel_of (u r K base t k : Nat) (z : Nat → Bool) (hk : k < K + 1) (he : Enc u base z k)
    (hz : z (r * k + t) = true) : evA z (sel u r K base t) = true :=
  LibAccCoEdNd.mk_any z _ (K + 1) k hk (by
    show (evA z (eqI u base (binT u k)) && (z (r * k + t) && true)) = true
    rw [LibAccCoEdNd.eqI_of u base k z he, hz]; rfl)

def rng (u K base : Nat) : AF := .orG (mkA (fun k => eqI u base (binT u k)) (K + 1))

def neq (u N0 : Nat) : AF := .orG (mkA (fun q => xor2 (.var (N0 + q)) (.var (N0 + u + q))) u)

def coED (K r u N0 : Nat) : AF :=
  .andG (.cons (rng u K N0) (.cons (rng u K (N0 + u)) (.cons (neq u N0)
    (.cons (.andG (mkA (fun t => .neg (xor2 (sel u r K N0 t) (sel u r K (N0 + u) t))) r)) .nil))))

theorem xor_false {a b : Bool} (h : (!xor a b) = true) : a = b := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

theorem xor_true {a b : Bool} (h : xor a b = true) : a ≠ b := by
  cases a <;> cases b <;> first | exact Bool.noConfusion h | exact fun e => Bool.noConfusion e

theorem sel_eq (u r K t k1 k2 : Nat) (N0 : Nat) (hK : K + 1 ≤ 2 ^ u) (z : Nat → Bool) (h1 : k1 < K + 1) (h2 : k2 < K + 1)
    (e1 : Enc u N0 z k1) (e2 : Enc u (N0 + u) z k2)
    (h : evA z (sel u r K N0 t) = evA z (sel u r K (N0 + u) t)) : z (r * k1 + t) = z (r * k2 + t) := by
  cases c1 : z (r * k1 + t) with
  | true =>
    have s1 : evA z (sel u r K N0 t) = true := LibAccCoEdNd.sel_of u r K N0 t k1 z h1 e1 c1
    rw [s1] at h
    exact (ev_sel u r K (N0 + u) t k2 hK z h2 e2 h.symm).symm
  | false =>
    cases c2 : z (r * k2 + t) with
    | false => rfl
    | true =>
      have s2 : evA z (sel u r K (N0 + u) t) = true := LibAccCoEdNd.sel_of u r K (N0 + u) t k2 z h2 e2 c2
      rw [s2] at h
      have := ev_sel u r K N0 t k1 hK z h1 e1 h
      rw [c1] at this; exact Bool.noConfusion this

/-- **Soundness**: an accepting witness exhibits two equal blocks. -/
theorem co_ed_sound (K r u N0 : Nat) (hK : K + 1 ≤ 2 ^ u) (z : Nat → Bool) (h : evA z (coED K r u N0) = true) :
    dupB (blks z r (K + 1)) = true := by
  have a1 := and_true_l h
  have a2 := and_true_l a1.2
  have a3 := and_true_l a2.2
  have a4 := and_true_l a3.2
  match any_mk z _ (K + 1) a1.1, any_mk z _ (K + 1) a2.1, any_mk z _ u a3.1 with
  | ⟨k1, hk1, ev1⟩, ⟨k2, hk2, ev2⟩, ⟨q, hq, evq⟩ =>
    have e1 := ev_eqI u N0 k1 z ev1
    have e2 := ev_eqI u (N0 + u) k2 z ev2
    have hne : k1 ≠ k2 := fun e => by
      have x1 := e1 q hq
      have x2 := e2 q hq
      rw [ev_xor2] at evq
      exact xor_true evq (show z (N0 + q) = z (N0 + u + q) by rw [x1, x2, e])
    have hb : blk z r k1 = blk z r k2 := rdF_congr r _ _ (fun t ht =>
      sel_eq u r K t k1 k2 N0 hK z hk1 hk2 e1 e2 (by
        have ht' := all_mk z _ r a4.1 t ht
        have : (!xor (evA z (sel u r K N0 t)) (evA z (sel u r K (N0 + u) t))) = true := by
          rw [← ev_xor2]; exact ht'
        exact xor_false this))
    match Nat.lt_or_ge k1 k2 with
    | Or.inl hl => exact dup_true z r (K + 1) k1 k2 hl hk2 hb
    | Or.inr hg =>
      match Nat.le.dest hg with
      | ⟨0, e⟩ => exact absurd (show k1 = k2 from (show k2 = k1 from e).symm) hne
      | ⟨d + 1, e⟩ => exact dup_true z r (K + 1) k2 k1 (Nat.le.intro (show k2 + 1 + d = k1 by rw [← e]; generalize k2 = a; generalize d = b; lib_nat)) hk1 hb.symm

theorem memL_ex (x : Nat → Bool) (r : Nat) (a : List Bool) : ∀ k, memL a (blks x r k) = true → ∃ j, j < k ∧ a = blk x r j
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    cases e : beqL a (blk x r k) with
    | true => exact ⟨k, Nat.lt_succ_self k, beqL_eq _ _ e⟩
    | false =>
      have h' : memL a (blks x r k) = true := by
        have := (show (beqL a (blk x r k) || memL a (blks x r k)) = true from h); rw [e] at this; exact this
      match memL_ex x r a k h' with
      | ⟨j, hj, hv⟩ => exact ⟨j, Nat.lt_succ_of_lt hj, hv⟩

theorem dup_ex (x : Nat → Bool) (r : Nat) : ∀ k, dupB (blks x r k) = true →
    ∃ j j', j < j' ∧ j' < k ∧ blk x r j = blk x r j'
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    cases e : memL (blk x r k) (blks x r k) with
    | true =>
      match memL_ex x r _ k e with
      | ⟨j, hj, hv⟩ => exact ⟨j, k, hj, Nat.lt_succ_self k, hv.symm⟩
    | false =>
      have h' : dupB (blks x r k) = true := by
        have := (show (memL (blk x r k) (blks x r k) || dupB (blks x r k)) = true from h); rw [e] at this; exact this
      match dup_ex x r k h' with
      | ⟨j, j', a, b, c⟩ => exact ⟨j, j', a, Nat.lt_succ_of_lt b, c⟩

theorem add_sub_l : ∀ a b : Nat, (a + b) - a = b
  | 0, b => by show (0 + b) - 0 = b; rw [Nat.zero_add]; rfl
  | a + 1, b => by
    have e : a + 1 + b = (a + b) + 1 := by lib_nat
    rw [e, Nat.succ_sub_succ, add_sub_l a b]

theorem blt_t {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

theorem blt_f {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) h) (Nat.lt_irrefl a)

def wit (N0 u j j' : Nat) (p : Nat) : Bool :=
  cond (Nat.blt p (N0 + u)) (getB (binT u j) (p - N0)) (getB (binT u j') (p - (N0 + u)))

theorem enc_wit1 (N0 u j j' : Nat) (z : Nat → Bool) :
    Enc u N0 (LibAccShortRed.mixN N0 z (wit N0 u j j')) j := fun q hq => by
  show cond (Nat.blt (N0 + q) N0) (z (N0 + q)) (cond (Nat.blt (N0 + q) (N0 + u)) (getB (binT u j) (N0 + q - N0)) (getB (binT u j') (N0 + q - (N0 + u)))) = _
  rw [blt_f (Nat.le_add_right N0 q), blt_t (Nat.add_lt_add_left hq N0), add_sub_l]; rfl

theorem enc_wit2 (N0 u j j' : Nat) (z : Nat → Bool) :
    Enc u (N0 + u) (LibAccShortRed.mixN N0 z (wit N0 u j j')) j' := fun q _ => by
  show cond (Nat.blt (N0 + u + q) N0) (z (N0 + u + q)) (cond (Nat.blt (N0 + u + q) (N0 + u)) (getB (binT u j) (N0 + u + q - N0)) (getB (binT u j') (N0 + u + q - (N0 + u)))) = _
  rw [blt_f (Nat.le_trans (Nat.le_add_right N0 u) (Nat.le_add_right _ q)), blt_f (Nat.le_add_right (N0 + u) q), add_sub_l]; rfl

theorem pos_lt (K r k t : Nat) (hk : k < K + 1) (ht : t < r) : r * k + t < (K + 1) * r := by
  have h1 : r * k + t < r * k + r := Nat.add_lt_add_left ht _
  have h2 : r * k + r = r * (k + 1) := by rw [Nat.left_distrib, Nat.mul_one]
  rw [h2] at h1
  exact Nat.lt_of_lt_of_le h1 (by rw [Nat.mul_comm (K + 1)]; exact Nat.mul_le_mul_left r hk)

theorem mix_low (N0 : Nat) (z w : Nat → Bool) (p : Nat) (h : p < N0) : LibAccShortRed.mixN N0 z w p = z p := by
  show cond (Nat.blt p N0) (z p) (w p) = z p
  rw [blt_t h]; rfl

theorem dec_eq (f g : Nat → Bool) : ∀ n, (∀ q, q < n → f q = g q) ∨ ∃ q, q < n ∧ f q ≠ g q
  | 0 => Or.inl (fun q hq => absurd hq (Nat.not_lt_zero q))
  | n + 1 =>
    match dec_eq f g n with
    | Or.inr ⟨q, hq, hv⟩ => Or.inr ⟨q, Nat.lt_succ_of_lt hq, hv⟩
    | Or.inl ha => by
      cases e1 : f n <;> cases e2 : g n
      · exact Or.inl (fun q hq => match Nat.le.dest (Nat.le_of_lt_succ hq) with
          | ⟨0, e⟩ => by have e0 : q = n := e; rw [e0, e1, e2]
          | ⟨d + 1, e⟩ => ha q (Nat.le.intro (show q + 1 + d = n by rw [← e]; generalize q = a; generalize d = b; lib_nat)))
      · exact Or.inr ⟨n, Nat.lt_succ_self n, by rw [e1, e2]; exact fun h => Bool.noConfusion h⟩
      · exact Or.inr ⟨n, Nat.lt_succ_self n, by rw [e1, e2]; exact fun h => Bool.noConfusion h⟩
      · exact Or.inl (fun q hq => match Nat.le.dest (Nat.le_of_lt_succ hq) with
          | ⟨0, e⟩ => by have e0 : q = n := e; rw [e0, e1, e2]
          | ⟨d + 1, e⟩ => ha q (Nat.le.intro (show q + 1 + d = n by rw [← e]; generalize q = a; generalize d = b; lib_nat)))

theorem xor_ne {a b : Bool} (h : a ≠ b) : xor a b = true := by
  cases a <;> cases b
  · exact absurd rfl h
  · rfl
  · rfl
  · exact absurd rfl h

theorem ev_sel_eq (u r K base t k : Nat) (hK : K + 1 ≤ 2 ^ u) (z : Nat → Bool) (hk : k < K + 1) (he : Enc u base z k) :
    evA z (sel u r K base t) = z (r * k + t) := by
  cases c : z (r * k + t) with
  | true => exact sel_of u r K base t k z hk he c
  | false =>
    cases s : evA z (sel u r K base t) with
    | false => rfl
    | true => have := ev_sel u r K base t k hK z hk he s; rw [c] at this; exact Bool.noConfusion this

/-- **Completeness**: two equal blocks give an accepting witness. -/
theorem co_ed_complete (K r u : Nat) (hK : K + 1 ≤ 2 ^ u) (z : Nat → Bool) (h : dupB (blks z r (K + 1)) = true) :
    ∃ w : Nat → Bool, evA (LibAccShortRed.mixN ((K + 1) * r) z w) (coED K r u ((K + 1) * r)) = true :=
  match dup_ex z r (K + 1) h with
  | ⟨j, j', hjj, hj', hb⟩ => by
    let N0 := (K + 1) * r
    let z' := LibAccShortRed.mixN N0 z (wit N0 u j j')
    have hj : j < K + 1 := Nat.lt_trans hjj hj'
    have e1 : Enc u N0 z' j := enc_wit1 N0 u j j' z
    have e2 : Enc u (N0 + u) z' j' := enc_wit2 N0 u j j' z
    have hlt : j < 2 ^ u := Nat.lt_of_lt_of_le hj hK
    have hlt' : j' < 2 ^ u := Nat.lt_of_lt_of_le hj' hK
    have r1 : evA z' (rng u K N0) = true := mk_any z' _ (K + 1) j hj (eqI_of u N0 j z' e1)
    have r2 : evA z' (rng u K (N0 + u)) = true := mk_any z' _ (K + 1) j' hj' (eqI_of u (N0 + u) j' z' e2)
    have r3 : evA z' (neq u N0) = true := by
      match dec_eq (fun q => getB (binT u j) q) (fun q => getB (binT u j') q) u with
      | Or.inl hall =>
        have : j = j' := binT_inj u j j' hlt hlt' (getB_ext _ _ ((len_binT u j).trans (len_binT u j').symm)
          (fun q hq => by rw [len_binT] at hq; exact hall q hq))
        exact absurd (Nat.lt_of_lt_of_le hjj (Nat.le_of_eq this.symm)) (Nat.lt_irrefl j)
      | Or.inr ⟨q, hq, hne⟩ =>
        refine mk_any z' _ u q hq ?_
        rw [ev_xor2]
        show xor (z' (N0 + q)) (z' (N0 + u + q)) = true
        rw [e1 q hq, e2 q hq]
        exact xor_ne hne
    have r4 : evA z' (.andG (mkA (fun t => .neg (xor2 (sel u r K N0 t) (sel u r K (N0 + u) t))) r)) = true := by
      refine mk_all z' _ r (fun t ht => ?_)
      show (!evA z' (xor2 (sel u r K N0 t) (sel u r K (N0 + u) t))) = true
      have m1 : z' (r * j + t) = z (r * j + t) := mix_low N0 z _ _ (pos_lt K r j t hj ht)
      have m2 : z' (r * j' + t) = z (r * j' + t) := mix_low N0 z _ _ (pos_lt K r j' t hj' ht)
      rw [ev_xor2, ev_sel_eq u r K N0 t j hK z' hj e1, ev_sel_eq u r K (N0 + u) t j' hK z' hj' e2, m1, m2]
      have g1 := get_rdF r (fun t => z (r * j + t)) t ht
      have g2 := get_rdF r (fun t => z (r * j' + t)) t ht
      have hb' : rdF (fun t => z (r * j + t)) r = rdF (fun t => z (r * j' + t)) r := hb
      rw [hb'] at g1
      rw [← g1.symm.trans g2]
      cases z (r * j + t) <;> rfl
    refine ⟨wit N0 u j j', ?_⟩
    show (evA z' (rng u K N0) && (evA z' (rng u K (N0 + u)) && (evA z' (neq u N0) &&
      (evA z' (.andG (mkA (fun t => .neg (xor2 (sel u r K N0 t) (sel u r K (N0 + u) t))) r)) && true)))) = true
    rw [r1, r2, r3, r4]; rfl

theorem blks_low (K r : Nat) (z w : Nat → Bool) : ∀ k, k ≤ K + 1 →
    blks (LibAccShortRed.mixN ((K + 1) * r) z w) r k = blks z r k
  | 0, _ => rfl
  | k + 1, hk => by
    show blk _ r k :: blks _ r k = blk z r k :: blks z r k
    have hb : blk (LibAccShortRed.mixN ((K + 1) * r) z w) r k = blk z r k :=
      rdF_congr r _ _ (fun t ht => mix_low _ z w _ (pos_lt K r k t hk ht))
    rw [hb, blks_low K r z w k (Nat.le_of_succ_le hk)]

/-- **co-ED as a nondeterministic ACC0 formula.** -/
theorem co_ed_nd (K r u : Nat) (hK : K + 1 ≤ 2 ^ u) (z : Nat → Bool) :
    dupB (blks z r (K + 1)) = true ↔
      ∃ w : Nat → Bool, evA (LibAccShortRed.mixN ((K + 1) * r) z w) (coED K r u ((K + 1) * r)) = true :=
  ⟨co_ed_complete K r u hK z, fun ⟨w, hw⟩ => by
    have := co_ed_sound K r u _ hK _ hw
    rw [blks_low K r z w (K + 1) (Nat.le_refl _)] at this
    exact this⟩

open LibAccNechCount in
theorem nd_mk (f : Nat → AF) (c : Nat) (h : ∀ k, ndA (f k) ≤ c) : ∀ n, ndL (mkA f n) ≤ n * c
  | 0 => by show 0 ≤ 0 * c; rw [Nat.zero_mul]; exact Nat.le_refl 0
  | n + 1 => by
    show ndA (f n) + ndL (mkA f n) ≤ (n + 1) * c
    rw [Nat.succ_mul, Nat.add_comm (n * c)]
    exact Nat.add_le_add (h n) (nd_mk f c h n)

open LibAccNechCount in
theorem nd_lit (b : Bool) (p : Nat) : ndA (lit b p) ≤ 2 := by
  cases b with
  | true => show 1 ≤ 2; exact Nat.le_succ 1
  | false => show 1 + 1 ≤ 2; exact Nat.le_refl 2

open LibAccNechCount in
theorem nd_eqI (u base : Nat) (s : List Bool) : ndA (eqI u base s) ≤ u * 2 + 1 :=
  Nat.succ_le_succ (nd_mk _ 2 (fun _ => nd_lit _ _) u)

open LibAccNechCount in
theorem nd_sel (u r K base t : Nat) : ndA (sel u r K base t) ≤ (K + 1) * (u * 2 + 3) + 1 :=
  Nat.succ_le_succ (nd_mk _ _ (fun k => by
    show ndA (eqI u base (binT u k)) + (1 + 0) + 1 ≤ u * 2 + 3
    exact Nat.succ_le_succ (Nat.succ_le_succ (nd_eqI u base _))) (K + 1))

open LibAccNechCount in
/-- **Size**: O((K+1)·r·u) nodes, i.e. O(n log n) for n = (K+1)·r input bits and u ≈ log(K+1). -/
theorem nd_coED (K r u N0 : Nat) : ndA (coED K r u N0) ≤
    ((K + 1) * (u * 2 + 1) + 1) + (((K + 1) * (u * 2 + 1) + 1) + ((u * 3 + 1) +
      ((r * (2 * ((K + 1) * (u * 2 + 3) + 1) + 2) + 1) + 0))) + 1 := by
  show ndA (rng u K N0) + (ndA (rng u K (N0 + u)) + (ndA (neq u N0) +
    (ndA (.andG (mkA (fun t => .neg (xor2 (sel u r K N0 t) (sel u r K (N0 + u) t))) r)) + 0))) + 1 ≤ _
  refine Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ (nd_mk _ _ (fun k => nd_eqI u N0 _) (K + 1)))
    (Nat.add_le_add (Nat.succ_le_succ (nd_mk _ _ (fun k => nd_eqI u (N0 + u) _) (K + 1)))
      (Nat.add_le_add (Nat.succ_le_succ (nd_mk (fun q => xor2 (.var (N0 + q)) (.var (N0 + u + q))) 3 (fun _ => Nat.le_refl 3) u))
        (Nat.add_le_add (Nat.succ_le_succ (nd_mk _ _ (fun t => ?_) r)) (Nat.le_refl 0)))))
  show ndA (sel u r K N0 t) + (ndA (sel u r K (N0 + u) t) + 0) + 1 + 1 ≤ 2 * ((K + 1) * (u * 2 + 3) + 1) + 2
  have e : 2 * ((K + 1) * (u * 2 + 3) + 1) + 2 = ((K + 1) * (u * 2 + 3) + 1) + (((K + 1) * (u * 2 + 3) + 1) + 0) + 1 + 1 := by
    generalize (K + 1) * (u * 2 + 3) + 1 = a; lib_nat
  rw [e]
  exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add (nd_sel u r K N0 t) (Nat.add_le_add (nd_sel u r K (N0 + u) t) (Nat.le_refl 0))))

end LibAccCoEdNd

#print axioms LibAccCoEdNd.all_mk
#print axioms LibAccCoEdNd.any_mk
#print axioms LibAccCoEdNd.mk_any
#print axioms LibAccCoEdNd.mk_all
#print axioms LibAccCoEdNd.ev_lit
#print axioms LibAccCoEdNd.lit_of
#print axioms LibAccCoEdNd.ev_eqI
#print axioms LibAccCoEdNd.eqI_of
#print axioms LibAccCoEdNd.getB_ext
#print axioms LibAccCoEdNd.enc_uniq
#print axioms LibAccCoEdNd.ev_xor2
#print axioms LibAccCoEdNd.ev_sel
#print axioms LibAccCoEdNd.sel_of
#print axioms LibAccCoEdNd.xor_false
#print axioms LibAccCoEdNd.xor_true
#print axioms LibAccCoEdNd.sel_eq
#print axioms LibAccCoEdNd.co_ed_sound
#print axioms LibAccCoEdNd.memL_ex
#print axioms LibAccCoEdNd.dup_ex
#print axioms LibAccCoEdNd.add_sub_l
#print axioms LibAccCoEdNd.blt_t
#print axioms LibAccCoEdNd.blt_f
#print axioms LibAccCoEdNd.enc_wit1
#print axioms LibAccCoEdNd.enc_wit2
#print axioms LibAccCoEdNd.pos_lt
#print axioms LibAccCoEdNd.mix_low
#print axioms LibAccCoEdNd.dec_eq
#print axioms LibAccCoEdNd.xor_ne
#print axioms LibAccCoEdNd.ev_sel_eq
#print axioms LibAccCoEdNd.co_ed_complete
#print axioms LibAccCoEdNd.blks_low
#print axioms LibAccCoEdNd.co_ed_nd
#print axioms LibAccCoEdNd.nd_mk
#print axioms LibAccCoEdNd.nd_lit
#print axioms LibAccCoEdNd.nd_eqI
#print axioms LibAccCoEdNd.nd_sel
#print axioms LibAccCoEdNd.nd_coED
