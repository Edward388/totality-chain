/-
  hodge/PermSum.lean — T41 cycle 761 (goal G470b): multiplication by a unit permutes ℤ/q, in sum form:
    gcd e q = 1  ⇒  Σ_{i<q} (j + e·i) mod q = Σ_{i<q} i.
  Via a hand pigeonhole: a list of q values < q with no repeats has sum Σ_{i<q} i.

  Lean 4 core plus hodge/OrbitSum (sumF, cyc), hodge/APPairGen (euclid), hodge/GcdHand (div_mod), lib/Semi.
    cnt, rmv          occurrences / removal of a value
    len_le            no repeats, all < q ⇒ length ≤ q        (pigeonhole)
    sum_full          no repeats, all < q, length q ⇒ sum = Σ_{i<q} i
    inj_mod           gcd e q = 1, i, i' < q, (j + e i) mod q = (j + e i') mod q ⇒ i = i'
    perm_sum          the statement
-/
import hodge.OrbitSum

namespace PermSum
open GcdHand ModHand OrbitSum APPairGen

def cnt (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: l => (if Nat.beq x v then 1 else 0) + cnt v l

def rmv (v : Nat) : List Nat → List Nat
  | [] => []
  | x :: l => if Nat.beq x v then rmv v l else x :: rmv v l

def lsum : List Nat → Nat
  | [] => 0
  | x :: l => x + lsum l

theorem beq_cases (x v : Nat) : (Nat.beq x v = true ∧ x = v) ∨ (Nat.beq x v = false ∧ x ≠ v) := by
  cases e : Nat.beq x v with
  | true => exact Or.inl ⟨rfl, Nat.eq_of_beq_eq_true e⟩
  | false => exact Or.inr ⟨rfl, fun h => by rw [h, HalfGeneral.beq_self] at e; exact Bool.noConfusion e⟩

theorem len_rmv (v : Nat) : ∀ L : List Nat, (rmv v L).length + cnt v L = L.length
  | [] => rfl
  | x :: l => by
    have ih := len_rmv v l
    cases beq_cases x v with
    | inl h =>
      show (if Nat.beq x v = true then rmv v l else x :: rmv v l).length + ((if Nat.beq x v = true then 1 else 0) + cnt v l) = l.length + 1
      rw [h.1]; show (rmv v l).length + (1 + cnt v l) = l.length + 1
      rw [← ih]; lib_nat
    | inr h =>
      show (if Nat.beq x v = true then rmv v l else x :: rmv v l).length + ((if Nat.beq x v = true then 1 else 0) + cnt v l) = l.length + 1
      rw [h.1]; show (rmv v l).length + 1 + (0 + cnt v l) = l.length + 1
      rw [← ih]; lib_nat

theorem sum_rmv (v : Nat) : ∀ L : List Nat, lsum (rmv v L) + v * cnt v L = lsum L
  | [] => rfl
  | x :: l => by
    have ih := sum_rmv v l
    cases beq_cases x v with
    | inl h =>
      show lsum (if Nat.beq x v = true then rmv v l else x :: rmv v l) + v * ((if Nat.beq x v = true then 1 else 0) + cnt v l) = x + lsum l
      rw [h.1, h.2]; show lsum (rmv v l) + v * (1 + cnt v l) = v + lsum l
      rw [← ih]; lib_nat
    | inr h =>
      show lsum (if Nat.beq x v = true then rmv v l else x :: rmv v l) + v * ((if Nat.beq x v = true then 1 else 0) + cnt v l) = x + lsum l
      rw [h.1]; show x + lsum (rmv v l) + v * (0 + cnt v l) = x + lsum l
      rw [← ih]; lib_nat

theorem mem_rmv (v : Nat) : ∀ (L : List Nat) (y : Nat), y ∈ rmv v L → y ∈ L ∧ y ≠ v
  | [], _, h => by cases h
  | x :: l, y, h => by
    cases beq_cases x v with
    | inl hx =>
      have h' : y ∈ rmv v l := by
        have : rmv v (x :: l) = rmv v l := by show (if Nat.beq x v = true then _ else _) = _; rw [hx.1]; rfl
        rw [this] at h; exact h
      have r := mem_rmv v l y h'
      exact ⟨List.Mem.tail _ r.1, r.2⟩
    | inr hx =>
      have h' : y ∈ x :: rmv v l := by
        have : rmv v (x :: l) = x :: rmv v l := by show (if Nat.beq x v = true then _ else _) = _; rw [hx.1]; rfl
        rw [this] at h; exact h
      cases h' with
      | head => exact ⟨List.Mem.head _, hx.2⟩
      | tail _ h2 =>
        have r := mem_rmv v l y h2
        exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem cnt_rmv_le (v w : Nat) : ∀ L : List Nat, cnt w (rmv v L) ≤ cnt w L
  | [] => Nat.le_refl _
  | x :: l => by
    have ih := cnt_rmv_le v w l
    cases beq_cases x v with
    | inl hx =>
      have : rmv v (x :: l) = rmv v l := by show (if Nat.beq x v = true then _ else _) = _; rw [hx.1]; rfl
      rw [this]; exact Nat.le_trans ih (Nat.le_add_left _ _)
    | inr hx =>
      have : rmv v (x :: l) = x :: rmv v l := by show (if Nat.beq x v = true then _ else _) = _; rw [hx.1]; rfl
      rw [this]; exact Nat.add_le_add_left ih _

theorem len_le : ∀ (q : Nat) (L : List Nat), (∀ v, cnt v L ≤ 1) → (∀ x, x ∈ L → x < q) → L.length ≤ q
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, h => absurd (h x (List.Mem.head _)) (Nat.not_lt_zero x)
  | q + 1, L, hn, hb => by
    have l1 := len_le q (rmv q L) (fun v => Nat.le_trans (cnt_rmv_le q v L) (hn v)) (fun x hx => by
      have r := mem_rmv q L x hx
      have := hb x r.1
      cases Nat.lt_or_ge x q with
      | inl l => exact l
      | inr g => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ this) g) r.2)
    rw [← len_rmv q L]
    exact Nat.add_le_add l1 (hn q)

theorem sum_full : ∀ (q : Nat) (L : List Nat), (∀ v, cnt v L ≤ 1) → (∀ x, x ∈ L → x < q) → L.length = q →
    lsum L = sumF (fun i => i) q
  | 0, [], _, _, _ => rfl
  | 0, _ :: _, _, _, h => Nat.noConfusion h
  | q + 1, L, hn, hb, hl => by
    have hlt : ∀ x, x ∈ rmv q L → x < q := fun x hx => by
      have r := mem_rmv q L x hx
      have := hb x r.1
      cases Nat.lt_or_ge x q with
      | inl l => exact l
      | inr g => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ this) g) r.2
    have hn' : ∀ v, cnt v (rmv q L) ≤ 1 := fun v => Nat.le_trans (cnt_rmv_le q v L) (hn v)
    have lr := len_rmv q L
    have c1 : cnt q L = 1 := by
      cases Nat.lt_or_ge (cnt q L) 1 with
      | inl l0 =>
        exfalso
        have c0 : cnt q L = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l0)
        rw [c0, Nat.add_zero, hl] at lr
        have := len_le q (rmv q L) hn' hlt
        rw [lr] at this; exact Nat.not_succ_le_self q this
      | inr g => exact Nat.le_antisymm (hn q) g
    rw [c1, hl] at lr
    have lq : (rmv q L).length = q := Nat.succ.inj lr
    have s := sum_rmv q L
    rw [c1, Nat.mul_one, sum_full q (rmv q L) hn' hlt lq] at s
    rw [← s]; rfl

def gl (g : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => g n :: gl g n

theorem gl_len (g : Nat → Nat) : ∀ n, (gl g n).length = n
  | 0 => rfl
  | n + 1 => by show (gl g n).length + 1 = n + 1; rw [gl_len g n]

theorem gl_sum (g : Nat → Nat) : ∀ n, lsum (gl g n) = sumF g n
  | 0 => rfl
  | n + 1 => by show g n + lsum (gl g n) = sumF g n + g n; rw [gl_sum g n, Nat.add_comm]

theorem gl_mem (g : Nat → Nat) : ∀ n y, y ∈ gl g n → ∃ i, i < n ∧ g i = y
  | 0, _, h => by cases h
  | n + 1, y, h => by
    cases h with
    | head => exact ⟨n, Nat.lt_succ_self n, rfl⟩
    | tail _ h2 =>
      have ⟨i, hi, e⟩ := gl_mem g n y h2
      exact ⟨i, Nat.lt_succ_of_lt hi, e⟩

theorem cnt_zero (g : Nat → Nat) (v : Nat) : ∀ n, (∀ i, i < n → g i ≠ v) → cnt v (gl g n) = 0
  | 0, _ => rfl
  | n + 1, h => by
    show (if Nat.beq (g n) v = true then 1 else 0) + cnt v (gl g n) = 0
    cases beq_cases (g n) v with
    | inl hx => exact absurd hx.2 (h n (Nat.lt_succ_self n))
    | inr hx => rw [hx.1, cnt_zero g v n (fun i hi => h i (Nat.lt_succ_of_lt hi))]; rfl

theorem cnt_inj (g : Nat → Nat) (n0 : Nat) (hinj : ∀ i i', i < i' → i' < n0 → g i ≠ g i') (v : Nat) :
    ∀ n, n ≤ n0 → cnt v (gl g n) ≤ 1
  | 0, _ => Nat.zero_le _
  | n + 1, hn => by
    show (if Nat.beq (g n) v = true then 1 else 0) + cnt v (gl g n) ≤ 1
    cases beq_cases (g n) v with
    | inl hx =>
      rw [hx.1, cnt_zero g v n (fun i hi e => hinj i n hi hn (by rw [e, hx.2]))]
      exact Nat.le_refl 1
    | inr hx =>
      rw [hx.1]
      show 0 + cnt v (gl g n) ≤ 1
      rw [Nat.zero_add]; exact cnt_inj g n0 hinj v n (Nat.le_of_succ_le hn)

theorem inj_mod (q e j i d : Nat) (hq : 0 < q) (hg : Nat.gcd e q = 1) (hd0 : 0 < d) (hdq : i + d < q)
    (h : (j + e * i) % q = (j + e * (i + d)) % q) : False := by
  have ⟨p, hp⟩ := div_mod q hq (j + e * i + 1) (j + e * i) (Nat.lt_succ_self _)
  have ⟨p', hp'⟩ := div_mod q hq (j + e * (i + d) + 1) (j + e * (i + d)) (Nat.lt_succ_self _)
  rw [← h] at hp'
  generalize (j + e * i) % q = r at hp hp'
  have e1 : r + q * p + e * d = r + q * p' := by rw [← hp, ← hp']; lib_nat
  have e2 : q * p + e * d = q * p' := by
    have : r + (q * p + e * d) = r + q * p' := by rw [← e1]; lib_nat
    exact BalAppend.add_cancel _ _ _ this
  have hpp : q * p ≤ q * p' := by rw [← e2]; exact Nat.le_add_right _ _
  have ⟨w, hw⟩ := Triple.le_dest (Nat.le_of_mul_le_mul_left hpp hq)
  rw [← hw, show q * (p + w) = q * p + q * w by lib_nat] at e2
  have e3 : e * d = q * w := BalAppend.add_cancel _ _ _ e2
  have ⟨c, hc⟩ := euclid e q q d hg ⟨w, e3⟩ ⟨d, rfl⟩
  cases c with
  | zero => rw [Nat.mul_zero] at hc; rw [hc] at hd0; exact Nat.lt_irrefl 0 hd0
  | succ c =>
    have : q ≤ d := by rw [hc, show q * (c + 1) = q + q * c by lib_nat]; exact Nat.le_add_right _ _
    exact Nat.lt_irrefl q (Nat.lt_of_le_of_lt (Nat.le_trans this (Nat.le_add_left d i)) hdq)

theorem perm_sum (q e j : Nat) (hq : 0 < q) (hg : Nat.gcd e q = 1) :
    sumF (fun i => (j + e * i) % q) q = sumF (fun i => i) q := by
  rw [← gl_sum]
  apply sum_full q
  · exact fun v => cnt_inj _ q (fun i i' hii' hi'q eq => by
      have ⟨d, hd⟩ := Triple.le_dest hii'
      exact inj_mod q e j i (d + 1) hq hg (Nat.succ_pos d)
        (by rw [show i + (d + 1) = i + 1 + d by lib_nat, hd]; exact hi'q)
        (by rw [← hd] at eq; rw [show i + (d + 1) = i + 1 + d by lib_nat]; exact eq)) v q (Nat.le_refl q)
  · intro x hx
    have ⟨i, _, e⟩ := gl_mem _ q x hx
    rw [← e]; exact Nat.mod_lt _ hq
  · exact gl_len _ q

end PermSum

#print axioms PermSum.beq_cases
#print axioms PermSum.len_rmv
#print axioms PermSum.sum_rmv
#print axioms PermSum.mem_rmv
#print axioms PermSum.cnt_rmv_le
#print axioms PermSum.len_le
#print axioms PermSum.sum_full
#print axioms PermSum.gl_len
#print axioms PermSum.gl_sum
#print axioms PermSum.gl_mem
#print axioms PermSum.cnt_zero
#print axioms PermSum.cnt_inj
#print axioms PermSum.inj_mod
#print axioms PermSum.perm_sum
