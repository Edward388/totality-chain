/-
  hodge/FamIndec3.lean — T41 cycle 1161 (goal G749c — indecomposability of the family): for a prime p with
  gcd(14, p) = 1, i₀ < p, 1 + 14i₀ = p·x₀ and x₀ ≠ 1 (i.e. p ≢ 1 mod 14),
    fam_indec   indec (14p) (fam p i₀) = true.
  Proof: in a split (A, B) of F_p into two balanced nonempty parts, one part P avoids the unique element ≡ 0 (mod p)
  (an additive count over the split). Every member of P is a coset element 1 + 14k (k ≠ i₀). Summing the balance
  condition of P over the p − 1 units t_i = 1 + 14i (i ≠ i₀) and using FamIndec1.avg_omit element by element gives
  |P|·(p − 1)·14p + 2|P|·t* = |P|·(2p + 28·Σ_{i<p} i), hence t* = p and x₀ = 1.
  With FamBal.fam_bal: F_p is a balanced indecomposable character of the degree-14p Fermat variety for every prime
  p ≡ 3, 5 (mod 14) — an infinite family through the open m = 70 seed (p = 5).

  Lean 4 core plus hodge/FamIndec2, hodge/FamBal, hodge/Q4Conv (splits).
-/
import hodge.FamIndec2
import hodge.QFamPrime

namespace FamIndec3
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp FamBal FamIndec1 FamIndec2 Q4Conv QFamPrime

theorem splits_gs (f : Nat → Nat) : ∀ (l A B : List Nat), (A, B) ∈ splits l → gs f A + gs f B = gs f l
  | [], A, B, h => by
    have e : (A, B) = (([] : List Nat), ([] : List Nat)) := by
      cases h with
      | head => rfl
      | tail _ h' => exact nomatch h'
    injection e with e1 e2
    subst e1; subst e2; rfl
  | z :: l, A, B, h => by
    cases mem_flatMap_inv _ _ (splits l) h with
    | intro p hp =>
      have ih := splits_gs f l p.1 p.2 hp.1
      cases hp.2 with
      | head =>
        show (f z + gs f p.1) + gs f p.2 = f z + gs f l
        rw [← ih]; lib_nat
      | tail _ h2 => cases h2 with
        | head =>
          show gs f p.1 + (f z + gs f p.2) = f z + gs f l
          rw [← ih]; lib_nat
        | tail _ h3 => exact nomatch h3

theorem tsum_gs (m t : Nat) : ∀ P : List Nat, tsum m t P = gs (fun x => (t * x) % m) P
  | [] => rfl
  | x :: P => by show (t * x) % m + tsum m t P = (t * x) % m + gs _ P; rw [tsum_gs m t P]

theorem gs_zero (g : Nat → Nat) : ∀ P : List Nat, gs g P = 0 → ∀ x, x ∈ P → g x = 0
  | [], _, _, h => nomatch h
  | y :: P, h, x, hx => by
    have h' : g y + gs g P = 0 := h
    have a : g y = 0 := by
      cases e : g y with
      | zero => rfl
      | succ n => rw [e, Nat.succ_add] at h'; exact Nat.noConfusion h'
    have b : gs g P = 0 := by rw [a, Nat.zero_add] at h'; exact h'
    cases hx with
    | head => exact a
    | tail _ hx' => exact gs_zero g P b x hx'

theorem mem_filter' (pr : Nat → Bool) (t : Nat) (hp : pr t = true) : ∀ l : List Nat, t ∈ l → t ∈ l.filter pr
  | [], h => nomatch h
  | x :: l, h => by
    cases hx : pr x with
    | false =>
      have e : (x :: l).filter pr = l.filter pr := by show (match pr x with | true => x :: l.filter pr | false => l.filter pr) = _; rw [hx]
      rw [e]
      cases h with
      | head => rw [hp] at hx; exact nomatch hx
      | tail _ h' => exact mem_filter' pr t hp l h'
    | true =>
      have e : (x :: l).filter pr = x :: l.filter pr := by show (match pr x with | true => x :: l.filter pr | false => l.filter pr) = _; rw [hx]
      rw [e]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_filter' pr t hp l h')

theorem mem_loop : ∀ (n : Nat) (acc : List Nat) (t : Nat), (t < n ∨ t ∈ acc) → t ∈ List.range.loop n acc
  | 0, acc, t, h => by
    cases h with
    | inl h => exact absurd h (Nat.not_lt_zero t)
    | inr h => exact h
  | n + 1, acc, t, h => by
    show t ∈ List.range.loop n (n :: acc)
    apply mem_loop n (n :: acc) t
    cases h with
    | inr h => exact Or.inr (List.Mem.tail _ h)
    | inl h =>
      cases Nat.lt_or_ge t n with
      | inl h' => exact Or.inl h'
      | inr h' =>
        have e : t = n := Nat.le_antisymm (Nat.le_of_lt_succ h) h'
        rw [e]; exact Or.inr (List.Mem.head _)

theorem mem_range' (m t : Nat) (h : t < m) : t ∈ List.range m := by
  show t ∈ List.range.loop m []
  exact mem_loop m [] t (Or.inl h)

theorem bal_unit (m t : Nat) (P : List Nat) (hb : bal m P = true) (ht : t < m) (hg : Nat.gcd t m = 1) :
    tsum m t P + tsum m t P = P.length * m := by
  have hm : t ∈ FermatPrime.units m := mem_filter' _ t (by rw [hg]; rfl) _ (mem_range' m t ht)
  exact Nat.eq_of_beq_eq_true (all_mem _ _ hb t hm)

theorem sumF_add (f g : Nat → Nat) : ∀ n, sumF (fun i => f i + g i) n = sumF f n + sumF g n
  | 0 => rfl
  | n + 1 => by
    show sumF (fun i => f i + g i) n + (f n + g n) = (sumF f n + f n) + (sumF g n + g n)
    rw [sumF_add f g n]; lib_nat

/-- swap a sum over i with a sum over a list -/
theorem swap (F : Nat → Nat → Nat) (n : Nat) : ∀ P : List Nat,
    sumF (fun i => gs (F i) P) n = gs (fun x => sumF (fun i => F i x) n) P
  | [] => by
    show sumF (fun _ => 0) n = 0
    induction n with
    | zero => rfl
    | succ n ih => show sumF (fun _ => 0) n + 0 = 0; rw [ih]
  | x :: P => by
    show sumF (fun i => F i x + gs (F i) P) n = sumF (fun i => F i x) n + gs (fun x => sumF (fun i => F i x) n) P
    rw [sumF_add, swap F n P]

theorem gs_ite (c : Bool) (g : Nat → Nat) : ∀ P : List Nat,
    (if c = true then 0 else gs g P) = gs (fun x => if c = true then 0 else g x) P := by
  intro P
  cases c with
  | true =>
    show 0 = gs (fun _ => 0) P
    induction P with
    | nil => rfl
    | cons x P ih => show 0 = 0 + gs (fun _ => 0) P; rw [← ih]
  | false => rfl

theorem gs_const_len (c : Nat) (g : Nat → Nat) : ∀ P : List Nat, (∀ x, x ∈ P → g x = c) → gs g P = P.length * c
  | [], _ => by show 0 = 0 * c; lib_nat
  | x :: P, h => by
    show g x + gs g P = (P.length + 1) * c
    rw [h x (List.Mem.head _), gs_const_len c g P (fun y hy => h y (List.Mem.tail _ hy))]; lib_nat

theorem gs_add_const (g : Nat → Nat) (c : Nat) : ∀ P : List Nat, gs (fun x => g x + c) P = gs g P + P.length * c
  | [] => by show 0 = 0 + 0 * c; lib_nat
  | x :: P => by
    show (g x + c) + gs (fun x => g x + c) P = (g x + gs g P) + (P.length + 1) * c
    rw [gs_add_const g c P]; lib_nat

theorem ite_two (c : Bool) (a : Nat) : (if c = true then 0 else a + a) = (if c = true then 0 else a) + (if c = true then 0 else a) := by
  cases c with
  | true => rfl
  | false => rfl

/-- the core contradiction: a balanced nonempty part of coset elements (k ≠ i₀) forces x₀ = 1 -/
theorem coset_part (p i0 x0 : Nat) (hp : 0 < p) (hpr : ∀ d, d ∣ p → d = 1 ∨ d = p) (h14 : Nat.gcd 14 p = 1)
    (hi : i0 < p) (hx : 1 + 14 * i0 = p * x0) (P : List Nat) (hne : 0 < P.length)
    (hmem : ∀ x, x ∈ P → ∃ k, k < p ∧ k ≠ i0 ∧ x = 1 + 14 * k) (hb : bal (14 * p) P = true) : x0 = 1 := by
  have h0 : p ∣ 1 + 14 * i0 := ⟨x0, hx⟩
  have hne_i : ∀ i, Nat.beq i i0 = false ↔ i ≠ i0 := by
    intro i
    constructor
    · intro h e; rw [e, beq_refl'] at h; exact nomatch h
    · intro h
      cases e : Nat.beq i i0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true e) h
  -- E1: Σ_{i≠i₀} 2·tsum(t_i, P) + |P|·14p = p·|P|·14p
  have E1 : sumF (fun i => if Nat.beq i i0 = true then 0 else tsum (14 * p) (1 + 14 * i) P + tsum (14 * p) (1 + 14 * i) P) p
      + P.length * (14 * p) = p * (P.length * (14 * p)) := by
    have c1 : sumF (fun i => if Nat.beq i i0 = true then 0 else tsum (14 * p) (1 + 14 * i) P + tsum (14 * p) (1 + 14 * i) P) p
        = sumF (fun i => if Nat.beq i i0 = true then 0 else P.length * (14 * p)) p := by
      apply sumF_congr_lt; intro i hip
      cases e : Nat.beq i i0 with
      | true => rfl
      | false =>
        show tsum (14 * p) (1 + 14 * i) P + tsum (14 * p) (1 + 14 * i) P = P.length * (14 * p)
        have hlt : 1 + 14 * i < 14 * p := by
          have h1 : 1 + 14 * i < 14 + 14 * i := Nat.add_lt_add_right (Nat.succ_lt_succ (Nat.succ_pos 12)) _
          have h2 : 14 + 14 * i ≤ 14 * p := by
            have : 14 * (i + 1) ≤ 14 * p := Nat.mul_le_mul_left 14 hip
            rw [show 14 * (i + 1) = 14 + 14 * i by lib_nat] at this; exact this
          exact Nat.lt_of_lt_of_le h1 h2
        exact bal_unit _ _ P hb hlt (unit_t p i i0 hp hpr h14 hip hi h0 ((hne_i i).1 e))
    have r := sumF_replace (fun i => if Nat.beq i i0 = true then 0 else P.length * (14 * p)) (fun _ => P.length * (14 * p)) i0
      (fun k hk => by
        show (if Nat.beq k i0 = true then 0 else _) = _
        rw [(hne_i k).2 hk]; rfl) p hi
    have r' : sumF (fun i => if Nat.beq i i0 = true then 0 else P.length * (14 * p)) p + P.length * (14 * p)
        = sumF (fun _ => P.length * (14 * p)) p + (if Nat.beq i0 i0 = true then 0 else P.length * (14 * p)) := r
    rw [beq_refl'] at r'
    have sc : ∀ n, sumF (fun _ => P.length * (14 * p)) n = n * (P.length * (14 * p)) := by
      intro n; induction n with
      | zero => show 0 = 0 * _; lib_nat
      | succ n ih =>
        show sumF (fun _ => P.length * (14 * p)) n + P.length * (14 * p) = (n + 1) * (P.length * (14 * p))
        rw [ih]; lib_nat
    rw [c1, r', sc]; rfl
  -- Φ₁ elementwise
  have E2 : sumF (fun i => if Nat.beq i i0 = true then 0 else tsum (14 * p) (1 + 14 * i) P) p + P.length * (1 + 14 * i0)
      = P.length * (p + 14 * sumF (fun i => i) p) := by
    have sw : sumF (fun i => if Nat.beq i i0 = true then 0 else tsum (14 * p) (1 + 14 * i) P) p
        = gs (fun x => sumF (fun i => if Nat.beq i i0 = true then 0 else ((1 + 14 * i) * x) % (14 * p)) p) P := by
      rw [← swap]
      apply sumF_congr; intro i
      rw [tsum_gs, gs_ite]
    rw [sw, ← gs_add_const]
    apply gs_const_len
    intro x hxP
    have ⟨k, hk, hk0, e⟩ := hmem x hxP
    subst e
    exact avg_omit p i0 x0 k hi hx (cop_coset p k i0 hp hpr h14 hk hi h0 hk0)
  have E3 := sum_id p
  -- combine: 2|P|·t* = 2|P|·p
  have hsplit : sumF (fun i => if Nat.beq i i0 = true then 0 else tsum (14 * p) (1 + 14 * i) P + tsum (14 * p) (1 + 14 * i) P) p
      = sumF (fun i => if Nat.beq i i0 = true then 0 else tsum (14 * p) (1 + 14 * i) P) p
        + sumF (fun i => if Nat.beq i i0 = true then 0 else tsum (14 * p) (1 + 14 * i) P) p := by
    rw [← sumF_add]; apply sumF_congr; intro i; exact ite_two _ _
  rw [hsplit] at E1
  generalize sumF (fun i => if Nat.beq i i0 = true then 0 else tsum (14 * p) (1 + 14 * i) P) p = F at E1 E2
  generalize sumF (fun i => i) p = S at E2 E3
  generalize P.length = L at E1 E2 hne
  have key : (L + L) * (1 + 14 * i0) = (L + L) * p := by
    apply add_right_cancel' _ _ (F + F + L * (14 * p))
    calc (L + L) * (1 + 14 * i0) + (F + F + L * (14 * p))
        = (F + L * (1 + 14 * i0)) + (F + L * (1 + 14 * i0)) + L * (14 * p) := by lib_nat
      _ = L * (p + 14 * S) + L * (p + 14 * S) + L * (14 * p) := by rw [E2]
      _ = (L + L) * p + 14 * L * (S + S + p) := by lib_nat
      _ = (L + L) * p + 14 * L * (p * p) := by rw [E3]
      _ = (L + L) * p + p * (L * (14 * p)) := by lib_nat
      _ = (L + L) * p + (F + F + L * (14 * p)) := by rw [E1]
  have hL : 0 < L + L := Nat.lt_of_lt_of_le hne (Nat.le_add_right L L)
  have ht := Nat.eq_of_mul_eq_mul_left hL key
  rw [hx] at ht
  exact Nat.eq_of_mul_eq_mul_left hp (by rw [ht]; lib_nat)

def ind (p x : Nat) : Nat := if Nat.beq (x % p) 0 then 1 else 0

theorem gl_gs (g f : Nat → Nat) : ∀ n, gs g (gl f n) = sumF (fun k => g (f k)) n
  | 0 => rfl
  | n + 1 => by
    show g (f n) + gs g (gl f n) = sumF (fun k => g (f k)) n + g (f n)
    rw [gl_gs g f n]; lib_nat

theorem len_pos : ∀ P : List Nat, P.isEmpty = false → 0 < P.length
  | [], h => nomatch h
  | _ :: _, _ => Nat.succ_pos _

/-- **The family F_p is indecomposable** (p prime, gcd(14, p) = 1, x₀ ≠ 1). -/
theorem fam_indec (p i0 x0 : Nat) (hp : 0 < p) (hpr : ∀ d, d ∣ p → d = 1 ∨ d = p) (h14 : Nat.gcd 14 p = 1)
    (hi : i0 < p) (hx : 1 + 14 * i0 = p * x0) (hx1 : x0 ≠ 1) : indec (14 * p) (fam p i0) = true := by
  have h0 : p ∣ 1 + 14 * i0 := ⟨x0, hx⟩
  -- the indicator of the multiples of p sums to 1 over F_p
  have hfk : ∀ k, k < p → ind p ((fun k => if Nat.beq k i0 then 1 + 14 * k + 6 * p else 1 + 14 * k) k)
      = (if Nat.beq k i0 then 1 else 0) := by
    intro k hk
    cases e : Nat.beq k i0 with
    | true =>
      have ek := Nat.eq_of_beq_eq_true e
      subst ek
      show ind p (if Nat.beq k k = true then 1 + 14 * k + 6 * p else 1 + 14 * k) = 1
      rw [e]
      show (if Nat.beq ((1 + 14 * k + 6 * p) % p) 0 = true then 1 else 0) = 1
      have : (1 + 14 * k + 6 * p) % p = 0 := mod_zero p _ hp ⟨x0 + 6, by rw [hx]; lib_nat⟩
      rw [this]; rfl
    | false =>
      show ind p (if Nat.beq k i0 = true then 1 + 14 * k + 6 * p else 1 + 14 * k) = 0
      rw [e]
      show (if Nat.beq ((1 + 14 * k) % p) 0 = true then 1 else 0) = 0
      cases e2 : Nat.beq ((1 + 14 * k) % p) 0 with
      | false => rfl
      | true =>
        exfalso
        have z := Nat.eq_of_beq_eq_true e2
        have ⟨q, hq⟩ := div_mod p hp (1 + 14 * k + 1) (1 + 14 * k) (Nat.lt_succ_self _)
        rw [z, Nat.zero_add] at hq
        have hk0 : k ≠ i0 := fun h => by rw [h, beq_refl'] at e; exact nomatch e
        exact hk0 (idx_unique p k i0 hp h14 hk hi ⟨q, hq⟩ h0)
  have tot : gs (ind p) (fam p i0) = 1 := by
    unfold fam
    rw [gl_gs, sumF_congr_lt _ _ p hfk]
    have r := sumF_replace (fun k => if Nat.beq k i0 = true then 1 else 0) (fun _ => 0) i0 (fun k hk => by
      cases e : Nat.beq k i0 with
      | true => exact absurd (Nat.eq_of_beq_eq_true e) hk
      | false => rfl) p hi
    have r' : sumF (fun k => if Nat.beq k i0 = true then 1 else 0) p + 0 = sumF (fun _ => 0) p + (if Nat.beq i0 i0 = true then 1 else 0) := r
    rw [beq_refl'] at r'
    have z : ∀ n, sumF (fun _ => 0) n = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => show sumF (fun _ => 0) n + 0 = 0; rw [ih]
    rw [z] at r'
    exact r'
  -- a decomposition gives a balanced nonempty part without the multiple of p
  cases hind : indec (14 * p) (fam p i0) with
  | true => rfl
  | false =>
    exfalso
    cases all_false _ (splits (fam p i0)) hind with
    | intro sp hsp =>
      have hpr' := splits_props (fam p i0) sp.1 sp.2 hsp.1
      have hf : (sp.1.isEmpty || sp.2.isEmpty || !(bal (14 * p) sp.1 && bal (14 * p) sp.2)) = false := hsp.2
      have hsum := splits_gs (ind p) (fam p i0) sp.1 sp.2 hsp.1
      rw [tot] at hsum
      cases h1 : sp.1.isEmpty with
      | true => rw [h1] at hf; exact nomatch hf
      | false => cases h2 : sp.2.isEmpty with
        | true => rw [h1, h2] at hf; exact nomatch hf
        | false => cases hA : bal (14 * p) sp.1 with
          | false => rw [h1, h2, hA] at hf; exact nomatch hf
          | true => cases hB : bal (14 * p) sp.2 with
            | false => rw [h1, h2, hA, hB] at hf; exact nomatch hf
            | true =>
              -- the part P with gs ind P = 0
              have part : ∀ P : List Nat, (∀ x, x ∈ P → x ∈ fam p i0) → gs (ind p) P = 0 → P.isEmpty = false →
                  bal (14 * p) P = true → False := by
                intro P hPm hP0 hPne hPb
                apply hx1
                apply coset_part p i0 x0 hp hpr h14 hi hx P (len_pos P hPne) _ hPb
                intro x hxP
                have ⟨k, hk, ek⟩ := gl_mem _ p x (hPm x hxP)
                have hk0 : k ≠ i0 := by
                  intro e
                  have := gs_zero (ind p) P hP0 x hxP
                  rw [← ek, hfk k hk, e, beq_refl'] at this
                  exact nomatch this
                refine ⟨k, hk, hk0, ?_⟩
                rw [← ek]
                show (if Nat.beq k i0 = true then 1 + 14 * k + 6 * p else 1 + 14 * k) = 1 + 14 * k
                cases e : Nat.beq k i0 with
                | true => exact absurd (Nat.eq_of_beq_eq_true e) hk0
                | false => rfl
              cases ea : gs (ind p) sp.1 with
              | zero => exact part sp.1 hpr'.2.1 ea h1 hA
              | succ a =>
                have eb : gs (ind p) sp.2 = 0 := by
                  rw [ea] at hsum
                  cases e2 : gs (ind p) sp.2 with
                  | zero => rfl
                  | succ b =>
                    rw [e2] at hsum
                    exfalso
                    have e3 : (a + b + 1) + 1 = 0 + 1 := by
                      calc (a + b + 1) + 1 = (a + 1) + (b + 1) := by lib_nat
                        _ = 1 := hsum
                    exact Nat.noConfusion (Nat.succ.inj e3)
                exact part sp.2 hpr'.2.2 eb h2 hB

end FamIndec3
#print axioms FamIndec3.splits_gs
#print axioms FamIndec3.tsum_gs
#print axioms FamIndec3.gs_zero
#print axioms FamIndec3.mem_filter'
#print axioms FamIndec3.mem_loop
#print axioms FamIndec3.mem_range'
#print axioms FamIndec3.bal_unit
#print axioms FamIndec3.sumF_add
#print axioms FamIndec3.swap
#print axioms FamIndec3.gs_ite
#print axioms FamIndec3.gs_const_len
#print axioms FamIndec3.gs_add_const
#print axioms FamIndec3.ite_two
#print axioms FamIndec3.coset_part
#print axioms FamIndec3.gl_gs
#print axioms FamIndec3.len_pos
#print axioms FamIndec3.fam_indec
