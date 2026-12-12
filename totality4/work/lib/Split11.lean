/-
  lib/Split11.lean — T46 shared library (G1520b): split primes of ℚ(√−11) are norms.

    nat_of_four      4N = X (X : Nat) ⇒ N is a natural number
    descent          π ∣ w, N(π) = q, N(w) = q·m  ⇒  m is a norm
    int_parity       every integer is 2k or 2k + 1
    two_inert        c odd: 2 ∣ x² + xy + c·y² ⇒ 2 ∣ x, 2 ∣ y
    pi_of_root11     p odd prime, p ∣ t² + t + 3  ⇒  p = x² + xy + 3y²   (Thue, then descent at 2, 3, 4)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Thue
import lib.PrimeBridge

namespace LibSplit11
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiB LibNormPiC

theorem nat_of_four {N : Int} {X : Nat} (h : 4 * N = (X : Int)) : ∃ M : Nat, N = (M : Int) := by
  cases N with
  | ofNat m => exact ⟨m, rfl⟩
  | negSucc m =>
    have e : (4 : Int) * Int.negSucc m = Int.negSucc (4 * m + 3) := by
      show Int.negOfNat (4 * (m + 1)) = _
      rw [show 4 * (m + 1) = (4 * m + 3) + 1 by lib_nat]; rfl
    rw [e] at h; exact Int.noConfusion h

theorem descent (c : Nat) {u v x y : Int} {q : Nat} {m : Int} (hq : Nf c u v = (q : Int)) (hq0 : 0 < q)
    (hpi : piB c u v q x y = true) (hN : Nf c x y = (q : Int) * m) : ∃ x' y' : Int, Nf c x' y' = m := by
  have hqI := natCast_ne hq0
  obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split hpi
  have a1 := idv_dvI hq0 (dB_true h1)
  have a2 := idv_dvI hq0 (dB_true h2)
  refine ⟨dvI q (mulO c (u + v) (-v) x y).1, dvI q (mulO c (u + v) (-v) x y).2, ?_⟩
  have e := N_mul c (u + v) (-v) x y
  rw [a1, a2, Nf_smul, N_conj, hq, hN] at e
  generalize Nf c (dvI q (mulO c (u + v) (-v) x y).1) (dvI q (mulO c (u + v) (-v) x y).2) = Z at e ⊢
  exact cancel_int hqI (cancel_int hqI (by rw [show (q : Int) * ((q : Int) * Z) = (q : Int) * (q : Int) * Z by lib_int, e]))

theorem int_parity : ∀ a : Int, ∃ k : Int, a = 2 * k ∨ a = 2 * k + 1
  | Int.ofNat m => by
    have s := spec 2 m
    have hr := md_lt (n := 2) (by decide) m
    generalize dv 2 m = q at s
    generalize md 2 m = r at s hr
    match r, hr with
    | 0, _ => exact ⟨(q : Int), Or.inl (by rw [s]; show ((2 * q + 0 : Nat) : Int) = 2 * (q : Int); rfl)⟩
    | 1, _ => exact ⟨(q : Int), Or.inr (by rw [s]; rfl)⟩
    | r + 2, h => exact absurd h (fun h' => Nat.lt_irrefl 2 (Nat.lt_of_le_of_lt (Nat.le_add_left 2 r) h'))
  | Int.negSucc m => by
    have s := spec 2 (m + 1)
    have hr := md_lt (n := 2) (by decide) (m + 1)
    generalize dv 2 (m + 1) = q at s
    generalize md 2 (m + 1) = r at s hr
    have e : Int.negSucc m = -(((m + 1 : Nat) : Int)) := rfl
    rw [e, s]
    match r, hr with
    | 0, _ => exact ⟨-(q : Int), Or.inl (by show -((2 : Int) * (q : Int) + 0) = _; lib_int)⟩
    | 1, _ => exact ⟨-(q : Int) - 1, Or.inr (by show -((2 : Int) * (q : Int) + 1) = _; lib_int)⟩
    | r + 2, h => exact absurd h (fun h' => Nat.lt_irrefl 2 (Nat.lt_of_le_of_lt (Nat.le_add_left 2 r) h'))

theorem not_two_odd (X : Int) : ¬ IDv (2 : Int) (2 * X + 1) := fun ⟨Y, hY⟩ => by
  have h : IDv ((2 : Nat) : Int) 1 := ⟨Y - X, by
    have e : (1 : Int) = 2 * Y - 2 * X := by rw [← hY]; lib_int
    rw [e]; show _ = (2 : Int) * (Y - X); lib_int⟩
  have h2 := LibGcd.dvd_one' (idv_natAbs h)
  exact Nat.noConfusion (Nat.succ.inj h2)

theorem two_inert (c'' : Nat) {a b : Int} (h : IDv (2 : Int) (Nf (2 * c'' + 1) a b)) : IDv (2 : Int) a ∧ IDv (2 : Int) b := by
  obtain ⟨k, hk | hk⟩ := int_parity a <;> obtain ⟨l, hl | hl⟩ := int_parity b
  · exact ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
  · exfalso; apply not_two_odd (2 * k * k + 2 * k * l + k + 2 * (2 * (c'' : Int) + 1) * l * l + 2 * (2 * (c'' : Int) + 1) * l + (c'' : Int))
    rw [hk, hl] at h; unfold Nf at h
    have e : Nf (2 * c'' + 1) (2 * k) (2 * l + 1) = 2 * (2 * k * k + 2 * k * l + k + 2 * (2 * (c'' : Int) + 1) * l * l + 2 * (2 * (c'' : Int) + 1) * l + (c'' : Int)) + 1 := by
      unfold Nf; show _ + (2 * (c'' : Int) + 1) * _ = _; lib_int
    unfold Nf at e; rw [← e]; exact h
  · exfalso; apply not_two_odd (2 * k * k + 2 * k + 2 * k * l + l + 2 * (2 * (c'' : Int) + 1) * l * l)
    rw [hk, hl] at h
    have e : Nf (2 * c'' + 1) (2 * k + 1) (2 * l) = 2 * (2 * k * k + 2 * k + 2 * k * l + l + 2 * (2 * (c'' : Int) + 1) * l * l) + 1 := by
      unfold Nf; show _ + (2 * (c'' : Int) + 1) * _ = _; lib_int
    rw [← e]; exact h
  · exfalso; apply not_two_odd (2 * k * k + 3 * k + 2 * k * l + l + 2 * (2 * (c'' : Int) + 1) * l * l + 2 * (2 * (c'' : Int) + 1) * l + (c'' : Int) + 1)
    rw [hk, hl] at h
    have e : Nf (2 * c'' + 1) (2 * k + 1) (2 * l + 1) = 2 * (2 * k * k + 3 * k + 2 * k * l + l + 2 * (2 * (c'' : Int) + 1) * l * l + 2 * (2 * (c'' : Int) + 1) * l + (c'' : Int) + 1) + 1 := by
      unfold Nf; show _ + (2 * (c'' : Int) + 1) * _ = _; lib_int
    rw [← e]; exact h

theorem natAbs_zero : ∀ {z : Int}, z.natAbs = 0 → z = 0
  | Int.ofNat 0, _ => rfl
  | Int.ofNat (_ + 1), h => Nat.noConfusion h
  | Int.negSucc _, h => Nat.noConfusion h

theorem lt_five {p k : Nat} (h : p * k < p * 5) : k < 5 := by
  cases Nat.lt_or_ge k 5 with
  | inl h' => exact h'
  | inr h' => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left p h')) (Nat.lt_irrefl _)

theorem pi_of_root11 {p : Nat} (hP : LibPrimePow.Prime p) (hp2 : ¬ p ∣ 2) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 3)) : ∃ u v : Int, Nf 3 u v = (p : Int) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  obtain ⟨a, b, hne, ha, hb, hd⟩ := LibThue.thue p t hp0
  have hs := LibISqrt.isqrt_spec p
  generalize LibISqrt.isqrt p = s at hs ha hb
  have hN : IDv (p : Int) (Nf 3 a b) := idv_eq (idv_lin hd ht (a + (t : Int) * b + b) (b * b)) (by
    unfold Nf; show a * a + a * b + 3 * (b * b) = _; lib_int)
  have i4 : 4 * Nf 3 a b = (((2 * a + b).natAbs * (2 * a + b).natAbs + 11 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show _ = (((2 * a + b).natAbs * (2 * a + b).natAbs : Nat) : Int) + 11 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs]; unfold Nf; show 4 * (a * a + a * b + 3 * (b * b)) = _; lib_int
  obtain ⟨M, hM⟩ := nat_of_four i4
  rw [hM] at i4 hN
  have n4 := Int.ofNat.inj i4
  have i2 : ((2 * M + (a - b).natAbs * (a - b).natAbs : Nat) : Int) = ((3 * (a.natAbs * a.natAbs) + 7 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show 2 * (M : Int) + (((a - b).natAbs * (a - b).natAbs : Nat) : Int) = 3 * ((a.natAbs * a.natAbs : Nat) : Int) + 7 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← hM]; unfold Nf; show 2 * (a * a + a * b + 3 * (b * b)) + _ = _; lib_int
  have n2 := Int.ofNat.inj i2
  -- s² < p
  have hsp : s * s < p := by
    cases Nat.lt_or_ge (s * s) p with
    | inl h => exact h
    | inr h =>
      exfalso
      have e : s * s = p := Nat.le_antisymm hs.1 h
      cases hP.2 s ⟨s, e.symm⟩ with
      | inl h1 => rw [h1] at e; rw [← e] at hP; exact Nat.lt_irrefl 1 hP.1
      | inr h1 =>
        rw [h1] at e
        have : p = 1 := Nat.eq_of_mul_eq_mul_left hp0 (by rw [e]; lib_nat)
        rw [this] at hP; exact Nat.lt_irrefl 1 hP.1
  have hM5 : M < p * 5 := by
    have b1 : 2 * M ≤ 10 * (s * s) := Nat.le_trans (Nat.le_add_right _ _) (by
      rw [n2, show 10 * (s * s) = 3 * (s * s) + 7 * (s * s) by lib_nat]
      exact Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.mul_le_mul ha ha)) (Nat.mul_le_mul_left 7 (Nat.mul_le_mul hb hb)))
    have b2 : 2 * M < 2 * (p * 5) := Nat.lt_of_le_of_lt b1 (by
      rw [show 2 * (p * 5) = 10 * p by lib_nat]; exact Nat.mul_lt_mul_of_pos_left hsp (by decide))
    cases Nat.lt_or_ge M (p * 5) with
    | inl h => exact h
    | inr h => exact absurd (Nat.lt_of_lt_of_le b2 (Nat.mul_le_mul_left 2 h)) (Nat.lt_irrefl _)
  have hM0 : 0 < M := by
    cases M with
    | succ m => exact Nat.zero_lt_succ m
    | zero =>
      exfalso
      have z : (4 * 0 : Nat) = 0 := rfl
      rw [z] at n4
      have hb0 : b.natAbs * b.natAbs = 0 := by
        cases e : b.natAbs * b.natAbs with
        | zero => rfl
        | succ w =>
          rw [e, show (2 * a + b).natAbs * (2 * a + b).natAbs + 11 * (w + 1)
            = ((2 * a + b).natAbs * (2 * a + b).natAbs + 11 * w + 10) + 1 by lib_nat] at n4
          exact Nat.noConfusion n4
      have b0 := natAbs_zero (LibTwoSqUniq.zero_of_sq _ hb0)
      rw [hb0, show (2 * a + b).natAbs * (2 * a + b).natAbs + 11 * 0 = (2 * a + b).natAbs * (2 * a + b).natAbs by lib_nat] at n4
      have a0 := natAbs_zero (LibTwoSqUniq.zero_of_sq _ n4.symm)
      rw [b0] at a0 hne
      have : a = 0 := by
        have h2a : (2 : Int) * a = 0 := by rw [← a0]; lib_int
        cases LibInt.int_noZD 2 a h2a with
        | inl h => exact absurd h (natCast_ne (p := 2) (by decide))
        | inr h => exact h
      cases hne with
      | inl h => exact h this
      | inr h => exact h rfl
  obtain ⟨k, hk⟩ := idv_natAbs hN
  have hk5 : k < 5 := lt_five (by rw [← show M = p * k from hk]; exact hM5)
  have hMk : Nf 3 a b = (p : Int) * (k : Int) := by rw [hM, show M = p * k from hk]; rfl
  match k, hk5, hMk with
  | 0, _, h0 => exfalso; rw [show M = p * 0 from hk, Nat.mul_zero] at hM0; exact Nat.lt_irrefl 0 hM0
  | 1, _, h1 =>
    have h1 : Nf 3 a b = (p : Int) * 1 := h1
    exact ⟨a, b, by rw [h1]; lib_int⟩
  | 2, _, h2 =>
    have h2 : Nf 3 a b = (p : Int) * 2 := h2
    exfalso
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := two_inert 1 (a := a) (b := b) ⟨(p : Int), by rw [h2]; lib_int⟩
    rw [ha', hb', Nf_smul] at h2
    have e : (2 : Int) * (2 * Nf 3 a' b') = 2 * (p : Int) := by
      rw [show (2 : Int) * (2 * Nf 3 a' b') = 2 * 2 * Nf 3 a' b' by lib_int, h2]; lib_int
    have e2 := cancel_int (natCast_ne (p := 2) (by decide)) e
    have h2p : (2 : Nat) ∣ p := idv_natAbs ⟨Nf 3 a' b', e2.symm⟩
    cases hP.2 2 h2p with
    | inl h => exact Nat.noConfusion (Nat.succ.inj h)
    | inr h => exact hp2 ⟨1, by rw [← h]⟩
  | 3, _, h3 =>
    have h3 : Nf 3 a b = (p : Int) * 3 := h3
    have h3P : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
    have hq : Nf (2 + 1) 0 1 = ((3 : Nat) : Int) := by unfold Nf; rfl
    have hc := cover (c' := 2) (u := 0) (v := 1) (p := 3) hq (by decide) h3P.1 h3P.2
      ⟨(p : Int), by show Nf 3 a b = 3 * (p : Int); rw [h3]; lib_int⟩
    cases hc with
    | inl hA => exact descent 3 hq (by decide) hA (by show Nf 3 a b = 3 * (p : Int); rw [h3]; lib_int)
    | inr hB =>
      have hq' : Nf 3 (0 + 1) (-1) = ((3 : Nat) : Int) := by unfold Nf; rfl
      exact descent 3 hq' (by decide) hB (by show Nf 3 a b = 3 * (p : Int); rw [h3]; lib_int)
  | 4, _, h4 =>
    have h4 : Nf 3 a b = (p : Int) * 4 := h4
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := two_inert 1 (a := a) (b := b) ⟨2 * (p : Int), by rw [h4]; lib_int⟩
    rw [ha', hb', Nf_smul] at h4
    exact ⟨a', b', cancel_int (p := 4) (natCast_ne (p := 4) (by decide)) (by rw [show (4 : Int) * Nf 3 a' b' = 2 * 2 * Nf 3 a' b' by lib_int, h4]; lib_int)⟩
  | k + 5, h, _ => exact absurd h (fun h' => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) h'))

end LibSplit11

#print axioms LibSplit11.nat_of_four
#print axioms LibSplit11.descent
#print axioms LibSplit11.int_parity
#print axioms LibSplit11.not_two_odd
#print axioms LibSplit11.two_inert
#print axioms LibSplit11.natAbs_zero
#print axioms LibSplit11.lt_five
#print axioms LibSplit11.pi_of_root11
