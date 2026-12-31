/-
  lib/ClassOne.lean — T46 shared library (G1524): norms from roots by descent over small primes (class number one).

  N(x, y) = x² + xy + c·y² with c = c' + 1, B = c' + 3. Data for the small primes q < B: q is inert
  (q ∣ N(x, y) ⇒ q ∣ x, q ∣ y) or q = N(π).
    tabF, tab_inert    finite table check (with %, fast in the kernel) ⇒ q is inert
    descent_all        p prime, B ≤ p, N(a, b) = p·k with 0 < k < B  ⇒  p = N(u, v)      (strong induction on k)
    norm_of_root       p prime, p ∣ t² + t + c  ⇒  p = N(u, v)                         (Thue: N(a, b) = p·k, k < B)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split7
import lib.NatModBridge

namespace LibClassOne
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiB LibNormPiC LibSplit11 LibChi11

def tabF (q c : Nat) : Bool :=
  allB q (fun r => allB q (fun s => !(Nat.beq ((r * r + r * s + c * (s * s)) % q) 0) || (Nat.beq r 0 && Nat.beq s 0)))

theorem allB_ext : ∀ n (f g : Nat → Bool), (∀ i, i < n → f i = g i) → allB n f = allB n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show (allB n f && f n) = (allB n g && g n)
    rw [allB_ext n f g (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

theorem tab_inert {q c : Nat} (hq : 0 < q) (ht : tabF q c = true) :
    ∀ x y : Int, IDv (q : Int) (Nf c x y) → IDv (q : Int) x ∧ IDv (q : Int) y := by
  apply LibSplit7.inert_table hq
  have e : LibSplit7.tabB q c = tabF q c :=
    allB_ext q _ _ (fun r _ => allB_ext q _ _ (fun s _ => by rw [LibNatMod.mod_eq_md hq]))
  rw [e]; exact ht

/-- Small-prime data: inert, or a norm. -/
def Data (c : Nat) (q : Nat) : Prop :=
  (∀ x y : Int, IDv (q : Int) (Nf c x y) → IDv (q : Int) x ∧ IDv (q : Int) y) ∨ (∃ u v : Int, Nf c u v = (q : Int))

theorem lt_of_mul_lt {q k1 k : Nat} (hq : 2 ≤ q) (hk : k = q * k1) (hk0 : 0 < k) : k1 < k := by
  have h1 : 0 < k1 := by
    cases k1 with
    | zero => rw [hk, Nat.mul_zero] at hk0; exact absurd hk0 (Nat.lt_irrefl 0)
    | succ j => exact Nat.zero_lt_succ j
  rw [hk]
  have : 2 * k1 ≤ q * k1 := Nat.mul_le_mul_right k1 hq
  exact Nat.lt_of_lt_of_le (by rw [show 2 * k1 = k1 + k1 by lib_nat]; exact Nat.lt_add_of_pos_right h1) this

theorem descent_all (c' B : Nat) (hdata : ∀ q, LibPrimePow.Prime q → q < B → Data (c' + 1) q)
    {p : Nat} (hP : LibPrimePow.Prime p) (hpB : B ≤ p) :
    ∀ K k, k ≤ K → 0 < k → k < B → ∀ a b : Int, Nf (c' + 1) a b = (p : Int) * (k : Int) →
      ∃ u v : Int, Nf (c' + 1) u v = (p : Int)
  | 0, k, hkK, hk0, _, _, _, _ => absurd (Nat.lt_of_lt_of_le hk0 hkK) (Nat.lt_irrefl 0)
  | K + 1, k, hkK, hk0, hkB, a, b, hN => by
    cases (show k = 1 ∨ 2 ≤ k from by
      cases k with
      | zero => exact absurd hk0 (Nat.lt_irrefl 0)
      | succ j => cases j with
        | zero => exact Or.inl rfl
        | succ i => exact Or.inr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i)))) with
    | inl h1 => subst h1; exact ⟨a, b, by rw [hN]; show (p : Int) * 1 = (p : Int); lib_int⟩
    | inr h2 =>
      obtain ⟨q, hq, ⟨k1, hk1⟩⟩ := LibPrimePow.exists_prime_dvd k k (Nat.le_refl k) h2
      have hq1 : 1 < q := hq.1
      have hq2 : 2 ≤ q := hq1
      have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hq1
      have hqk : q ≤ k := LibPrimePow.le_of_dvd hk0 ⟨k1, hk1⟩
      have hqB : q < B := Nat.lt_of_le_of_lt hqk hkB
      have hqp : q ≠ p := fun e => Nat.lt_irrefl p (Nat.lt_of_lt_of_le (e ▸ hqB) hpB)
      have hk1lt : k1 < k := lt_of_mul_lt hq2 hk1 hk0
      have hN' : Nf (c' + 1) a b = (q : Int) * ((p : Int) * (k1 : Int)) := by
        rw [hN, hk1]; show (p : Int) * ((q : Int) * (k1 : Int)) = _; lib_int
      have hqN : IDv (q : Int) (Nf (c' + 1) a b) := ⟨(p : Int) * (k1 : Int), hN'⟩
      cases hdata q hq hqB with
      | inl hI =>
        obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := hI a b hqN
        rw [ha', hb', Nf_smul] at hN'
        have e1 : (q : Int) * Nf (c' + 1) a' b' = (p : Int) * (k1 : Int) :=
          cancel_int (natCast_ne hq0) (by rw [← hN']; lib_int)
        cases euclid_int hq.2 ⟨Nf (c' + 1) a' b', e1.symm⟩ with
        | inl hqp' =>
          have hd : q ∣ p := idv_natAbs hqp'
          cases hP.2 q hd with
          | inl e => exact absurd (e ▸ hq1) (Nat.lt_irrefl 1)
          | inr e => exact absurd e hqp
        | inr hqk1 =>
          obtain ⟨k2, hk2⟩ := idv_natAbs (p := q) (z := (k1 : Int)) hqk1
          have hk2' : k1 = q * k2 := hk2
          have hk20 : 0 < k1 := by
            cases k1 with
            | zero => rw [hk1, Nat.mul_zero] at hk0; exact absurd hk0 (Nat.lt_irrefl 0)
            | succ j => exact Nat.zero_lt_succ j
          have hk2lt : k2 < k1 := lt_of_mul_lt hq2 hk2' hk20
          have hk20' : 0 < k2 := by
            cases k2 with
            | zero => rw [hk2', Nat.mul_zero] at hk20; exact absurd hk20 (Nat.lt_irrefl 0)
            | succ j => exact Nat.zero_lt_succ j
          have e2 : Nf (c' + 1) a' b' = (p : Int) * (k2 : Int) := by
            apply cancel_int (natCast_ne hq0)
            rw [e1, hk2']; show (p : Int) * ((q : Int) * (k2 : Int)) = _; lib_int
          exact descent_all c' B hdata hP hpB K k2
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_trans hk2lt hk1lt) hkK)) hk20'
            (Nat.lt_trans (Nat.lt_trans hk2lt hk1lt) hkB) a' b' e2
      | inr hS =>
        obtain ⟨u, v, huv⟩ := hS
        have hk10 : 0 < k1 := by
          cases k1 with
          | zero => rw [hk1, Nat.mul_zero] at hk0; exact absurd hk0 (Nat.lt_irrefl 0)
          | succ j => exact Nat.zero_lt_succ j
        have hcov := cover (c' := c') huv hq0 hq1 hq.2 hqN
        have hdesc : ∃ x' y' : Int, Nf (c' + 1) x' y' = (p : Int) * (k1 : Int) := by
          cases hcov with
          | inl hA => exact descent (c' + 1) huv hq0 hA hN'
          | inr hB =>
            have huv' : Nf (c' + 1) (u + v) (-v) = (q : Int) := by rw [← huv]; unfold Nf; lib_int
            exact descent (c' + 1) huv' hq0 hB hN'
        obtain ⟨x', y', hxy⟩ := hdesc
        exact descent_all c' B hdata hP hpB K k1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hk1lt hkK)) hk10
          (Nat.lt_trans hk1lt hkB) x' y' hxy

theorem lt_c {p k c : Nat} (h : p * k < p * c) : k < c := by
  cases Nat.lt_or_ge k c with
  | inl h' => exact h'
  | inr h' => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left p h')) (Nat.lt_irrefl _)

theorem norm_of_root (c' : Nat) (hdata : ∀ q, LibPrimePow.Prime q → q < c' + 3 → Data (c' + 1) q)
    {p : Nat} (hP : LibPrimePow.Prime p) (t : Nat) (ht : IDv (p : Int) ((t : Int) * t + t + ((c' + 1 : Nat) : Int))) :
    ∃ u v : Int, Nf (c' + 1) u v = (p : Int) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases Nat.lt_or_ge p (c' + 3) with
  | inl hlt =>
    cases hdata p hP hlt with
    | inr hS => exact hS
    | inl hI =>
      exfalso
      have h1 := (hI (t : Int) 1 (LibNormPiC.idv_eq ht (by unfold Nf; lib_int))).2
      have hd : p ∣ 1 := idv_natAbs h1
      exact Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le hP.1 (LibPrimePow.le_of_dvd (by decide) hd))
  | inr hge =>
    obtain ⟨a, b, hne, ha, hb, hd⟩ := LibThue.thue p t hp0
    have hs := LibISqrt.isqrt_spec p
    generalize LibISqrt.isqrt p = s at hs ha hb
    have hN : IDv (p : Int) (Nf (c' + 1) a b) := idv_eq (idv_lin hd ht (a + (t : Int) * b + b) (b * b)) (by
      unfold Nf; lib_int)
    have i4 : 4 * Nf (c' + 1) a b = (((2 * a + b).natAbs * (2 * a + b).natAbs + (4 * c' + 3) * (b.natAbs * b.natAbs) : Nat) : Int) := by
      show _ = (((2 * a + b).natAbs * (2 * a + b).natAbs : Nat) : Int) + (4 * (c' : Int) + 3) * ((b.natAbs * b.natAbs : Nat) : Int)
      rw [← sq_natAbs, ← sq_natAbs]; unfold Nf; show 4 * (a * a + a * b + ((c' : Int) + 1) * (b * b)) = _; lib_int
    obtain ⟨M, hM⟩ := nat_of_four i4
    rw [hM] at i4 hN
    have n4 := Int.ofNat.inj i4
    have i2 : ((2 * M + (a - b).natAbs * (a - b).natAbs : Nat) : Int)
        = ((3 * (a.natAbs * a.natAbs) + (2 * c' + 3) * (b.natAbs * b.natAbs) : Nat) : Int) := by
      show 2 * (M : Int) + (((a - b).natAbs * (a - b).natAbs : Nat) : Int)
        = 3 * ((a.natAbs * a.natAbs : Nat) : Int) + (2 * (c' : Int) + 3) * ((b.natAbs * b.natAbs : Nat) : Int)
      rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← hM]; unfold Nf
      show 2 * (a * a + a * b + ((c' : Int) + 1) * (b * b)) + _ = _; lib_int
    have n2 := Int.ofNat.inj i2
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
    have hMB : M < p * (c' + 3) := by
      have b1 : 2 * M ≤ (2 * c' + 6) * (s * s) := Nat.le_trans (Nat.le_add_right _ _) (by
        rw [n2, show (2 * c' + 6) * (s * s) = 3 * (s * s) + (2 * c' + 3) * (s * s) by lib_nat]
        exact Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.mul_le_mul ha ha)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hb)))
      have b2 : 2 * M < 2 * (p * (c' + 3)) := Nat.lt_of_le_of_lt b1 (by
        rw [show 2 * (p * (c' + 3)) = (2 * c' + 6) * p by lib_nat]
        exact Nat.mul_lt_mul_of_pos_left hsp (Nat.succ_le_succ (Nat.zero_le _)))
      cases Nat.lt_or_ge M (p * (c' + 3)) with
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
            rw [e, show (2 * a + b).natAbs * (2 * a + b).natAbs + (4 * c' + 3) * (w + 1)
              = ((2 * a + b).natAbs * (2 * a + b).natAbs + (4 * c' + 3) * w + 4 * c' + 2) + 1 by lib_nat] at n4
            exact Nat.noConfusion n4
        have b0 := natAbs_zero (LibTwoSqUniq.zero_of_sq _ hb0)
        rw [hb0, show (2 * a + b).natAbs * (2 * a + b).natAbs + (4 * c' + 3) * 0 = (2 * a + b).natAbs * (2 * a + b).natAbs by lib_nat] at n4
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
    have hkB : k < c' + 3 := lt_c (by rw [← show M = p * k from hk]; exact hMB)
    have hk0 : 0 < k := by
      cases k with
      | zero => rw [show M = p * 0 from hk, Nat.mul_zero] at hM0; exact absurd hM0 (Nat.lt_irrefl 0)
      | succ j => exact Nat.zero_lt_succ j
    have hMk : Nf (c' + 1) a b = (p : Int) * (k : Int) := by rw [hM, show M = p * k from hk]; rfl
    exact descent_all c' (c' + 3) hdata hP hge k k (Nat.le_refl k) hk0 hkB a b hMk

end LibClassOne

#print axioms LibClassOne.tab_inert
#print axioms LibClassOne.lt_of_mul_lt
#print axioms LibClassOne.descent_all
#print axioms LibClassOne.norm_of_root

#print axioms LibClassOne.allB_ext
#print axioms LibClassOne.lt_c
