/-
  lang/Val — T43, cycle 479: r-adic valuations without a valuation function (step V1 of the general-modulus Dirichlet plan).

    split        n ≥ 1 ⇒ n = r^v · m with r ∤ m        (r ≥ 2; descent on n)
    split_uniq   r^v · m = r^w · m′, r ∤ m, r ∤ m′ ⇒ v = w
    ndv_mul      r prime, r ∤ a, r ∤ b ⇒ r ∤ a·b      (FTAChain.euclid_core)
    ppow_cancel  r prime, r ∤ c, r^k | c·X ⇒ r^k | X
    dv_of_local  V3: every prime power dividing A divides D ⇒ A | D   (descent on the least prime factor)
  So v_r(n) is the v of split, and v_r(ab) = v_r(a) + v_r(b) for r prime.
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.TwoPrimeInf

namespace Val

open FTAChain

theorem split (r' : Nat) : ∀ fuel n, n ≤ fuel → 1 ≤ n →
    ∃ v m, n = (r' + 1 + 1) ^ v * m ∧ (Dv (r' + 1 + 1) m → False)
  | 0, _, h, h1 => absurd (Nat.le_trans h1 h) (Nat.not_succ_le_zero 0)
  | fuel + 1, n, h, h1 => by
    rcases dv_dec (r' + 1) n with ⟨c, hc⟩ | hn
    · have hc1 : 1 ≤ c := by
        match c, hc with
        | 0, hc => rw [hc, Nat.zero_mul] at h1; exact absurd h1 (Nat.not_succ_le_zero 0)
        | k + 1, _ => exact Nat.le_add_left 1 k
      obtain ⟨c', hc'⟩ := Cheb.le_dest2 1 c hc1
      have hcn : c + 1 ≤ n := by
        rw [hc, ← hc']
        show c' + 1 + 1 ≤ (c' + 1) * (r' + 1 + 1)
        have hX : 1 ≤ (c' + 1) * r' + (c' + 1) := Nat.le_trans (Nat.le_add_left 1 c') (Nat.le_add_left (c' + 1) ((c' + 1) * r'))
        exact Nat.le_trans (Nat.add_le_add_left hX (c' + 1)) (Nat.le_of_eq (by lib_nat))
      have hcf : c ≤ fuel := Nat.le_of_succ_le_succ (Nat.le_trans hcn h)
      obtain ⟨v, m, hvm, hm⟩ := split r' fuel c hcf hc1
      exact ⟨v + 1, m, by rw [hc, hvm]; show _ = (r' + 1 + 1) ^ v * (r' + 1 + 1) * m; lib_nat, hm⟩
    · exact ⟨0, n, by show n = 1 * n; lib_nat, hn⟩

theorem split_uniq (r' : Nat) : ∀ v w m m', (r' + 1 + 1) ^ v * m = (r' + 1 + 1) ^ w * m' →
    (Dv (r' + 1 + 1) m → False) → (Dv (r' + 1 + 1) m' → False) → v = w
  | 0, 0, _, _, _, _, _ => rfl
  | 0, w + 1, m, m', h, hm, _ => absurd ⟨(r' + 1 + 1) ^ w * m', by
      rw [show m = (r' + 1 + 1) ^ 0 * m by show m = 1 * m; lib_nat, h]; show (r' + 1 + 1) ^ w * (r' + 1 + 1) * m' = _; lib_nat⟩ hm
  | v + 1, 0, m, m', h, _, hm' => absurd ⟨(r' + 1 + 1) ^ v * m, by
      rw [show m' = (r' + 1 + 1) ^ 0 * m' by show m' = 1 * m'; lib_nat, ← h]; show (r' + 1 + 1) ^ v * (r' + 1 + 1) * m = _; lib_nat⟩ hm'
  | v + 1, w + 1, m, m', h, hm, hm' => by
    have h' : (r' + 1) * ((r' + 1 + 1) ^ v * m) + ((r' + 1 + 1) ^ v * m) = (r' + 1) * ((r' + 1 + 1) ^ w * m') + ((r' + 1 + 1) ^ w * m') := by
      have e1 : (r' + 1 + 1) ^ (v + 1) * m = (r' + 1) * ((r' + 1 + 1) ^ v * m) + ((r' + 1 + 1) ^ v * m) := by
        show (r' + 1 + 1) ^ v * (r' + 1 + 1) * m = _; lib_nat
      have e2 : (r' + 1 + 1) ^ (w + 1) * m' = (r' + 1) * ((r' + 1 + 1) ^ w * m') + ((r' + 1 + 1) ^ w * m') := by
        show (r' + 1 + 1) ^ w * (r' + 1 + 1) * m' = _; lib_nat
      rw [← e1, ← e2]; exact h
    have h2 : (r' + 1 + 1) * ((r' + 1 + 1) ^ v * m) = (r' + 1 + 1) * ((r' + 1 + 1) ^ w * m') := by
      rw [show (r' + 1 + 1) * ((r' + 1 + 1) ^ v * m) = (r' + 1) * ((r' + 1 + 1) ^ v * m) + ((r' + 1 + 1) ^ v * m) by lib_nat, h']; lib_nat
    rw [split_uniq r' v w m m' (mul_cancel (r' + 1) _ _ h2) hm hm']

theorem ndv_mul (j a b : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (ha : Dv (j + 1 + 1) a → False) (hb : Dv (j + 1 + 1) b → False) : Dv (j + 1 + 1) (a * b) → False := by
  intro h
  match a, ha, h with
  | 0, ha, _ => exact ha ⟨0, by lib_nat⟩
  | a' + 1, ha, h =>
    rcases euclid_core j a' b hpr h with e | e
    · exact ha e
    · exact hb e

/-- r^(k+1) | r·Y ⇒ r^k | Y. -/
theorem dv_cancel (r' k Y : Nat) (h : Dv ((r' + 1 + 1) ^ (k + 1)) ((r' + 1 + 1) * Y)) : Dv ((r' + 1 + 1) ^ k) Y := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, mul_cancel (r' + 1) _ _ ?_⟩
  rw [hc]; show c * ((r' + 1 + 1) ^ k * (r' + 1 + 1)) = (r' + 1 + 1) * (c * ((r' + 1 + 1) ^ k)); generalize (r' + 1 + 1) ^ k = P; lib_nat

/-- r prime, r ∤ c, r^k | c·X ⇒ r^k | X. -/
theorem ppow_cancel (j c : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hc : Dv (j + 1 + 1) c → False) :
    ∀ k X, Dv ((j + 1 + 1) ^ k) (c * X) → Dv ((j + 1 + 1) ^ k) X
  | 0, X, _ => ⟨X, by show X = X * 1; lib_nat⟩
  | k + 1, X, h => by
    have h1 : Dv (j + 1 + 1) (c * X) := dv_trans _ _ _ ⟨(j + 1 + 1) ^ k, by show (j + 1 + 1) ^ k * (j + 1 + 1) = _; rfl⟩ h
    have hX : Dv (j + 1 + 1) X := by
      match c, hc, h1 with
      | 0, hc, _ => exact absurd ⟨0, by lib_nat⟩ hc
      | c' + 1, hc, h1 =>
        rcases euclid_core j c' X hpr h1 with e | e
        · exact absurd e hc
        · exact e
    obtain ⟨X1, hX1⟩ := hX
    have h2 : Dv ((j + 1 + 1) ^ (k + 1)) ((j + 1 + 1) * (c * X1)) := by
      rw [show (j + 1 + 1) * (c * X1) = c * X by rw [hX1]; lib_nat]; exact h
    have h3 := ppow_cancel j c hpr hc k X1 (dv_cancel j k _ h2)
    obtain ⟨q, hq⟩ := h3
    exact ⟨q, by rw [hX1, hq]; show _ = q * ((j + 1 + 1) ^ k * (j + 1 + 1)); lib_nat⟩

theorem lt_mul2 (q l : Nat) (hq : 1 ≤ q) : q + 1 ≤ q * (l + 1 + 1) := by
  obtain ⟨q', hq'⟩ := Cheb.le_dest2 1 q hq
  rw [← hq']
  have hX : 1 ≤ (q' + 1) * l + (q' + 1) := Nat.le_trans (Nat.le_add_left 1 q') (Nat.le_add_left (q' + 1) ((q' + 1) * l))
  exact Nat.le_trans (Nat.add_le_add_left hX (q' + 1)) (Nat.le_of_eq (by lib_nat))

theorem pos_of_mul (q d A : Nat) (h : A = q * d) (hA : 1 ≤ A) : 1 ≤ q := by
  match q, h with
  | 0, h => rw [h, Nat.zero_mul] at hA; exact absurd hA (Nat.not_succ_le_zero 0)
  | k + 1, _ => exact Nat.le_add_left 1 k

theorem pow1 (a : Nat) : a ^ 1 = a := by show 1 * a = a; lib_nat

/-- **V3**: if every prime power dividing A divides D, then A | D. -/
theorem dv_of_local : ∀ fuel A D, A ≤ fuel → 1 ≤ A →
    (∀ j k, (∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) → Dv ((j + 1 + 1) ^ k) A → Dv ((j + 1 + 1) ^ k) D) → Dv A D
  | 0, _, _, h, h1, _ => absurd (Nat.le_trans h1 h) (Nat.not_succ_le_zero 0)
  | fuel + 1, A, D, h, h1, hloc => by
    match A, h, h1, hloc with
    | 0, _, h1, _ => exact absurd h1 (Nat.not_succ_le_zero 0)
    | 1, _, _, _ => exact ⟨D, by show D = D * 1; lib_nat⟩
    | n + 1 + 1, h, _, hloc =>
      obtain ⟨l, hl, hmin⟩ := lp_exists n
      have hpr := lp_prime _ l hl hmin
      obtain ⟨A1, hA1⟩ := hl
      have hlD : Dv (l + 1 + 1) D := by
        have e := hloc l 1 hpr ⟨A1, by rw [pow1]; exact hA1⟩
        rw [pow1] at e; exact e
      obtain ⟨D1, hD1⟩ := hlD
      have hA1p : 1 ≤ A1 := pos_of_mul A1 (l + 1 + 1) (n + 1 + 1) hA1 (Nat.le_add_left 1 (n + 1))
      have hA1f : A1 ≤ fuel := by
        have e := lt_mul2 A1 l hA1p
        rw [← hA1] at e
        exact Nat.le_of_succ_le_succ (Nat.le_trans e h)
      have hloc1 : ∀ j k, (∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) → Dv ((j + 1 + 1) ^ k) A1 → Dv ((j + 1 + 1) ^ k) D1 := by
        intro j k hj hk
        cases Nat.decEq j l with
        | isTrue e =>
          rw [e] at hj hk ⊢
          obtain ⟨c, hc⟩ := hk
          apply dv_cancel l k D1
          rw [show (l + 1 + 1) * D1 = D by rw [hD1]; lib_nat]
          exact hloc l (k + 1) hpr ⟨c, by rw [hA1, hc]; show _ = c * ((l + 1 + 1) ^ k * (l + 1 + 1)); lib_nat⟩
        | isFalse e =>
          have hjl : Dv (j + 1 + 1) (l + 1 + 1) → False := fun hd => by
            rcases hpr _ hd with e1 | e1
            · exact Nat.noConfusion (Nat.succ.inj e1)
            · exact e (Nat.succ.inj (Nat.succ.inj e1))
          apply ppow_cancel j (l + 1 + 1) hj hjl k D1
          rw [show (l + 1 + 1) * D1 = D by rw [hD1]; lib_nat]
          obtain ⟨c, hc⟩ := hk
          exact hloc j k hj ⟨c * (l + 1 + 1), by rw [hA1, hc]; lib_nat⟩
      obtain ⟨c, hc⟩ := dv_of_local fuel A1 D1 hA1f hA1p hloc1
      exact ⟨c, by rw [hD1, hc, hA1]; lib_nat⟩

end Val

#print axioms Val.split
#print axioms Val.split_uniq
#print axioms Val.ndv_mul
#print axioms Val.dv_cancel
#print axioms Val.ppow_cancel
#print axioms Val.lt_mul2
#print axioms Val.pos_of_mul
#print axioms Val.pow1
#print axioms Val.dv_of_local
