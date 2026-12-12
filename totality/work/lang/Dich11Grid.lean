/-
  lang/Dich11Grid — T51 / G4 (b1) at all n, step (d2) of the split/inert dichotomy for ℤ[θ], θ = (1 + √−11)/2:
  **Thue's grid**. p = J + 2 prime, Z² − Z + 3 ≡ 0 (mod p). Two grid points (a, b) ≠ (a′, b′) in [0, k]², k = ⌊√(p − 1)⌋,
  with a + Zb ≡ a′ + Zb′ give X = a − a′, Y = b − b′ with X ≡ −ZY, so p | N(X + Yθ) (Dich11Cong.en_cong), and with
  A = |2X + Y| ≤ 3k, B = |Y| ≤ k:  4N = A² + 11B² ≤ 20k² < 20p, N > 0:
    abs_dist     |P − Q| as a natural distance
    mult5        p | n, 0 < n < 5p ⇒ n ∈ {p, 2p, 3p, 4p}
    dv_of_int    n = p·K in ℤ ⇒ p | n in ℕ
    grid_val     ∃ A B, A² + 11B² = 4jp for some j ∈ {1, 2, 3, 4}
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.EisenNorm
import lang.Euc11
import lang.Dich11Cong
import lib.Semi
import lib.IntRing

namespace Dich11Grid

open FTAChain ZMod YMChain Pigeon

theorem abs_dist (P Q u : Nat) (h : P = Q + u ∨ Q = P + u) : Int.natAbs (Int.ofNat P - Int.ofNat Q) = u := by
  rcases h with e | e
  · rw [e]
    exact congrArg Int.natAbs (show Int.ofNat Q + Int.ofNat u - Int.ofNat Q = Int.ofNat u by lib_int)
  · rw [e]
    exact (congrArg Int.natAbs (show Int.ofNat P - (Int.ofNat P + Int.ofNat u) = -Int.ofNat u by lib_int)).trans
      (by cases u <;> rfl)

theorem mult5 (p n : Nat) (h : Dv p n) (h0 : 0 < n) (h5 : n < 5 * p) :
    n = 1 * p ∨ n = 2 * p ∨ n = 3 * p ∨ n = 4 * p := by
  match h with
  | ⟨0, e⟩ => rw [e, Nat.zero_mul] at h0; exact absurd h0 (Nat.lt_irrefl 0)
  | ⟨1, e⟩ => exact Or.inl e
  | ⟨2, e⟩ => exact Or.inr (Or.inl e)
  | ⟨3, e⟩ => exact Or.inr (Or.inr (Or.inl e))
  | ⟨4, e⟩ => exact Or.inr (Or.inr (Or.inr e))
  | ⟨c + 5, e⟩ =>
    exfalso
    have : 5 * p ≤ n := by
      rw [e, show (c + 5) * p = c * p + 5 * p by lib_nat]
      exact Nat.le_add_left _ _
    exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le h5 this)

theorem dv_of_int (n p : Nat) (K : Int) (h : Int.ofNat n = Int.ofNat (p + 1) * K) : Dv (p + 1) n := by
  cases K with
  | ofNat c => exact ⟨c, Int.ofNat.inj (h.trans (congrArg Int.ofNat (nmul_comm (p + 1) c)))⟩
  | negSucc c => exact absurd h (fun e => Int.noConfusion e)

theorem lin_cong (a a' b b' r q1 q1' Z P : Int) (h1 : a + Z * b = r + q1 * P) (h2 : a' + Z * b' = r + q1' * P) :
    a - a' = P * (q1 - q1') - Z * (b - b') := by
  have ea : a = r + q1 * P - Z * b := by rw [← h1]; lib_int
  have ea' : a' = r + q1' * P - Z * b' := by rw [← h2]; lib_int
  rw [ea, ea']; lib_int

theorem three_le (a b k : Nat) (ha : a ≤ k) (hb : b ≤ k) : 2 * a + b ≤ 3 * k := by
  rw [show 2 * a + b = a + a + b by lib_nat, show 3 * k = k + k + k by lib_nat]
  exact Nat.add_le_add (Nat.add_le_add ha ha) hb

/-- a + c = b + c ⇒ a = b (by recursion on c). -/
theorem add_rc {a b : Nat} : ∀ c : Nat, a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => add_rc c (Nat.succ.inj h)

/-- a ≤ b, a ≠ b ⇒ a < b. -/
theorem lt_of_le_ne {a b : Nat} (h : a ≤ b) (hne : a ≠ b) : a < b := by
  cases Nat.lt_or_eq_of_le h with
  | inl hl => exact hl
  | inr he => exact absurd he hne

/-- n = 0 ∨ 0 < n. -/
theorem zero_or_pos : ∀ n : Nat, n = 0 ∨ 0 < n
  | 0 => Or.inl rfl
  | n + 1 => Or.inr (Nat.succ_pos n)

theorem grid_val (J : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (Z : Nat) (q2 : Int)
    (hz : Int.ofNat Z * Int.ofNat Z - Int.ofNat Z + 3 = Int.ofNat (J + 1 + 1) * q2) :
    ∃ A B, A * A + 11 * (B * B) = 4 * (1 * (J + 1 + 1)) ∨ A * A + 11 * (B * B) = 4 * (2 * (J + 1 + 1))
      ∨ A * A + 11 * (B * B) = 4 * (3 * (J + 1 + 1)) ∨ A * A + 11 * (B * B) = 4 * (4 * (J + 1 + 1)) := by
  obtain ⟨k, hk1, hk2⟩ := TwoSquares.isqrt (J + 1)
  have hk : k * k < J + 1 + 1 := Nat.lt_succ_of_le hk1
  have hlen : J + 1 + 1 < (TwoSquares.grid (k + 1) (k + 1)).length := by
    rw [TwoSquares.len_grid]
    exact lt_of_le_ne (Nat.succ_le_of_lt hk2) (fun e =>
      TwoSquares.not_square (J + 1) k (Nat.succ_le_succ (Nat.zero_le _)) hpr e.symm)
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩, hx, hx', hne, hf⟩ := collision (fun x => md (J + 1) (x.1 + Z * x.2)) (J + 1 + 1)
    (TwoSquares.grid (k + 1) (k + 1)) (TwoSquares.dist_grid (k + 1) (k + 1)) (fun x => md_lt _ _) hlen
  have hf' : md (J + 1) (a + Z * b) = md (J + 1) (a' + Z * b') := hf
  have ma := TwoSquares.mem_grid (k + 1) (a, b) (k + 1) hx
  have ma' := TwoSquares.mem_grid (k + 1) (a', b') (k + 1) hx'
  have ha : a ≤ k := Nat.le_of_lt_succ ma.1
  have hb : b ≤ k := Nat.le_of_lt_succ ma.2
  have ha' : a' ≤ k := Nat.le_of_lt_succ ma'.1
  have hb' : b' ≤ k := Nat.le_of_lt_succ ma'.2
  obtain ⟨q1, e1⟩ := md_spec (J + 1) (a + Z * b)
  obtain ⟨q1', e1'⟩ := md_spec (J + 1) (a' + Z * b')
  rw [hf'] at e1
  generalize md (J + 1) (a' + Z * b') = r at e1 e1'
  have i1 : Int.ofNat a + Int.ofNat Z * Int.ofNat b = Int.ofNat r + Int.ofNat q1 * Int.ofNat (J + 1 + 1) :=
    congrArg Int.ofNat e1
  have i2 : Int.ofNat a' + Int.ofNat Z * Int.ofNat b' = Int.ofNat r + Int.ofNat q1' * Int.ofNat (J + 1 + 1) :=
    congrArg Int.ofNat e1'
  obtain ⟨X, hXd⟩ : ∃ X, X = Int.ofNat a - Int.ofNat a' := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = Int.ofNat b - Int.ofNat b' := ⟨_, rfl⟩
  have hX : X = Int.ofNat (J + 1 + 1) * (Int.ofNat q1 - Int.ofNat q1') - Int.ofNat Z * Y := by
    rw [hXd, hYd]; exact lin_cong _ _ _ _ _ _ _ _ _ i1 i2
  have hen := Dich11Cong.en_cong X Y (Int.ofNat Z) (Int.ofNat (J + 1 + 1)) _ q2 hz hX
  have hn : Int.ofNat (Euc11.nrm (X, Y)) = Int.ofNat (J + 1 + 1) * _ := (Euc11.nrm_cast (X, Y)).trans hen
  have hdv : Dv (J + 1 + 1) (Euc11.nrm (X, Y)) := dv_of_int _ (J + 1) _ hn
  obtain ⟨uA, hA⟩ := Thue.dist_exists (2 * a + b) (2 * a' + b')
  obtain ⟨uB, hB⟩ := Thue.dist_exists b b'
  have eA : Int.natAbs (2 * X + Y) = uA := by
    have : 2 * X + Y = Int.ofNat (2 * a + b) - Int.ofNat (2 * a' + b') := by
      rw [hXd, hYd]
      show _ = (2 * Int.ofNat a + Int.ofNat b) - (2 * Int.ofNat a' + Int.ofNat b')
      lib_int
    rw [this]; exact abs_dist _ _ _ hA
  have eB : Int.natAbs Y = uB := by rw [hYd]; exact abs_dist _ _ _ hB
  have h4 : 4 * Euc11.nrm (X, Y) = Int.natAbs (2 * X + Y) * Int.natAbs (2 * X + Y) + 11 * (Int.natAbs Y * Int.natAbs Y) :=
    Euc11.four_nrm (X, Y)
  rw [eA, eB] at h4
  generalize Euc11.nrm (X, Y) = n at h4 hdv
  have uAk : uA ≤ 3 * k := Thue.dist_le _ _ uA (3 * k) (three_le a b k ha hb) (three_le a' b' k ha' hb') hA
  have uBk : uB ≤ k := Thue.dist_le b b' uB k hb hb' hB
  have hle : uA * uA + 11 * (uB * uB) ≤ 20 * (k * k) := by
    have t := Nat.add_le_add (Nat.mul_le_mul uAk uAk) (Nat.mul_le_mul (Nat.le_refl 11) (Nat.mul_le_mul uBk uBk))
    exact Nat.le_trans t (Nat.le_of_eq (by lib_nat))
  have h20 : 20 * (k * k) < 20 * (J + 1 + 1) := by
    have t : 20 * (k * k + 1) ≤ 20 * (J + 1 + 1) := Nat.mul_le_mul (Nat.le_refl 20) hk
    have t2 : 20 * (k * k) + 1 ≤ 20 * (k * k + 1) :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le.intro (k := 19) rfl) _) (Nat.le_of_eq (by lib_nat))
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) t2) t
  have h5 : n < 5 * (J + 1 + 1) := by
    cases Nat.lt_or_ge n (5 * (J + 1 + 1)) with
    | inl h => exact h
    | inr h =>
      exfalso
      have t : 4 * (5 * (J + 1 + 1)) ≤ 4 * n := Nat.mul_le_mul (Nat.le_refl 4) h
      rw [h4] at t
      have t2 : 20 * (J + 1 + 1) ≤ 20 * (k * k) :=
        Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans t hle)
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h20 t2)
  have h0 : 0 < n := by
    cases zero_or_pos n with
    | inr h => exact h
    | inl h =>
      exfalso
      rw [h] at h4
      have s0 : uA * uA + 11 * (uB * uB) = 0 := h4.symm
      have sA : uA * uA = 0 := Nat.eq_zero_of_le_zero (s0 ▸ Nat.le_add_right (uA * uA) (11 * (uB * uB)))
      have sB11 : 11 * (uB * uB) = 0 := Nat.eq_zero_of_le_zero (s0 ▸ Nat.le_add_left (11 * (uB * uB)) (uA * uA))
      have sB : uB * uB = 0 := by
        cases hbb : uB * uB with
        | zero => rfl
        | succ w => rw [hbb] at sB11; exact Nat.noConfusion sB11
      have zA := Thue.zero_of_sq uA sA
      have zB := Thue.zero_of_sq uB sB
      have ebb : b = b' := by
        rcases hB with e | e
        · rw [e, zB]; rfl
        · rw [e, zB]; rfl
      have eaa : 2 * a + b = 2 * a' + b' := by
        rcases hA with e | e
        · rw [e, zA]; rfl
        · rw [e, zA]; rfl
      rw [ebb] at eaa
      have e2 : 2 * a = 2 * a' := add_rc _ eaa
      have eaa' : a = a' := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) e2
      exact hne (by rw [eaa', ebb])
  refine ⟨uA, uB, ?_⟩
  rcases mult5 (J + 1 + 1) n hdv h0 h5 with e | e | e | e
  · exact Or.inl (h4.symm.trans (by rw [e]))
  · exact Or.inr (Or.inl (h4.symm.trans (by rw [e])))
  · exact Or.inr (Or.inr (Or.inl (h4.symm.trans (by rw [e]))))
  · exact Or.inr (Or.inr (Or.inr (h4.symm.trans (by rw [e]))))

end Dich11Grid

#print axioms Dich11Grid.abs_dist
#print axioms Dich11Grid.mult5
#print axioms Dich11Grid.dv_of_int
#print axioms Dich11Grid.lin_cong
#print axioms Dich11Grid.three_le
#print axioms Dich11Grid.add_rc
#print axioms Dich11Grid.lt_of_le_ne
#print axioms Dich11Grid.zero_or_pos
#print axioms Dich11Grid.grid_val
