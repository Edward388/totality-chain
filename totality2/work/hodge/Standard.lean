/-
  hodge/Standard.lean — T41 cycle 19: the standard characters (a, a + m/2, −2a, m/2) of an even
  degree m satisfy Shioda's Hodge condition for every odd unit t.

  Lean 4 core plus QRChain (rem lemmas) and HodgeChain (dv_between). Hand proofs.

  m = 2M. For an odd t, with r = ⟨ta⟩ ∉ {0, M} and e₃ ≡ −2a (mod m):
      ⟨ta⟩ + ⟨t(a + M)⟩ + ⟨t e₃⟩ + ⟨tM⟩ = 2m,
  i.e. the character is a Hodge class of X_m^2 for every such t (its sum is (n/2 + 1)m with n = 2).
  Together with HodgeChain.paired_sum (pairs) this places the extra classes found for m = 6 (and the
  standard part of every even m) inside the Hodge set by a proof, not a count.
    std_core      the arithmetic: r + r₂ + r₃ + M = 2m from r₂ ≡ r + M, r₃ + 2r ≡ 0, r ∉ {0, M}
    std_hodge     the statement for (a, a + M, e₃, M) and an odd t
-/
import QRChain
import HodgeChain

namespace Standard
open FTAChain FrobChain QRChain HodgeChain

/-- A multiple of m strictly between m and 3m is 2m. -/
theorem dv_between2 (m s : Nat) (h : Dv m s) (h1 : m < s) (h2 : s < m + m + m) : s = m + m := by
  cases h with
  | intro q hq =>
    cases q with
    | zero => rw [hq, Nat.zero_mul] at h1; exact absurd h1 (Nat.not_lt_zero m)
    | succ q =>
      cases q with
      | zero => rw [hq, Nat.one_mul] at h1; exact absurd h1 (Nat.lt_irrefl m)
      | succ q =>
        cases q with
        | zero => rw [hq, Nat.succ_mul, Nat.one_mul]
        | succ k =>
          have e : (k + 1 + 1 + 1) * m = k * m + (m + m + m) := by
            rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, nadd_assoc, nadd_assoc, nadd_assoc m m m]
          rw [hq, e] at h2
          exact absurd (Nat.lt_of_lt_of_le h2 (Nat.le_add_left _ _)) (Nat.lt_irrefl _)

/-- The arithmetic core, with m = M + M = mm + 1. -/
theorem std_core (M mm r r2 r3 : Nat) (hm : M + M = mm + 1) (hr0 : 0 < r) (hrM : r ≠ M)
    (hr : r < mm + 1) (hr2 : rem (mm + 1) (r + M) = r2) (hr3l : r3 < mm + 1)
    (hr3 : Dv (mm + 1) (r3 + (r + r))) :
    r + r2 + r3 + M = (mm + 1) + (mm + 1) := by
  cases Nat.lt_or_ge r M with
  | inl hl =>
    -- r < M: r₂ = r + M, r₃ + 2r = m
    have e2 : r2 = r + M := by
      rw [← hr2]; apply rem_of_lt; rw [← hm]; exact Nat.add_lt_add_right hl M
    have e3 : r3 + (r + r) = mm + 1 := by
      apply dv_between (mm + 1) _ hr3
      · exact Nat.lt_of_lt_of_le hr0 (Nat.le_trans (Nat.le_add_right r r) (Nat.le_add_left _ r3))
      · apply Nat.add_lt_add hr3l
        rw [← hm]; exact Nat.add_lt_add hl hl
    rw [e2, ← hm]
    -- r + (r + M) + r3 + M = (r3 + (r + r)) + (M + M)
    have : r + (r + M) + r3 + M = r3 + (r + r) + (M + M) := by
      rw [← nadd_assoc r r M, nadd_comm (r + r + M) r3, ← nadd_assoc r3, nadd_assoc (r3 + (r + r))]
    rw [this, e3, hm]
  | inr hg =>
    -- r > M: r = M + s with s ≥ 1, r₂ = s, r₃ + 2s = m
    have hgt : M < r := Nat.lt_of_le_of_ne hg (fun e => hrM e.symm)
    have hs := add_sub_of_le' M r (Nat.le_of_lt hgt)
    generalize r - M = s at hs
    -- hs : M + s = r
    have s0 : 0 < s := by
      cases s with
      | zero => rw [Nat.add_zero] at hs; exact absurd (hs ▸ hgt) (Nat.lt_irrefl M)
      | succ k => exact Nat.zero_lt_succ k
    have sM : s < M := by
      apply Nat.lt_of_add_lt_add_left (n := M)
      rw [hs, hm]; exact hr
    have e2 : r2 = s := by
      rw [← hr2, ← hs, nadd_right_comm, hm]
      have := rem_add_mul mm s 1
      rw [Nat.one_mul] at this
      rw [this]
      exact rem_of_lt mm s (hm ▸ Nat.lt_of_lt_of_le sM (Nat.le_add_right M M))
    -- r + r = m + (s + s)
    have rr : r + r = (mm + 1) + (s + s) := by
      rw [← hs, ← hm, nadd_assoc M s (M + s), ← nadd_assoc s M s, nadd_comm s M, nadd_assoc M s s,
        ← nadd_assoc M M (s + s)]
    have e3 : r3 + (r + r) = (mm + 1) + (mm + 1) := by
      apply dv_between2 (mm + 1) _ hr3
      · rw [rr]
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.add_pos_left s0 s)) (Nat.le_add_left _ r3)
      · rw [← nadd_assoc]
        exact Nat.add_lt_add (Nat.add_lt_add hr3l hr) hr
    have e4 : r3 + (s + s) = mm + 1 := by
      rw [rr, ← nadd_assoc, nadd_comm r3 (mm + 1), nadd_assoc] at e3
      exact add_left_cancel' _ _ _ e3
    rw [e2, ← hs]
    have : M + s + s + r3 + M = r3 + (s + s) + (M + M) := by
      rw [nadd_assoc M s s, nadd_comm M (s + s), nadd_comm (s + s + M) r3, ← nadd_assoc r3 (s + s) M,
        nadd_assoc (r3 + (s + s)) M M]
    rw [this, e4, hm]

/-- **Standard characters are Hodge.** m = 2M (M = M' + 1), t odd, r = ⟨ta⟩ ∉ {0, M}, e₃ ≡ −2a:
    ⟨ta⟩ + ⟨t(a+M)⟩ + ⟨t e₃⟩ + ⟨tM⟩ = 2m. -/
theorem std_hodge (M' s t a e3 : Nat) (ht : t = s + s + 1)
    (he3 : rem (M' + 1 + M' + 1) (e3 + (a + a)) = 0)
    (hr0 : 0 < rem (M' + 1 + M' + 1) (t * a)) (hrM : rem (M' + 1 + M' + 1) (t * a) ≠ M' + 1) :
    rem (M' + 1 + M' + 1) (t * a) + rem (M' + 1 + M' + 1) (t * (a + (M' + 1)))
      + rem (M' + 1 + M' + 1) (t * e3) + rem (M' + 1 + M' + 1) (t * (M' + 1))
      = (M' + 1 + M' + 1) + (M' + 1 + M' + 1) := by
  let mm := M' + 1 + M'
  let M := M' + 1
  have hm : M + M = mm + 1 := rfl
  have hMlt : M < mm + 1 := Nat.lt_succ_of_le (Nat.le_add_right M M')
  -- ⟨tM⟩ = M
  have r4 : rem (mm + 1) (t * M) = M := by
    have e : t * M = s * (mm + 1) + M := by
      rw [ht, Nat.succ_mul, nright_distrib, ← nleft_distrib s M M]
      rfl
    rw [e, rem_add_mul mm M s]
    exact rem_of_lt mm M hMlt
  -- ⟨t(a+M)⟩ ≡ ⟨ta⟩ + M
  have r2 : rem (mm + 1) (rem (mm + 1) (t * a) + M) = rem (mm + 1) (t * (a + M)) := by
    rw [nleft_distrib]
    apply rem_add_congr2 mm _ _ _ _ (rem_idem mm _)
    rw [r4]
    exact rem_of_lt mm M hMlt
  -- ⟨t e₃⟩ + 2⟨ta⟩ ≡ 0
  have r3 : Dv (mm + 1) (rem (mm + 1) (t * e3) + (rem (mm + 1) (t * a) + rem (mm + 1) (t * a))) := by
    apply dv_of_rem_zero
    have : rem (mm + 1) (rem (mm + 1) (t * e3) + (rem (mm + 1) (t * a) + rem (mm + 1) (t * a)))
        = rem (mm + 1) (t * (e3 + (a + a))) := by
      rw [nleft_distrib, nleft_distrib]
      exact rem_add_congr2 mm _ _ _ _ (rem_idem mm _)
        (rem_add_congr2 mm _ _ _ _ (rem_idem mm _) (rem_idem mm _))
    rw [this, rem_mul_congr' mm _ 0 t (he3.trans rfl)]
    rfl
  rw [r4]
  exact std_core M mm _ _ _ hm hr0 hrM (rem_lt' mm _) r2 (rem_lt' mm _) r3

end Standard

#print axioms Standard.dv_between2
#print axioms Standard.std_core
#print axioms Standard.std_hodge
