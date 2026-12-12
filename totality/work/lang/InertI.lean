/-
  lang/InertI — the place of ℚ(i) above an inert prime (P1d2, inert case): for p = 4k + 3 prime, y² + 1 is
  irreducible mod p. A factorization into monic factors has degrees adding to 2 (the top coefficient 1 cannot be
  ≡ 0 mod p); two linear factors y + s, y + u give s u ≡ 1, s + u ≡ 0, so s² + 1 ≡ 0, and −1 would be a square
  mod p (GaussSplit.inert_three_mod_four).
    nat_root        s² + 1 = p T in ℤ ⇒ ∃ y : ℕ, p | y² + 1
    no_int_root     no s ∈ ℤ with s² + 1 ≡ 0 mod p = 4k + 3
    irr_inert       IrrMod p (y² + 1)
    dvd_self        (y² + 1) | (y² + 1) mod p
    placeInert      the place (p, y² + 1) of ℚ(i)
  Lean 4 core plus lang/SplitI; proofs by hand (concrete values by rfl), no axioms.
-/
import lang.SplitI

namespace InertI

open NumField ZPDeg ZPDeg2 ZPDeg3 ZPRed2 SplitI

/-- an integer root of y² + 1 mod P gives a natural one. -/
theorem nat_root (P : Nat) (hP : 1 ≤ P) (s T : Int) (h : s * s + 1 = Int.ofNat P * T) :
    Exists fun y : Nat => Exists fun t : Nat => y * y + 1 = P * t := by
  have hy : Exists fun y : Nat => Int.ofNat (y * y + 1) = s * s + 1 := by
    cases s with
    | ofNat n => exact ⟨n, rfl⟩
    | negSucc n => exact ⟨n + 1, rfl⟩
  match hy, le_ex hP with
  | ⟨y, hy⟩, ⟨P0, hP0⟩ =>
    rw [← hy] at h
    cases T with
    | ofNat t => exact ⟨y, t, Int.ofNat.inj h⟩
    | negSucc t =>
      rw [hP0] at h
      have h' : Int.ofNat (y * y + 1) = Int.negSucc ((P0 + 1) * t + P0) := h
      exact Int.noConfusion h'

/-- **−1 has no square root mod p = 4k + 3**, in integers. -/
theorem no_int_root (k : Nat) (hp : PrimeN (2 * (2 * k) + 1 + 1 + 1)) (s T : Int)
    (h : s * s + 1 = Int.ofNat (2 * (2 * k) + 1 + 1 + 1) * T) : False :=
  match nat_root _ (Nat.succ_le_succ (Nat.zero_le _)) s T h with
  | ⟨y, t, hyt⟩ => by
    apply GaussSplit.inert_three_mod_four k (hpr_of _ hp) (ZMod.mk (2 * (2 * k) + 1 + 1) y)
    apply Subtype.ext
    show ZMod.md (2 * (2 * k) + 1 + 1) (ZMod.md (2 * (2 * k) + 1 + 1) y * ZMod.md (2 * (2 * k) + 1 + 1) y)
      = ZMod.md (2 * (2 * k) + 1 + 1) ((2 * (2 * k) + 1 + 1) * ZMod.md (2 * (2 * k) + 1 + 1) 1)
    have h1 : 1 < 2 * (2 * k) + 1 + 1 + 1 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    rw [← ZMod.md_mul2, ZMod.md_small _ 1 h1, FTAChain.nmul_one]
    cases t with
    | zero =>
      have e : Nat.succ (y * y) = 0 := hyt
      exact Nat.noConfusion e
    | succ t' =>
      have e : y * y + 1 = (2 * (2 * k) + 1 + 1 + t' * (2 * (2 * k) + 1 + 1 + 1)) + 1 :=
        hyt.trans (by lib_nat)
      rw [Nat.succ.inj e]
      exact ZMod.md_add_mul _ _ t'

/-- **y² + 1 is irreducible mod p = 4k + 3**. -/
theorem irr_inert (k : Nat) (hp : PrimeN (2 * (2 * k) + 1 + 1 + 1)) : IrrMod (2 * (2 * k) + 1 + 1 + 1) fI := by
  refine ⟨rfl, Nat.le_succ 1, ?_⟩
  intro a b ha hb he
  have ta := monic_top a ha
  have tb := monic_top b hb
  have tm := top_mul b (degZ b) tb.1 a (degZ a) ta.1
  match ZPDeg2.tri (degZ b + degZ a) 2 with
  | Or.inl hD =>
    match sum_two _ _ hD with
    | Or.inl h0 => exact Or.inr h0
    | Or.inr (Or.inl h0) => exact Or.inl h0
    | Or.inr (Or.inr ⟨db1, da1⟩) =>
      match deg1_shape a ha da1 with
      | ⟨s, p1, ha', hp1⟩ =>
        have tb' : cf b 1 = 1 := by rw [← db1]; exact tb.2
        have e0 : cf (mulZ a b) 0 = s * cf b 0 := by rw [ha', cf_mul_zero]; rfl
        have e1 : cf (mulZ a b) 1 = s * 1 + 1 * cf b 0 := by rw [ha', cf_mul_one, hp1, tb']
        match he 0, he 1 with
        | ⟨t0, h0⟩, ⟨t1, h1⟩ =>
          have h0' : s * cf b 0 - 1 = Int.ofNat (2 * (2 * k) + 1 + 1 + 1) * t0 := by rw [← e0]; exact h0
          have h1' : s * 1 + 1 * cf b 0 - 0 = Int.ofNat (2 * (2 * k) + 1 + 1 + 1) * t1 := by rw [← e1]; exact h1
          exact (no_int_root k hp s (s * t1 - t0) (calc
            s * s + 1 = s * (s * 1 + 1 * cf b 0 - 0) - (s * cf b 0 - 1) := by lib_int
            _ = s * (Int.ofNat (2 * (2 * k) + 1 + 1 + 1) * t1) - Int.ofNat (2 * (2 * k) + 1 + 1 + 1) * t0 := by
              rw [h1', h0']
            _ = Int.ofNat (2 * (2 * k) + 1 + 1 + 1) * (s * t1 - t0) := by lib_int)).elim
  | Or.inr (Or.inl ⟨j, hj⟩) =>
    have v : cf (mulZ a b) (j + (degZ b + degZ a + 1)) = 0 := tm.1 j
    rw [← hj] at v
    match he 2 with
    | ⟨t, ht⟩ =>
      have ht' : cf (mulZ a b) 2 - 1 = Int.ofNat (2 * (2 * k) + 1 + 1 + 1) * t := ht
      rw [v] at ht'
      exact (int_ndvd_one _ hp.1 (-t) (by
        rw [(by lib_int : (1 : Int) - 0 = -((0 : Int) - 1)), ht']
        lib_int)).elim
  | Or.inr (Or.inr ⟨j, hj⟩) =>
    have c1 : cf (mulZ a b) (degZ b + degZ a) = 1 * 1 := by rw [tm.2, ta.2, tb.2]
    have c0 : cf fI (degZ b + degZ a) = 0 := by
      rw [hj]
      show cf [] j = 0
      exact cf_nil j
    match he (degZ b + degZ a) with
    | ⟨t, ht⟩ =>
      rw [c1, c0] at ht
      exact (int_ndvd_one _ hp.1 t ht).elim

/-- (y² + 1) | (y² + 1) mod p. -/
theorem dvd_self (P : Nat) : DvdMod P fI fI :=
  ⟨[1], fun i => match i with
    | 0 => ⟨0, by show (1 : Int) * 1 + 0 - 1 = Int.ofNat P * 0; lib_int⟩
    | 1 => ⟨0, by show (1 : Int) * 0 + (0 * 1 + 0) - 0 = Int.ofNat P * 0; lib_int⟩
    | 2 => ⟨0, by show (1 : Int) * 1 + 0 - 1 = Int.ofNat P * 0; lib_int⟩
    | i + 3 => ⟨0, by show cf [] i - cf [] i = Int.ofNat P * 0; rw [cf_nil]; lib_int⟩⟩

/-- **the place (p, y² + 1) of ℚ(i)**, p = 4k + 3. -/
def placeInert (k : Nat) (hp : PrimeN (2 * (2 * k) + 1 + 1 + 1)) : Place nfI where
  p := 2 * (2 * k) + 1 + 1 + 1
  g := fI
  prime := hp
  good := SqfI.sqfree_fI (2 * k)
  irr := irr_inert k hp
  dvd := dvd_self _

end InertI

#print axioms InertI.nat_root
#print axioms InertI.no_int_root
#print axioms InertI.irr_inert
#print axioms InertI.dvd_self
#print axioms InertI.placeInert
