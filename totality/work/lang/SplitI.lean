/-
  lang/SplitI — places of ℚ(i) above a split prime (P1d2, split case): for p = 4k + 5 prime there is r with
  r² + 1 ≡ 0 (mod p) (GaussSplit.split_one_mod_four), and g = y − r is a monic irreducible factor of y² + 1 mod p:
      (y − r)(y + r) = y² − r² ≡ y² + 1 (mod p).
    hpr_of          PrimeN p ⇒ every divisor of p is 1 or p
    sqrt_neg_one    ∃ r t, r² + 1 = t p
    int_ndvd_one    1 is not p t in ℤ (p ≥ 2)
    irrmod_deg1     a monic polynomial of degree 1 is irreducible mod p
    dvd_split       (y − r) | y² + 1 mod p when r² + 1 = t p
    placeSplit      the place (p, y − r) of ℚ(i)
    split_place     a place of ℚ(i) above every p = 4k + 5
  Lean 4 core plus lang/SqfI, lang/GaussSplit, lang/FrobI; proofs by hand (concrete values by rfl), no axioms.
-/
import lang.SqfI
import lang.GaussSplit
import lang.FrobI

namespace SplitI

open NumField ZPDeg ZPDeg2 ZPDeg3 ZPRed2

/-- PrimeN p ⇒ every divisor of p is 1 or p. -/
theorem hpr_of (P : Nat) (hp : PrimeN P) : ∀ d, FTAChain.Dv d P → d = 1 ∨ d = P := fun d ⟨q, hq⟩ =>
  match hp.2 q d hq.symm with
  | Or.inl h => Or.inr (by rw [hq, h, FTAChain.nmul_comm, FTAChain.nmul_one])
  | Or.inr h => Or.inl h

/-- **−1 is a square mod p = 4k + 5**. -/
theorem sqrt_neg_one (k : Nat) (hp : PrimeN (2 * (2 * k + 1) + 1 + 1 + 1)) :
    Exists fun r : Nat => FTAChain.Dv (2 * (2 * k + 1) + 1 + 1 + 1) (r * r + 1) :=
  match GaussSplit.split_one_mod_four k (hpr_of _ hp) with
  | ⟨y, hy⟩ => ⟨y.val, ZMod.md_zero_dv _ _ (by
      have hv : ZMod.md (2 * (2 * k + 1) + 1 + 1) (y.val * y.val)
          = ZMod.md (2 * (2 * k + 1) + 1 + 1) ((2 * (2 * k + 1) + 1 + 1) * ZMod.md (2 * (2 * k + 1) + 1 + 1) 1) :=
        congrArg Subtype.val hy
      have h1 : 1 < 2 * (2 * k + 1) + 1 + 1 + 1 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      rw [ZMod.md_add, hv, ← ZMod.md_add, ZMod.md_small _ 1 h1, FTAChain.nmul_one]
      exact ZMod.md_self _)⟩

/-- 1 is not a multiple of p ≥ 2 in ℤ. -/
theorem int_ndvd_one (p : Nat) (hp : 2 ≤ p) (t : Int) (h : (1 : Int) - 0 = Int.ofNat p * t) : False := by
  cases t with
  | ofNat n =>
    have h' : Int.ofNat 1 = Int.ofNat (p * n) := h
    exact FrobI.not_dvd_one p hp n (Int.ofNat.inj h')
  | negSucc n =>
    match le_ex hp with
    | ⟨q, hq⟩ =>
      rw [hq] at h
      have h' : Int.ofNat 1 = Int.negSucc ((q + 2) * n + (q + 1)) := h
      exact Int.noConfusion h'

/-- **a monic polynomial of degree 1 is irreducible mod p**. -/
theorem irrmod_deg1 (p : Nat) (hp : 2 ≤ p) (g : ZP) (hg : Monic g) (hd : degZ g = 1) : IrrMod p g := by
  refine ⟨hg, by rw [hd]; exact Nat.le_refl 1, ?_⟩
  intro a b ha hb he
  have ta := monic_top a ha
  have tb := monic_top b hb
  have tg := monic_top g hg
  have tm := top_mul b (degZ b) tb.1 a (degZ a) ta.1
  cases hda : degZ a with
  | zero => exact Or.inl rfl
  | succ i =>
    cases hdb : degZ b with
    | zero => exact Or.inr rfl
    | succ j =>
      have c1 : cf (mulZ a b) (degZ b + degZ a) = 1 * 1 := by rw [tm.2, ta.2, tb.2]
      have v : cf g ((i + j) + (degZ g + 1)) = 0 := tg.1 (i + j)
      rw [hd] at v
      have c0 : cf g (degZ b + degZ a) = 0 := by
        rw [hda, hdb, (by lib_nat : j + 1 + (i + 1) = (i + j) + (1 + 1))]
        exact v
      match he (degZ b + degZ a) with
      | ⟨t, ht⟩ =>
        rw [c1, c0] at ht
        exact (int_ndvd_one p hp t ht).elim

/-- **(y − r) | y² + 1 mod p** when r² + 1 = t p. -/
theorem dvd_split (P r t : Nat) (h : r * r + 1 = t * P) : DvdMod P [-(Int.ofNat r), 1] fI :=
  ⟨[Int.ofNat r, 1], fun i => match i with
    | 0 => ⟨-(Int.ofNat t), by
        show -(Int.ofNat r) * Int.ofNat r + 0 - 1 = Int.ofNat P * -(Int.ofNat t)
        have hZ : Int.ofNat r * Int.ofNat r + 1 = Int.ofNat t * Int.ofNat P := congrArg Int.ofNat h
        rw [(by lib_int : -(Int.ofNat r) * Int.ofNat r + 0 - 1 = -(Int.ofNat r * Int.ofNat r + 1)), hZ]
        lib_int⟩
    | 1 => ⟨0, by
        show -(Int.ofNat r) * 1 + (1 * Int.ofNat r + 0) - 0 = Int.ofNat P * 0
        lib_int⟩
    | 2 => ⟨0, by
        show (1 : Int) * 1 - 1 = Int.ofNat P * 0
        lib_int⟩
    | i + 3 => ⟨0, by
        show cf [] i - cf [] i = Int.ofNat P * 0
        rw [cf_nil]; lib_int⟩⟩

/-- **the place (p, y − r) of ℚ(i)**, p = 4k + 5. -/
def placeSplit (k r : Nat) (hp : PrimeN (2 * (2 * k + 1) + 1 + 1 + 1))
    (h : FTAChain.Dv (2 * (2 * k + 1) + 1 + 1 + 1) (r * r + 1)) : Place nfI where
  p := 2 * (2 * k + 1) + 1 + 1 + 1
  g := [-(Int.ofNat r), 1]
  prime := hp
  good := SqfI.sqfree_fI (2 * k + 1)
  irr := irrmod_deg1 _ hp.1 _ rfl rfl
  dvd := match h with
    | ⟨t, ht⟩ => dvd_split _ r t ht

/-- **every p = 4k + 5 has a place of ℚ(i) above it**. -/
theorem split_place (k : Nat) (hp : PrimeN (2 * (2 * k + 1) + 1 + 1 + 1)) :
    Exists fun v : Place nfI => v.p = 2 * (2 * k + 1) + 1 + 1 + 1 :=
  match sqrt_neg_one k hp with
  | ⟨r, h⟩ => ⟨placeSplit k r hp h, rfl⟩

end SplitI

#print axioms SplitI.hpr_of
#print axioms SplitI.sqrt_neg_one
#print axioms SplitI.int_ndvd_one
#print axioms SplitI.irrmod_deg1
#print axioms SplitI.dvd_split
#print axioms SplitI.placeSplit
#print axioms SplitI.split_place
