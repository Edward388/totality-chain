/-
  lang/Hecke36Rec — T47/T50, cycle 624: **36a: the Hecke recursion at every prime p ≠ 2, 3** for c3 n = Σ_{x≡1 (3), x²+3y²=n} x
  (= the coefficients of η(6z)⁴, Eta36All):
    w36_one       W36(1) = 1
    ins_cj        S is closed under conjugation;  w36_cj   W36(π̄) = conj W36(π)
    c3_rec        p ≡ 1 (mod 3), W36(π) = a + bω:  c3(p^(k+2)) = (2a − b) c3(p^(k+1)) − p c3(p^k)
    c3_inert_odd  p ≡ 2 (mod 3): c3(p^(2k+1)) = 0
    c3_inert_even p ≡ 2 (mod 3): c3(p^(2k)) = ((−p)^k)            (W36(−p) = −p)
  So the p-part of Σ c3(n) n^(−s) is 1/(1 − a_p p^(−s) + p^(1−2s)) at every p ∤ 6 (a_p = 2a − b = 2x, resp. 0).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Mult36

namespace Hecke36Rec

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius EisEuclid EisPrim EisUnique3 EisPrime3 HeckeMult3 W36Mul Theta36W Mult36 Theta36

theorem w36_one : W36 (Cyclo3.cyc3 LibInt.intR).one = (Cyclo3.cyc3 LibInt.intR).one := by
  have h : InS (Cyclo3.cyc3 LibInt.intR).one := ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  unfold W36; rw [ite_pos' _ _ h]

theorem ins_cj (z : Int × Int) (h : InS z) : InS (cj z) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨⟨s, hs⟩, ⟨r, hr⟩, ⟨k, hk⟩⟩ := h
  have hs0 : b = 2 * s := hs
  have hr0 : a - 1 = 2 * r := hr
  have hk0 : 2 * a - b - 2 = 3 * k := hk
  refine ⟨⟨-s, ?_⟩, ⟨r + -s, ?_⟩, ⟨k, ?_⟩⟩
  · show -b = 2 * -s; rw [hs0]; lib_int
  · show a + -b - 1 = 2 * (r + -s)
    calc a + -b - 1 = (a - 1) + -b := by lib_int
      _ = _ := by rw [hr0, hs0]; lib_int
  · show 2 * (a + -b) - -b - 2 = 3 * k
    rw [← hk0]; lib_int

theorem w36_cj (π : Int × Int) (u : Int × Int) (hu : en u = 1) (h : InS ((Cyclo3.cyc3 LibInt.intR).mul u π)) :
    W36 (cj π) = cj (W36 π) := by
  rw [w36_eq π u hu h, w36_eq (cj π) (cj u) (by rw [en_cj]; exact hu) (by rw [← cj_mul]; exact ins_cj _ h), cj_mul]

theorem pow_odd (p : Nat) (hp : ∃ k, Int.ofNat p = 2 * k + 1) : ∀ j, ∃ k, Int.ofNat (p ^ j) = 2 * k + 1
  | 0 => ⟨0, rfl⟩
  | j + 1 => by
    obtain ⟨k, hk⟩ := pow_odd p hp j
    obtain ⟨l, hl⟩ := hp
    exact ⟨2 * k * l + k + l, by show Int.ofNat (p ^ j) * Int.ofNat p = _; rw [hk, hl]; lib_int⟩

theorem pow_c3 (p : Nat) (hp : ∃ k, Int.ofNat p = 3 * k + 1) : ∀ j, C3 (Int.ofNat (p ^ j))
  | 0 => ⟨0, Or.inl rfl⟩
  | j + 1 => by
    show C3 (Int.ofNat (p ^ j) * Int.ofNat p)
    obtain ⟨l, hl⟩ := hp
    exact c3_mul _ _ (pow_c3 p ⟨l, hl⟩ j) ⟨l, Or.inl hl⟩

/-- **The 36a Hecke recursion at a split prime.** -/
theorem c3_rec (P : Nat) (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hodd : ∃ k, Int.ofNat (P + 1 + 1) = 2 * k + 1) (h1 : ∃ k, Int.ofNat (P + 1 + 1) = 3 * k + 1)
    (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim3 π) (k : Nat) :
    c3 ((P + 1 + 1) ^ (k + 2)) = (2 * (W36 π).1 - (W36 π).2) * c3 ((P + 1 + 1) ^ (k + 1)) - Int.ofNat (P + 1 + 1) * c3 ((P + 1 + 1) ^ k) := by
  have hen : en π = Int.ofNat (P + 1 + 1) := by rw [← nrm_cast, hπ]
  obtain ⟨K, hK⟩ := hodd
  obtain ⟨L, hL⟩ := h1
  obtain ⟨u, hu, iu⟩ := ins_exists π ⟨K, by rw [hen, hK]⟩ ⟨L, Or.inl (by rw [hen, hL])⟩
  have hr := HeckePrime3.cw3_rec (P) W36 w36_mul w36_one hp π hπ pπ k
  rw [w36_cj π u hu iu] at hr
  have hW : en (W36 π) = Int.ofNat (P + 1 + 1) := by rw [w36_eq π u hu iu, en_mul, hu, hen]; lib_int
  have c3n : ∀ j, cw3 W36 ((P + 1 + 1) ^ j) = (c3 ((P + 1 + 1) ^ j), 0) := fun j =>
    cw3_c3 _ (pow_odd _ ⟨K, hK⟩ j) (pow_c3 _ ⟨L, hL⟩ j)
  rw [c3n, c3n, c3n] at hr
  have h1' : c3 ((P + 1 + 1) ^ (k + 2)) = ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add (W36 π) (cj (W36 π))) (c3 ((P + 1 + 1) ^ (k + 1)), 0))
      ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (W36 π) (cj (W36 π))) (c3 ((P + 1 + 1) ^ k), 0)))).1 := congrArg Prod.fst hr
  rw [h1', mul_cj, hW]
  generalize W36 π = w
  show ((w.1 + (w.1 + -w.2)) * c3 ((P + 1 + 1) ^ (k + 1)) + -((w.2 + -w.2) * 0)) + -(Int.ofNat (P + 1 + 1) * c3 ((P + 1 + 1) ^ k) + -(0 * 0)) = _
  lib_int

/-- **36a at an inert prime, odd powers: c3(p^(2k+1)) = 0.** -/
theorem c3_inert_odd (t : Nat) (hodd : ∃ k, Int.ofNat (3 * t + 1 + 1) = 2 * k + 1) (k : Nat) :
    c3 ((3 * t + 1 + 1) ^ (2 * k + 1)) = 0 := by
  obtain ⟨K, hK⟩ := EisInert3.pow_odd t k
  have h := cw3_c3 _ (pow_odd _ hodd _) ⟨K, Or.inr hK⟩
  rw [EisInert3.cw3_odd t W36 k] at h
  exact (congrArg Prod.fst h).symm

theorem w36_nPi (t : Nat) (hodd : ∃ k, Int.ofNat (3 * t + 1 + 1) = 2 * k + 1) : W36 (EisInert3.nPi t) = EisInert3.nPi t := by
  obtain ⟨K, hK⟩ := hodd
  have h : InS (EisInert3.nPi t) := ⟨⟨0, rfl⟩, ⟨-K + -1, by show -Int.ofNat (3 * t + 1 + 1) - 1 = _; rw [hK]; lib_int⟩,
    ⟨-(2 * Int.ofNat t) + -2, by show 2 * -Int.ofNat (3 * t + 1 + 1) - 0 - 2 = _; show 2 * -(3 * Int.ofNat t + 1 + 1) - 0 - 2 = _; lib_int⟩⟩
  unfold W36; rw [ite_pos' _ _ h]

/-- **36a at an inert prime, even powers: c3(p^(2k)) = (−p)^k.** -/
theorem c3_inert_even (t : Nat) (hpr : ∀ d, Dv d (3 * t + 1 + 1) → d = 1 ∨ d = 3 * t + 1 + 1)
    (hodd : ∃ k, Int.ofNat (3 * t + 1 + 1) = 2 * k + 1) (k : Nat) :
    c3 ((3 * t + 1 + 1) ^ (2 * k)) = (pw (Cyclo3.cyc3 LibInt.intR) (EisInert3.nPi t) k).1 := by
  obtain ⟨K, hK⟩ := hodd
  have hc : ∀ j, C3 (Int.ofNat ((3 * t + 1 + 1) ^ (2 * j))) := by
    intro j
    induction j with
    | zero => exact ⟨0, Or.inl rfl⟩
    | succ j ih =>
      rw [EisInert3.nat_pow2]
      show C3 (Int.ofNat (3 * t + 1 + 1) * Int.ofNat (3 * t + 1 + 1) * Int.ofNat ((3 * t + 1 + 1) ^ (2 * j)))
      exact c3_mul _ _ ⟨3 * Int.ofNat t * Int.ofNat t + 4 * Int.ofNat t + 1, Or.inl (by
        show (3 * Int.ofNat t + 1 + 1) * (3 * Int.ofNat t + 1 + 1) = _; lib_int)⟩ ih
  have h := cw3_c3 _ (pow_odd _ ⟨K, hK⟩ _) (hc k)
  rw [EisInert3.cw3_even t W36 hpr k, HeckePrime3.W_pow3 W36 w36_mul w36_one, w36_nPi t ⟨K, hK⟩] at h
  exact (congrArg Prod.fst h).symm

end Hecke36Rec

#print axioms Hecke36Rec.w36_one
#print axioms Hecke36Rec.ins_cj
#print axioms Hecke36Rec.w36_cj
#print axioms Hecke36Rec.pow_odd
#print axioms Hecke36Rec.pow_c3
#print axioms Hecke36Rec.c3_rec
#print axioms Hecke36Rec.c3_inert_odd
#print axioms Hecke36Rec.w36_nPi
#print axioms Hecke36Rec.c3_inert_even
