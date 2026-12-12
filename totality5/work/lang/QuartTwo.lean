/-
  lang/QuartTwo — T43, cycle 233: Gauss's quartic character of 2.

  p = 4n + 5, J = a + bi. N(a) = #{x⁴ = a} ∈ {1, 4, 0}, so #{x⁴ + y⁴ = 1} = 4 + 4 + 16 M, M = #{a : a, 1 − a nonzero fourth
  powers}; pairing a ↔ 1 − a (fixed point 1/2) gives M ≡ [2 is a fourth power] (mod 2):
      fq_mod32     #{x⁴ + y⁴ = 1} = 8 + 16 [χ(2) = 1] + 32 K
  With FermatQuartic, QuartPrimary (a, b mod 4) and a² + b² = p:
      quart_two    2 is a quartic residue mod p  ⇔  8 | b
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.FermatQuartic
import lang.FermatUnique

namespace QuartTwo

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QuartChar QuartJacobi QuartPrimary QuartDup FermatQuartic Pairing
open LibRing (castZ castN)

variable (n : Nat)

def Q (ι a : Zp (4 * n + 3 + 1)) : Int := if chi4 n ι a = (1, 0) then 1 else 0

theorem g4_val (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (a : Zp (4 * n + 3 + 1)) :
    g4 n ι a = (delta LibInt.intR a (ring (4 * n + 3 + 1)).zero + 4 * Q n ι a, 0) := by
  unfold g4 Q
  by_cases ha : a = (ring (4 * n + 3 + 1)).zero
  · rw [ha, chi4_zero, rho_zero, chib_zero, ite_neg' _ _ (fun e => Nat.noConfusion (Int.ofNat.inj (congrArg Prod.fst e)))]
    unfold delta; rw [ite_pos' _ _ rfl]; rfl
  · unfold delta; rw [ite_neg' _ _ ha, chib_eq n hpr ι hi]; unfold rho
    rcases ResidueCriterion.chi4_cases n ι a with e | e | e | e | e
    · exact absurd e (chi4_ne n hpr ι hi a ha)
    · rw [e, ite_pos' _ _ rfl]; rfl
    · rw [e, ite_neg' _ _ (fun e' => Nat.noConfusion (Int.ofNat.inj (congrArg Prod.fst e')))]; rfl
    · rw [e, ite_neg' _ _ (fun e' => Int.noConfusion (congrArg Prod.fst e'))]; rfl
    · rw [e, ite_neg' _ _ (fun e' => Nat.noConfusion (Int.ofNat.inj (congrArg Prod.fst e')))]; rfl

theorem Q_one (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : Q n ι (ring (4 * n + 3 + 1)).one = 1 := by
  unfold Q; rw [chi_one n hpr ι hi]; exact ite_pos' _ _ rfl

theorem om_zero : om n (ring (4 * n + 3 + 1)).zero = (ring (4 * n + 3 + 1)).one := by unfold om; lib_ring
theorem om_one : om n (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).zero := by unfold om; lib_ring

theorem Qsq (ι a : Zp (4 * n + 3 + 1)) : Q n ι a * Q n ι a = Q n ι a := by
  unfold Q
  by_cases h : chi4 n ι a = (1, 0)
  · rw [ite_pos' _ _ h]; rfl
  · rw [ite_neg' _ _ h]; rfl

theorem sum_dX (X : Zp (4 * n + 3 + 1) → Int) (z : Zp (4 * n + 3 + 1)) : sumK LibInt.intR (fun a => delta LibInt.intR a z * X a) (LL n) = X z :=
  FiniteRecChain.pick LibInt.intR (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) LibInt.intR) X z

/-- #{x⁴ + y⁴ = 1} = 8 + 16 M, M = #{a : a, 1 − a nonzero fourth powers}. -/
theorem fq_eq (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    (Fq n).1 = 8 + 16 * sumK LibInt.intR (fun a => Q n ι a * Q n ι (om n a)) (LL n) := by
  have e0 : (Fq n).1 = sumK LibInt.intR (fun a => (delta LibInt.intR a (ring (4 * n + 3 + 1)).zero + 4 * Q n ι a) * (delta LibInt.intR (om n a) (ring (4 * n + 3 + 1)).zero + 4 * Q n ι (om n a))) (LL n) := by
    rw [Fq_sum n hpr ι hi, sum_fst]
    exact sumK_ext LibInt.intR _ _ (fun a => by
      rw [g4_val n hpr ι hi a, g4_val n hpr ι hi (om n a)]
      show (delta LibInt.intR a (ring (4 * n + 3 + 1)).zero + 4 * Q n ι a) * (delta LibInt.intR (om n a) (ring (4 * n + 3 + 1)).zero + 4 * Q n ι (om n a)) + -(0 * 0) = _; lib_int) _
  -- expand
  have hd1 : ∀ a, delta LibInt.intR (om n a) (ring (4 * n + 3 + 1)).zero = delta LibInt.intR a (ring (4 * n + 3 + 1)).one := fun a => by
    unfold delta
    by_cases h1 : a = (ring (4 * n + 3 + 1)).one
    · rw [ite_pos' _ _ h1, ite_pos' _ _ (by rw [h1]; exact om_one n)]
    · rw [ite_neg' _ _ h1, ite_neg' _ _ (fun e => h1 (by rw [← om_om n a, e]; exact om_zero n))]
  have hdd : ∀ a, delta LibInt.intR a (ring (4 * n + 3 + 1)).zero * delta LibInt.intR a (ring (4 * n + 3 + 1)).one = 0 := fun a => by
    unfold delta
    by_cases h0 : a = (ring (4 * n + 3 + 1)).zero
    · rw [ite_pos' _ _ h0, ite_neg' _ _ (fun e => PowerSum.one_ne_zero' (4 * n + 3) (h0 ▸ e).symm)]; rfl
    · rw [ite_neg' _ _ h0]; show 0 * _ = 0; lib_int
  have ex : ∀ a, (delta LibInt.intR a (ring (4 * n + 3 + 1)).zero + 4 * Q n ι a) * (delta LibInt.intR (om n a) (ring (4 * n + 3 + 1)).zero + 4 * Q n ι (om n a))
      = delta LibInt.intR a (ring (4 * n + 3 + 1)).zero * delta LibInt.intR a (ring (4 * n + 3 + 1)).one + 4 * (delta LibInt.intR a (ring (4 * n + 3 + 1)).zero * Q n ι (om n a)) + 4 * (delta LibInt.intR a (ring (4 * n + 3 + 1)).one * Q n ι a)
        + 16 * (Q n ι a * Q n ι (om n a)) := fun a => by rw [hd1]; lib_int
  rw [sumK_ext LibInt.intR _ _ ex, QuartPrimary.sI_add, QuartPrimary.sI_add, QuartPrimary.sI_add, QuartPrimary.sI_mul, QuartPrimary.sI_mul, QuartPrimary.sI_mul,
    sumK_ext LibInt.intR _ _ hdd, show sumK LibInt.intR (fun _ => (0 : Int)) (LL n) = 0 from HeckePrime.zsumR LibInt.intR (LL n), sum_dX n (fun a => Q n ι (om n a)), sum_dX n (Q n ι), om_zero, Q_one n hpr ι hi] at e0
  rw [e0]; lib_int

/-- **#{x⁴ + y⁴ = 1} = 8 + 16 Q(1/2) + 32 K.** -/
theorem fq_mod32 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    ∃ K : Int, (Fq n).1 = 8 + 16 * Q n ι (h n) + 32 * K := by
  have e0 := fq_eq n hpr ι hi
  have hp := QuartPrimary.pair n hpr (fun a => Q n ι a * Q n ι (om n a)) (fun x => by show Q n ι (om n x) * Q n ι (om n (om n x)) = _; rw [om_om]; lib_int)
  rw [hp, show Q n ι (h n) * Q n ι (om n (h n)) = Q n ι (h n) by rw [om_h]; exact Qsq n ι (h n)] at e0
  exact ⟨sumK LibInt.intR (fun x => ltI (4 * n + 3) x (om n x) * (Q n ι x * Q n ι (om n x))) (LL n), by rw [e0]; lib_int⟩

/-! ## χ(2) and the parity of n -/

theorem Qh_iff (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : Q n ι (h n) = 1 ↔ chi4 n ι (mtwo n) = (1, 0) := by
  have e : (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι (h n)) (chi4 n ι (mtwo n)) = (Cyclo4.cyc4 LibInt.intR).one := by
    rw [← chi4_mul n hpr ι hi, show (ring (4 * n + 3 + 1)).mul (h n) (mtwo n) = (ring (4 * n + 3 + 1)).add (h n) (h n) by unfold mtwo; lib_ring, hh]; exact chi_one n hpr ι hi
  unfold Q
  constructor
  · intro hq
    by_cases hc : chi4 n ι (h n) = (1, 0)
    · rw [hc] at e; show chi4 n ι (mtwo n) = (Cyclo4.cyc4 LibInt.intR).one; rw [← e]; show _ = (Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).one _; lib_ring
    · rw [ite_neg' _ _ hc] at hq; exact absurd hq (fun e' => Nat.noConfusion (Int.ofNat.inj e'))
  · intro h2
    rw [h2] at e
    have : chi4 n ι (h n) = (1, 0) := by show chi4 n ι (h n) = (Cyclo4.cyc4 LibInt.intR).one; rw [← e]; show _ = (Cyclo4.cyc4 LibInt.intR).mul _ (Cyclo4.cyc4 LibInt.intR).one; lib_ring
    rw [ite_pos' _ _ this]

theorem Q01 (ι a : Zp (4 * n + 3 + 1)) : Q n ι a = 0 ∨ Q n ι a = 1 := by
  unfold Q
  by_cases h : chi4 n ι a = (1, 0)
  · rw [ite_pos' _ _ h]; exact Or.inr rfl
  · rw [ite_neg' _ _ h]; exact Or.inl rfl

theorem nat_parity : ∀ k : Nat, (∃ m, k = 2 * m) ∨ (∃ m, k = 2 * m + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | k + 1 => match nat_parity k with
    | Or.inl ⟨m, hm⟩ => Or.inr ⟨m, by rw [hm]⟩
    | Or.inr ⟨m, hm⟩ => Or.inl ⟨m + 1, by rw [hm]; lib_nat⟩

theorem pw_m1_even (k : Nat) : pw (ring (4 * n + 3 + 1)) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (2 * k) = (ring (4 * n + 3 + 1)).one := by
  rw [CubicRecip.pw_mul_split, show pw (ring (4 * n + 3 + 1)) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) 2 = (ring (4 * n + 3 + 1)).one by show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (ring (4 * n + 3 + 1)).one _) _ = _; lib_ring, ZMod.pw_one_r]

theorem m1_ne_one : (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one ≠ (ring (4 * n + 3 + 1)).one := fun e => mtwo_ne n (by
  unfold mtwo; calc (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by rw [e]
    _ = (ring (4 * n + 3 + 1)).zero := by lib_ring)

theorem chi_m1_odd (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (m : Nat) (hm : n = 2 * m + 1) : chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (1, 0) := by
  rcases FermatQuartic.m1_real n hpr ι hi with e | e
  · exact e
  · have h1 := QuartDup.chi4_m1_pw n ι _ e
    rw [show n + 1 = 2 * (m + 1) by rw [hm]; lib_nat, pw_m1_even] at h1
    exact absurd h1.symm (m1_ne_one n)

theorem chi_m1_even (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (m : Nat) (hm : n = 2 * m) : chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (-1, 0) := by
  rcases FermatQuartic.m1_real n hpr ι hi with e | e
  · have h1 := QuartDup.chi4_one_pw n ι _ e
    rw [show n + 1 = 2 * m + 1 by rw [hm]] at h1
    have h2 : pw (ring (4 * n + 3 + 1)) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (2 * m + 1) = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one := by
      show (ring (4 * n + 3 + 1)).mul (pw (ring (4 * n + 3 + 1)) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (2 * m)) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = _; rw [pw_m1_even]; lib_ring
    exact absurd (h2.symm.trans h1) (m1_ne_one n)
  · exact e

/-! ## integer arithmetic -/

theorem consec (u : Int) : ∃ w, u * u + u = 2 * w := by
  match GaussInt.int_even_odd u with
  | Or.inl ⟨t, ht⟩ => exact ⟨t * (2 * t + 1), by rw [ht]; lib_int⟩
  | Or.inr ⟨t, ht⟩ => exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; lib_int⟩

theorem cancel16 (x y : Int) (h : 16 * x = 16 * y) : x = y :=
  QuartPrimary.two_cancel _ _ (QuartPrimary.two_cancel _ _ (QuartPrimary.two_cancel _ _ (QuartPrimary.two_cancel _ _ (by
    rw [show 2 * (2 * (2 * (2 * x))) = 16 * x by lib_int, show 2 * (2 * (2 * (2 * y))) = 16 * y by lib_int]; exact h))))

theorem odd_ne_even (x y : Int) (h : 2 * x + 1 = 2 * y) : False := GaussInt.int_odd_ne_even x y h

theorem arith_odd (A B M K K1 K2 q : Int) (hq : q = 0 ∨ q = 1) (ha : A = 1 + 2 * (2 * M + 1) + 4 * K1) (hb : B = 2 * (2 * M + 1) + 2 + 4 * K2)
    (hN : A * A + B * B = 4 * (2 * M + 1) + 5) (hf : 8 + 16 * q + 32 * K = 4 * (2 * M + 1) + 5 - 1 - 2 * 1 + (2 + 4 * 1) * A) :
    q = 1 ↔ ∃ c, B = 8 * c := by
  match consec (M + K1) with
  | ⟨w, hw⟩ =>
  have key : q + 2 * K = 2 * w + 2 * (M + K1) + 1 + (M + 1 + K2) * (M + 1 + K2) := by
    apply cancel16
    have e1 : 16 * (q + 2 * K) = A * A + B * B - 3 + 6 * A - 8 := by rw [hN]; rw [show 16 * (q + 2 * K) = (8 + 16 * q + 32 * K) - 8 by lib_int, hf]; lib_int
    rw [e1, ha, hb, show 16 * (2 * w + 2 * (M + K1) + 1 + (M + 1 + K2) * (M + 1 + K2)) = 16 * ((M + K1) * (M + K1) + (M + K1)) + 16 * (2 * (M + K1) + 1 + (M + 1 + K2) * (M + 1 + K2)) by rw [hw]; lib_int]
    lib_int
  constructor
  · intro h1
    rw [h1] at key
    match GaussInt.int_even_odd (M + 1 + K2) with
    | Or.inl ⟨t, ht⟩ => exact ⟨t, by rw [hb, show 2 * (2 * M + 1) + 2 + 4 * K2 = 4 * (M + 1 + K2) by lib_int, ht]; lib_int⟩
    | Or.inr ⟨t, ht⟩ =>
      exfalso; rw [ht] at key
      exact odd_ne_even (K - w - (M + K1) - 2 * t * t - 2 * t - 1) 0 (by
        calc 2 * (K - w - (M + K1) - 2 * t * t - 2 * t - 1) + 1 = (1 + 2 * K) - (2 * w + 2 * (M + K1) + 1 + (2 * t + 1) * (2 * t + 1)) := by lib_int
          _ = 2 * 0 := by rw [key]; lib_int)
  · intro ⟨c, hc⟩
    have hv : M + 1 + K2 = 2 * c := QuartPrimary.two_cancel _ _ (QuartPrimary.two_cancel _ _ (by
      rw [show 2 * (2 * (M + 1 + K2)) = 2 * (2 * M + 1) + 2 + 4 * K2 by lib_int, ← hb, hc]; lib_int))
    rw [hv] at key
    cases hq with
    | inr h => exact h
    | inl h =>
      rw [h] at key
      exact absurd (odd_ne_even (w + (M + K1) + 2 * c * c) K (by rw [show 2 * K = 0 + 2 * K by lib_int, key]; lib_int)) id

theorem arith_even (A B M K K1 K2 q : Int) (_hq : q = 0 ∨ q = 1) (ha : A = -1 + 2 * (2 * M) + 4 * K1) (hb : B = 2 * (2 * M) + 2 + 4 * K2)
    (hN : A * A + B * B = 4 * (2 * M) + 5) (hf : 8 + 16 * q + 32 * K = 4 * (2 * M) + 5 - 1 - 2 * -1 + (2 + 4 * -1) * A) :
    q = 1 ↔ ∃ c, B = 8 * c := by
  match consec (M + K1 - 1), consec (M + K2) with
  | ⟨w1, hw1⟩, ⟨w2, hw2⟩ =>
  have key : q + 2 * K = 2 * w1 + 2 * w2 := by
    apply cancel16
    have e1 : 16 * (q + 2 * K) = A * A + B * B + 1 - 2 * A - 8 := by rw [hN]; rw [show 16 * (q + 2 * K) = (8 + 16 * q + 32 * K) - 8 by lib_int, hf]; lib_int
    rw [e1, ha, hb, show 16 * (2 * w1 + 2 * w2) = 16 * ((M + K1 - 1) * (M + K1 - 1) + (M + K1 - 1)) + 16 * ((M + K2) * (M + K2) + (M + K2)) by rw [hw1, hw2]; lib_int]
    lib_int
  constructor
  · intro h1
    rw [h1] at key
    exact absurd (odd_ne_even K (w1 + w2) (by rw [show 2 * K + 1 = 1 + 2 * K by lib_int, key]; lib_int)) id
  · intro ⟨c, hc⟩
    exfalso
    exact odd_ne_even (M + K2) (2 * c) (QuartPrimary.two_cancel _ _ (by
      rw [show 2 * (2 * (M + K2) + 1) = 2 * (2 * M) + 2 + 4 * K2 by lib_int, ← hb, hc]; lib_int))

/-- **Gauss**: 2 is a quartic residue mod p = 4n + 5 iff 8 | b, J = a + bi. -/
theorem quart_two_Q (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    Q n ι (h n) = 1 ↔ ∃ c : Int, (Jq n (chi4 n ι)).2 = 8 * c := by
  have hq01 := Q01 n ι (h n)
  match fq_mod32 n hpr ι hi, QuartPrimary.quart_primary n hpr ι hi with
  | ⟨K, hK⟩, ⟨K1, K2, ha, hb⟩ =>
  have hf := FermatQuartic.fermat_quartic n hpr ι hi
  have hN := quart_norm n hpr ι hi
  rw [hK] at hf
  have hp : Int.ofNat (4 * n + 3 + 1 + 1) = 4 * Int.ofNat n + 5 := rfl
  rw [hp] at hf hN
  rcases nat_parity n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hs : (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)).1 = -1 := by rw [chi_m1_even n hpr ι hi m hm]
    have hn : Int.ofNat n = 2 * Int.ofNat m := by rw [hm]; rfl
    rw [hs, hn] at hf ha; rw [hn] at hb hN
    exact arith_even _ _ _ _ _ _ _ hq01 ha hb hN hf
  · have hs : (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)).1 = 1 := by rw [chi_m1_odd n hpr ι hi m hm]
    have hn : Int.ofNat n = 2 * Int.ofNat m + 1 := by rw [hm]; rfl
    rw [hs, hn] at hf ha; rw [hn] at hb hN
    exact arith_odd _ _ _ _ _ _ _ hq01 ha hb hN hf

/-- **Gauss's quartic character of 2**: 2 is a quartic residue mod p = 4n + 5 ⇔ 8 | b, J = a + bi. -/
theorem quart_two (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    chi4 n ι (mtwo n) = (1, 0) ↔ ∃ c : Int, (Jq n (chi4 n ι)).2 = 8 * c :=
  (Qh_iff n hpr ι hi).symm.trans (quart_two_Q n hpr ι hi)

/-- **Gauss's form**: 2 is a quartic residue mod p ≡ 1 (4) ⇔ p = x² + 64y². -/
theorem quart_two_form (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    chi4 n ι (mtwo n) = (1, 0) ↔ ∃ x y : Int, x * x + 64 * (y * y) = Int.ofNat (4 * n + 3 + 1 + 1) := by
  have hN := quart_norm n hpr ι hi
  constructor
  · intro h2
    match (quart_two n hpr ι hi).mp h2 with
    | ⟨c, hc⟩ => exact ⟨(Jq n (chi4 n ι)).1, c, by rw [← hN, hc]; lib_int⟩
  · intro ⟨x, y, hxy⟩
    apply (quart_two n hpr ι hi).mpr
    have ha_odd : ∃ t, (Jq n (chi4 n ι)).1 = 2 * t + 1 := by
      match QuartPrimary.quart_primary n hpr ι hi with
      | ⟨K1, _, ha, _⟩ =>
        rcases FermatQuartic.m1_real n hpr ι hi with e | e
        · exact ⟨Int.ofNat n + 2 * K1, by rw [ha, e]; show 1 + _ + _ = _; lib_int⟩
        · exact ⟨Int.ofNat n + 2 * K1 - 1, by rw [ha, e]; show -1 + _ + _ = _; lib_int⟩
    have h2 : (8 * y) * (8 * y) + x * x = Int.ofNat (4 * n + 3 + 1 + 1) := by rw [← hxy]; lib_int
    rcases FermatUnique.squares_unique (4 * n + 3) hpr _ _ _ _ hN h2 with e | e
    · exfalso
      match ha_odd with
      | ⟨t, ht⟩ =>
        rw [ht] at e
        exact odd_ne_even (2 * t * t + 2 * t) (32 * (y * y)) (by rw [show 2 * (32 * (y * y)) = (8 * y) * (8 * y) by lib_int, e]; lib_int)
    · have e2 : ((Jq n (chi4 n ι)).2 + -(8 * y)) * ((Jq n (chi4 n ι)).2 + 8 * y) = 0 := by
        rw [show ((Jq n (chi4 n ι)).2 + -(8 * y)) * ((Jq n (chi4 n ι)).2 + 8 * y) = (Jq n (chi4 n ι)).2 * (Jq n (chi4 n ι)).2 + -((8 * y) * (8 * y)) by lib_int, e]; lib_int
      cases LibInt.int_noZD _ _ e2 with
      | inl h => exact ⟨y, by calc (Jq n (chi4 n ι)).2 = ((Jq n (chi4 n ι)).2 + -(8 * y)) + 8 * y := by lib_int
                                  _ = 8 * y := by rw [h]; exact LibInt.intR.zero_add _⟩
      | inr h => exact ⟨-y, by calc (Jq n (chi4 n ι)).2 = ((Jq n (chi4 n ι)).2 + 8 * y) + -(8 * y) := by lib_int
                                   _ = -(8 * y) := by rw [h]; exact LibInt.intR.zero_add _
                                   _ = 8 * -y := by lib_int⟩

/-- **Gauss's cyclotomic number (0, 0) of order 4**: 16·#{a : a, 1 − a nonzero fourth powers} = p − 9 − 2s + (2 + 4s)a,
    s = χ(−1), J = a + bi (for p ≡ 1 mod 8: (p − 11 + 6a)/16). -/
theorem cyclo00 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    16 * sumK LibInt.intR (fun a => Q n ι a * Q n ι (om n a)) (LL n)
      = Int.ofNat (4 * n + 3 + 1 + 1) - 9 - 2 * (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)).1 + (2 + 4 * (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)).1) * (Jq n (chi4 n ι)).1 := by
  have e1 := fq_eq n hpr ι hi
  have e2 := FermatQuartic.fermat_quartic n hpr ι hi
  rw [e1] at e2
  calc _ = (8 + 16 * sumK LibInt.intR (fun a => Q n ι a * Q n ι (om n a)) (LL n)) - 8 := by lib_int
    _ = _ := by rw [e2]; lib_int

end QuartTwo

#print axioms QuartTwo.g4_val
#print axioms QuartTwo.Q_one
#print axioms QuartTwo.om_zero
#print axioms QuartTwo.om_one
#print axioms QuartTwo.Qsq
#print axioms QuartTwo.sum_dX
#print axioms QuartTwo.fq_eq
#print axioms QuartTwo.fq_mod32
#print axioms QuartTwo.Qh_iff
#print axioms QuartTwo.Q01
#print axioms QuartTwo.nat_parity
#print axioms QuartTwo.pw_m1_even
#print axioms QuartTwo.m1_ne_one
#print axioms QuartTwo.chi_m1_odd
#print axioms QuartTwo.chi_m1_even
#print axioms QuartTwo.consec
#print axioms QuartTwo.cancel16
#print axioms QuartTwo.odd_ne_even
#print axioms QuartTwo.arith_odd
#print axioms QuartTwo.arith_even
#print axioms QuartTwo.quart_two_Q
#print axioms QuartTwo.quart_two
#print axioms QuartTwo.quart_two_form
#print axioms QuartTwo.cyclo00
