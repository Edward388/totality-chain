/-
  lang/QuartChar — G2 (T43): the quartic character of 𝔽_p with values in ℤ[i].

  p = 4n + 5 prime, N = (p − 1)/4 = n + 1, ι ∈ 𝔽_p with ι² = −1. For x ≠ 0, t = x^N has t⁴ = 1, so t ∈ {1, ι, −1, −ι}
  ((t − 1)(t + 1)(t − ι)(t + ι) = t⁴ − 1); χ(x) = 1, i, −1, −i accordingly (χ(0) = 0), in ℤ[i] = Cyclo4.cyc4 ℤ.
    four_cases, exists_j, val4, reduce4     t⁴ = 1 ⇒ t = ι^j (j < 4) and then χ(x) = i^j
    chi4_mul                                χ(xy) = χ(x)χ(y)
    chi4_neg1                               χ(−1) = i^{2N}
    chi4_sum                                Σ_x χ(x) = 0
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Cyclo4
import lang.CubicChar

namespace QuartChar

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius

variable (n : Nat)

def chi4 (ι : Zp (4 * n + 3 + 1)) (x : Zp (4 * n + 3 + 1)) : Int × Int :=
  if x = (ring (4 * n + 3 + 1)).zero then (0, 0) else if pw (ring (4 * n + 3 + 1)) x (n + 1) = (ring (4 * n + 3 + 1)).one then (1, 0) else if pw (ring (4 * n + 3 + 1)) x (n + 1) = ι then (0, 1)
  else if pw (ring (4 * n + 3 + 1)) x (n + 1) = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one then (-1, 0) else (0, -1)

def I : Int × Int := (0, 1)

theorem cancel (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (a b : Zp (4 * n + 3 + 1)) (ha : a ≠ (ring (4 * n + 3 + 1)).zero) (h : (ring (4 * n + 3 + 1)).mul a b = (ring (4 * n + 3 + 1)).zero) : b = (ring (4 * n + 3 + 1)).zero := by
  have hv := inv_exists (4 * n + 3) hpr a ha
  calc b = (ring (4 * n + 3 + 1)).mul (ring (4 * n + 3 + 1)).one b := ((ring (4 * n + 3 + 1)).one_mul b).symm
    _ = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (pw (ring (4 * n + 3 + 1)) a (4 * n + 3)) a) b := by rw [hv]
    _ = (ring (4 * n + 3 + 1)).mul (pw (ring (4 * n + 3 + 1)) a (4 * n + 3)) ((ring (4 * n + 3 + 1)).mul a b) := by lib_ring
    _ = (ring (4 * n + 3 + 1)).zero := by rw [h, mul_zero]

theorem sub_ne (a b : Zp (4 * n + 3 + 1)) (h : a ≠ b) : (ring (4 * n + 3 + 1)).add a ((ring (4 * n + 3 + 1)).neg b) ≠ (ring (4 * n + 3 + 1)).zero := fun e => h (by
  calc a = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add a ((ring (4 * n + 3 + 1)).neg b)) b := by lib_ring
    _ = b := by rw [e, (ring (4 * n + 3 + 1)).zero_add])

theorem eq_of_sub (a b : Zp (4 * n + 3 + 1)) (h : (ring (4 * n + 3 + 1)).add a ((ring (4 * n + 3 + 1)).neg b) = (ring (4 * n + 3 + 1)).zero) : a = b := by
  calc a = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add a ((ring (4 * n + 3 + 1)).neg b)) b := by lib_ring
    _ = b := by rw [h, (ring (4 * n + 3 + 1)).zero_add]

theorem n1 : (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one ≠ (ring (4 * n + 3 + 1)).one := TwoPower.neg_one_ne_one (4 * n + 3) (Nat.le_add_left 1 _)

theorem i_ne_one (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : ι ≠ (ring (4 * n + 3 + 1)).one := fun e => n1 n (by rw [← hi, e]; lib_ring)
theorem i_ne_neg (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : ι ≠ (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one := fun e => n1 n (by
  rw [← hi, e]; lib_ring)
theorem ni_ne_one (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : (ring (4 * n + 3 + 1)).neg ι ≠ (ring (4 * n + 3 + 1)).one := fun e => n1 n (by
  rw [← hi, show ι = (ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).neg ι) by lib_ring, e]; lib_ring)
theorem ni_ne_i (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : (ring (4 * n + 3 + 1)).neg ι ≠ ι := fun e => by
  have h2 : (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one) ι = (ring (4 * n + 3 + 1)).zero := by
    rw [show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one) ι = (ring (4 * n + 3 + 1)).add ι ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).neg ι)) by lib_ring, e]; lib_ring
  have h0 : ι = (ring (4 * n + 3 + 1)).zero := by
    by_cases h1 : (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).zero
    · exfalso; exact n1 n (by calc (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one) := by rw [h1]; lib_ring
        _ = (ring (4 * n + 3 + 1)).one := by lib_ring)
    · exact cancel n hpr _ _ h1 h2
  apply PowerSum.one_ne_zero' (4 * n + 3)
  calc (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by lib_ring
    _ = (ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul ι ι) := by rw [hi]
    _ = (ring (4 * n + 3 + 1)).zero := by rw [h0]; lib_ring

theorem ni_ne_neg (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : (ring (4 * n + 3 + 1)).neg ι ≠ (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one := fun e => i_ne_one n ι hi (by
  rw [show ι = (ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).neg ι) by lib_ring, e]; lib_ring)

theorem four_cases (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (t : Zp (4 * n + 3 + 1)) (ht : (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul t t) t) t = (ring (4 * n + 3 + 1)).one) :
    t = (ring (4 * n + 3 + 1)).one ∨ t = ι ∨ t = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one ∨ t = (ring (4 * n + 3 + 1)).neg ι := by
  have hP : (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add t ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((ring (4 * n + 3 + 1)).add t (ring (4 * n + 3 + 1)).one)) ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add t ((ring (4 * n + 3 + 1)).neg ι)) ((ring (4 * n + 3 + 1)).add t ι)) = (ring (4 * n + 3 + 1)).zero := by
    rw [show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add t ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((ring (4 * n + 3 + 1)).add t (ring (4 * n + 3 + 1)).one)) ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add t ((ring (4 * n + 3 + 1)).neg ι)) ((ring (4 * n + 3 + 1)).add t ι))
        = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul t t) t) t) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).mul t t) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul ι ι)) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) by lib_ring,
      ht, hi]
    lib_ring
  by_cases h1 : t = (ring (4 * n + 3 + 1)).one
  · exact Or.inl h1
  by_cases h2 : t = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one
  · exact Or.inr (Or.inr (Or.inl h2))
  have hA : (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add t ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((ring (4 * n + 3 + 1)).add t (ring (4 * n + 3 + 1)).one) ≠ (ring (4 * n + 3 + 1)).zero := fun e =>
    h2 (by
      have := cancel n hpr _ _ (sub_ne n t (ring (4 * n + 3 + 1)).one h1) e
      calc t = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add t (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by lib_ring
        _ = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one := by rw [this]; lib_ring)
  have hB := cancel n hpr _ _ hA hP
  by_cases h3 : t = ι
  · exact Or.inr (Or.inl h3)
  · have := cancel n hpr _ _ (sub_ne n t ι h3) hB
    exact Or.inr (Or.inr (Or.inr (by calc t = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add t ι) ((ring (4 * n + 3 + 1)).neg ι) := by lib_ring
      _ = (ring (4 * n + 3 + 1)).neg ι := by rw [this]; lib_ring)))

theorem xN4 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (x : Zp (4 * n + 3 + 1)) (hx : x ≠ (ring (4 * n + 3 + 1)).zero) :
    (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (pw (ring (4 * n + 3 + 1)) x (n + 1)) (pw (ring (4 * n + 3 + 1)) x (n + 1))) (pw (ring (4 * n + 3 + 1)) x (n + 1))) (pw (ring (4 * n + 3 + 1)) x (n + 1)) = (ring (4 * n + 3 + 1)).one := by
  have e : (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (pw (ring (4 * n + 3 + 1)) x (n + 1)) (pw (ring (4 * n + 3 + 1)) x (n + 1))) (pw (ring (4 * n + 3 + 1)) x (n + 1))) (pw (ring (4 * n + 3 + 1)) x (n + 1)) = pw (ring (4 * n + 3 + 1)) (pw (ring (4 * n + 3 + 1)) x (n + 1)) 4 := by
    show _ = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (ring (4 * n + 3 + 1)).one _) _) _) _; rw [(ring (4 * n + 3 + 1)).one_mul]
  rw [e, TwoPower.pwpow, show (n + 1) * 4 = 4 * n + 3 + 1 by lib_nat]
  exact unit_pow (4 * n + 3) hpr x hx

theorem p2 (ι : Zp (4 * n + 3 + 1)) : pw (ring (4 * n + 3 + 1)) ι 2 = (ring (4 * n + 3 + 1)).mul ι ι := by show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (ring (4 * n + 3 + 1)).one ι) ι = _; rw [(ring (4 * n + 3 + 1)).one_mul]

theorem exists_j (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x : Zp (4 * n + 3 + 1)) (hx : x ≠ (ring (4 * n + 3 + 1)).zero) : ∃ j, j < 4 ∧ pw (ring (4 * n + 3 + 1)) x (n + 1) = pw (ring (4 * n + 3 + 1)) ι j := by
  cases four_cases n hpr ι hi _ (xN4 n hpr x hx) with
  | inl h => exact ⟨0, Nat.zero_lt_succ 3, h⟩
  | inr h =>
    cases h with
    | inl h => exact ⟨1, Nat.le_of_ble_eq_true rfl, by rw [h]; exact ((ring (4 * n + 3 + 1)).one_mul ι).symm⟩
    | inr h =>
      cases h with
      | inl h => exact ⟨2, Nat.le_of_ble_eq_true rfl, by rw [h, p2, hi]⟩
      | inr h => exact ⟨3, Nat.lt_succ_self 3, by rw [h]; show _ = (ring (4 * n + 3 + 1)).mul (pw (ring (4 * n + 3 + 1)) ι 2) ι; rw [p2, hi]; lib_ring⟩

theorem val4 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x : Zp (4 * n + 3 + 1)) (hx : x ≠ (ring (4 * n + 3 + 1)).zero) (j : Nat) (hj : j < 4) (h : pw (ring (4 * n + 3 + 1)) x (n + 1) = pw (ring (4 * n + 3 + 1)) ι j) :
    chi4 n ι x = pw (Cyclo4.cyc4 LibInt.intR) I j := by
  unfold chi4
  rw [ite_neg' _ _ hx]
  match j, hj with
  | 0, _ => rw [ite_pos' _ _ (show pw (ring (4 * n + 3 + 1)) x (n + 1) = (ring (4 * n + 3 + 1)).one from h)]; rfl
  | 1, _ =>
    have h1 : pw (ring (4 * n + 3 + 1)) x (n + 1) = ι := h.trans ((ring (4 * n + 3 + 1)).one_mul ι)
    rw [ite_neg' _ _ (by rw [h1]; exact i_ne_one n ι hi), ite_pos' _ _ h1]; rfl
  | 2, _ =>
    have h2 : pw (ring (4 * n + 3 + 1)) x (n + 1) = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one := h.trans (by rw [p2, hi])
    rw [ite_neg' _ _ (by rw [h2]; exact n1 n), ite_neg' _ _ (by rw [h2]; exact fun e => i_ne_neg n ι hi e.symm), ite_pos' _ _ h2]; rfl
  | 3, _ =>
    have h3 : pw (ring (4 * n + 3 + 1)) x (n + 1) = (ring (4 * n + 3 + 1)).neg ι := h.trans (by show (ring (4 * n + 3 + 1)).mul (pw (ring (4 * n + 3 + 1)) ι 2) ι = _; rw [p2, hi]; lib_ring)
    rw [ite_neg' _ _ (by rw [h3]; exact ni_ne_one n ι hi), ite_neg' _ _ (by rw [h3]; exact ni_ne_i n hpr ι hi),
      ite_neg' _ _ (by rw [h3]; exact ni_ne_neg n ι hi)]; rfl
  | k + 4, hk => exact absurd hk (fun h => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 k) h))

theorem i4 (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : pw (ring (4 * n + 3 + 1)) ι 4 = (ring (4 * n + 3 + 1)).one := by
  show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (pw (ring (4 * n + 3 + 1)) ι 2) ι) ι = _
  rw [p2, show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ι ι) ι) ι = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ι ι) ((ring (4 * n + 3 + 1)).mul ι ι) by lib_ring, hi]; lib_ring

theorem reduce4 (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : ∀ k, ∃ k', k' < 4 ∧ pw (ring (4 * n + 3 + 1)) ι k = pw (ring (4 * n + 3 + 1)) ι k' ∧ pw (Cyclo4.cyc4 LibInt.intR) I k = pw (Cyclo4.cyc4 LibInt.intR) I k'
  | 0 => ⟨0, Nat.zero_lt_succ 3, rfl, rfl⟩
  | k + 1 => by
    match reduce4 ι hi k with
    | ⟨k', hk', e1, e2⟩ =>
      match k', hk' with
      | 0, _ => exact ⟨1, Nat.le_of_ble_eq_true rfl, by show (ring (4 * n + 3 + 1)).mul _ ι = (ring (4 * n + 3 + 1)).mul _ ι; rw [e1], by show (Cyclo4.cyc4 LibInt.intR).mul _ I = (Cyclo4.cyc4 LibInt.intR).mul _ I; rw [e2]⟩
      | 1, _ => exact ⟨2, Nat.le_of_ble_eq_true rfl, by show (ring (4 * n + 3 + 1)).mul _ ι = (ring (4 * n + 3 + 1)).mul _ ι; rw [e1], by show (Cyclo4.cyc4 LibInt.intR).mul _ I = (Cyclo4.cyc4 LibInt.intR).mul _ I; rw [e2]⟩
      | 2, _ => exact ⟨3, Nat.lt_succ_self 3, by show (ring (4 * n + 3 + 1)).mul _ ι = (ring (4 * n + 3 + 1)).mul _ ι; rw [e1], by show (Cyclo4.cyc4 LibInt.intR).mul _ I = (Cyclo4.cyc4 LibInt.intR).mul _ I; rw [e2]⟩
      | 3, _ => exact ⟨0, Nat.zero_lt_succ 3, by show (ring (4 * n + 3 + 1)).mul _ ι = _; rw [e1]; exact i4 n ι hi, by show (Cyclo4.cyc4 LibInt.intR).mul _ I = _; rw [e2]; rfl⟩
      | j + 4, hj => exact absurd hj (fun h => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 j) h))

theorem chi4_zero (ι : Zp (4 * n + 3 + 1)) : chi4 n ι (ring (4 * n + 3 + 1)).zero = (0, 0) := by unfold chi4; rw [ite_pos' _ _ rfl]

theorem chi4_mul (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x y : Zp (4 * n + 3 + 1)) : chi4 n ι ((ring (4 * n + 3 + 1)).mul x y) = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι x) (chi4 n ι y) := by
  by_cases hx : x = (ring (4 * n + 3 + 1)).zero
  · rw [hx, zero_mul', chi4_zero]; exact (zero_mul' (Cyclo4.cyc4 LibInt.intR) _).symm
  by_cases hy : y = (ring (4 * n + 3 + 1)).zero
  · rw [hy, mul_zero, chi4_zero]; exact (mul_zero (Cyclo4.cyc4 LibInt.intR) _).symm
  have hxy : (ring (4 * n + 3 + 1)).mul x y ≠ (ring (4 * n + 3 + 1)).zero := fun e => hy (cancel n hpr x y hx e)
  match exists_j n hpr ι hi x hx, exists_j n hpr ι hi y hy with
  | ⟨i, hi', ei⟩, ⟨j, hj, ej⟩ =>
    match reduce4 n ι hi (i + j) with
    | ⟨k, hk, e1, e2⟩ =>
      have hxyN : pw (ring (4 * n + 3 + 1)) ((ring (4 * n + 3 + 1)).mul x y) (n + 1) = pw (ring (4 * n + 3 + 1)) ι k := by
        rw [pw_mul, ei, ej, ← HasseCM.pw_add', e1]
      rw [val4 n hpr ι hi _ hxy k hk hxyN, val4 n hpr ι hi x hx i hi' ei, val4 n hpr ι hi y hy j hj ej, ← e2, HasseCM.pw_add']

theorem chi4_neg1 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : ∃ k, k < 4 ∧ chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = pw (Cyclo4.cyc4 LibInt.intR) I k ∧ pw (Cyclo4.cyc4 LibInt.intR) I (2 * (n + 1)) = pw (Cyclo4.cyc4 LibInt.intR) I k := by
  have hne : (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one ≠ (ring (4 * n + 3 + 1)).zero := fun e => PowerSum.one_ne_zero' (4 * n + 3) (by
    calc (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := (neg_neg' (ring (4 * n + 3 + 1)) _).symm
      _ = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).zero := by rw [e]
      _ = (ring (4 * n + 3 + 1)).zero := by lib_ring)
  match reduce4 n ι hi (2 * (n + 1)) with
  | ⟨k, hk, e1, e2⟩ =>
    have h : pw (ring (4 * n + 3 + 1)) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (n + 1) = pw (ring (4 * n + 3 + 1)) ι k := by
      rw [← hi, ← p2, TwoPower.pwpow, e1]
    exact ⟨k, hk, val4 n hpr ι hi _ hne k hk h, e2⟩

theorem int2 (b : Int) (h : b + b = 0) : b = 0 := QChar.int_two_zero b h

/-- (1 − i^j) S = 0 for j = 1, 2, 3 ⇒ S = 0 in ℤ[i]. -/
theorem kill4 (S c : Int × Int) (hc : c = pw (Cyclo4.cyc4 LibInt.intR) I 1 ∨ c = pw (Cyclo4.cyc4 LibInt.intR) I 2 ∨ c = pw (Cyclo4.cyc4 LibInt.intR) I 3) (h : (Cyclo4.cyc4 LibInt.intR).mul c S = S) : S = (Cyclo4.cyc4 LibInt.intR).zero := by
  match S, hc with
  | (a, b), Or.inl hc =>
    rw [hc] at h
    have h1 : (Cyclo4.c4mul LibInt.intR (0, 1) (a, b)).1 = a := congrArg Prod.fst h
    have h2 : (Cyclo4.c4mul LibInt.intR (0, 1) (a, b)).2 = b := congrArg Prod.snd h
    change 0 * a + -(1 * b) = a at h1
    change 0 * b + 1 * a = b at h2
    have hb' : b = a := by rw [← h2]; lib_int
    rw [hb'] at h1
    have ha : a = 0 := int2 a (by rw [show a + a = a - (0 * a + -(1 * a)) by lib_int, h1]; lib_int)
    have hb : b = 0 := by rw [hb', ha]
    rw [ha, hb]; rfl
  | (a, b), Or.inr (Or.inl hc) =>
    rw [hc] at h
    have h1 : (Cyclo4.c4mul LibInt.intR (-1, 0) (a, b)).1 = a := congrArg Prod.fst h
    have h2 : (Cyclo4.c4mul LibInt.intR (-1, 0) (a, b)).2 = b := congrArg Prod.snd h
    change -1 * a + -(0 * b) = a at h1
    change -1 * b + 0 * a = b at h2
    have ha : a = 0 := int2 a (by rw [show a + a = a - (-1 * a + -(0 * b)) by lib_int, h1]; lib_int)
    have hb : b = 0 := int2 b (by rw [show b + b = b - (-1 * b + 0 * a) by lib_int, h2]; lib_int)
    rw [ha, hb]; rfl
  | (a, b), Or.inr (Or.inr hc) =>
    rw [hc] at h
    have h1 : (Cyclo4.c4mul LibInt.intR (0, -1) (a, b)).1 = a := congrArg Prod.fst h
    have h2 : (Cyclo4.c4mul LibInt.intR (0, -1) (a, b)).2 = b := congrArg Prod.snd h
    change 0 * a + -(-1 * b) = a at h1
    change 0 * b + -1 * a = b at h2
    have ha' : a = b := by rw [← h1]; lib_int
    rw [ha'] at h2
    have hb : b = 0 := int2 b (by rw [show b + b = b - (0 * b + -1 * b) by lib_int, h2]; lib_int)
    have ha : a = 0 := by rw [ha', hb]
    rw [ha, hb]; rfl

def LL : List (Zp (4 * n + 3 + 1)) := CMInert.allZ (4 * n + 3 + 1) ((4 * n + 3 + 1) + 1)

/-- **Σ_x χ(x) = 0.** -/
theorem chi4_sum (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : sumK (Cyclo4.cyc4 LibInt.intR) (chi4 n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := by
  match PowerSum.exists_nonroot (4 * n + 3) hpr n (by rw [show 4 * n + 3 = (n + 1) + (3 * n + 2) by lib_nat]; exact Nat.le_add_right _ _) with
  | ⟨x0, hx0, hn⟩ =>
    have hre := reindex (Cyclo4.cyc4 LibInt.intR) _ (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) ((ring (4 * n + 3 + 1)).mul x0) ((ring (4 * n + 3 + 1)).mul (pw (ring (4 * n + 3 + 1)) x0 (4 * n + 3)))
      (fun x => by rw [← (ring (4 * n + 3 + 1)).mul_assoc, inv_exists (4 * n + 3) hpr x0 hx0, (ring (4 * n + 3 + 1)).one_mul])
      (fun y => by rw [← (ring (4 * n + 3 + 1)).mul_assoc, (ring (4 * n + 3 + 1)).mul_comm x0, inv_exists (4 * n + 3) hpr x0 hx0, (ring (4 * n + 3 + 1)).one_mul]) (chi4 n ι)
    have e : sumK (Cyclo4.cyc4 LibInt.intR) (fun x => chi4 n ι ((ring (4 * n + 3 + 1)).mul x0 x)) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι x0) (sumK (Cyclo4.cyc4 LibInt.intR) (chi4 n ι) (LL n)) := by
      rw [mul_sumK]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun x => chi4_mul n hpr ι hi x0 x) _
    have hre' : (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι x0) (sumK (Cyclo4.cyc4 LibInt.intR) (chi4 n ι) (LL n)) = sumK (Cyclo4.cyc4 LibInt.intR) (chi4 n ι) (LL n) := e.symm.trans hre
    match exists_j n hpr ι hi x0 hx0 with
    | ⟨j, hj, ej⟩ =>
      rw [val4 n hpr ι hi x0 hx0 j hj ej] at hre'
      match j, hj with
      | 0, _ => exact absurd ej hn
      | 1, _ => exact kill4 _ _ (Or.inl rfl) hre'
      | 2, _ => exact kill4 _ _ (Or.inr (Or.inl rfl)) hre'
      | 3, _ => exact kill4 _ _ (Or.inr (Or.inr rfl)) hre'
      | k + 4, hk => exact absurd hk (fun h => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 k) h))

end QuartChar

#print axioms QuartChar.cancel
#print axioms QuartChar.n1
#print axioms QuartChar.i_ne_one
#print axioms QuartChar.i_ne_neg
#print axioms QuartChar.ni_ne_one
#print axioms QuartChar.ni_ne_i
#print axioms QuartChar.ni_ne_neg
#print axioms QuartChar.four_cases
#print axioms QuartChar.xN4
#print axioms QuartChar.exists_j
#print axioms QuartChar.val4
#print axioms QuartChar.i4
#print axioms QuartChar.reduce4
#print axioms QuartChar.chi4_mul
#print axioms QuartChar.chi4_neg1
#print axioms QuartChar.kill4
#print axioms QuartChar.chi4_sum
