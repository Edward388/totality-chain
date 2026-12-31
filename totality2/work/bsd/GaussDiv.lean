/-
  bsd/GaussDiv.lean — T39 goal BB-1q-1 (toward unique factorization in Z[i] by primary primes): division with
  remainder in the Gaussian integers, with the norm of the remainder smaller than the norm of the divisor.
    center      r < n gives r = s + n·d with s = ±t and t + t <= n (the centered remainder)
    pair_id     for r = a − q·b: (r1 b1 + r2 b2, r2 b1 − r1 b2) = c − n·q, c = a·conj(b), n = N(b)
    lagrange    (x1² + x2²)(y1² + y2²) = (x1 y1 + x2 y2)² + (x2 y1 − x1 y2)²
    small       m·n = t1² + t2², t1 + t1 <= n, t2 + t2 <= n, 0 < n give m < n
    gauss_div   0 < n = N(b) gives q, r with a = q·b + r and N(r) = m < n
  Lean 4 core plus bsd/IntDivMod, bsd/EulerMatch (gmul, gadd), lib/Gcd (le_dest), lib/IntOrder (sq_nonneg'),
  lib/IntRing (lib_int). Proofs by hand.
-/
import bsd.IntDivMod
import bsd.EulerMatch
import lib.IntOrder

namespace GaussDiv
open LibGcd LibInt LibIntOrder EulerMatch

/-- **The centered remainder.** -/
theorem center (n r : Nat) (hr : r < n) :
    ∃ (t : Nat) (s d : Int), Int.ofNat r = s + Int.ofNat n * d ∧ (s = Int.ofNat t ∨ s = -Int.ofNat t) ∧ t + t ≤ n := by
  match Nat.decLe (r + r) n with
  | isTrue h => exact ⟨r, Int.ofNat r, 0, by lib_int, Or.inl rfl, h⟩
  | isFalse h =>
    obtain ⟨k, hk⟩ := le_dest (Nat.le_of_lt hr)
    subst hk
    have h1 : r + k < r + r := Nat.gt_of_not_le h
    have h2 : k < r := Nat.lt_of_add_lt_add_left h1
    refine ⟨k, -Int.ofNat k, 1, ?_, Or.inr rfl, ?_⟩
    · show Int.ofNat r = -Int.ofNat k + (Int.ofNat r + Int.ofNat k) * 1
      lib_int
    · have h3 : k + k ≤ r + k := Nat.add_le_add_right (Nat.le_of_lt h2) k
      exact h3

/-- The two coordinates of r·conj(b) for r = a − q·b. -/
theorem pair_id (a1 a2 b1 b2 q1 q2 : Int) :
    (a1 - (q1 * b1 - q2 * b2)) * b1 + (a2 - (q1 * b2 + q2 * b1)) * b2 = (a1 * b1 + a2 * b2) - q1 * (b1 * b1 + b2 * b2) ∧
    (a2 - (q1 * b2 + q2 * b1)) * b1 - (a1 - (q1 * b1 - q2 * b2)) * b2 = (a2 * b1 - a1 * b2) - q2 * (b1 * b1 + b2 * b2) :=
  ⟨by lib_int, by lib_int⟩

/-- **Lagrange's two-square identity.** -/
theorem lagrange (x1 x2 y1 y2 : Int) :
    (x1 * x1 + x2 * x2) * (y1 * y1 + y2 * y2) = (x1 * y1 + x2 * y2) * (x1 * y1 + x2 * y2) + (x2 * y1 - x1 * y2) * (x2 * y1 - x1 * y2) := by
  lib_int

/-- A signed square is the square of its size. -/
theorem sq_pm (s : Int) (t : Nat) (h : s = Int.ofNat t ∨ s = -Int.ofNat t) : s * s = Int.ofNat (t * t) := by
  cases h with
  | inl e => rw [e]; rfl
  | inr e => rw [e, show -Int.ofNat t * -Int.ofNat t = Int.ofNat t * Int.ofNat t by lib_int]; rfl

/-- 1 + x = 0 is impossible in Nat. -/
theorem one_add_ne (x : Nat) (h : 1 + x = 0) : False := by
  rw [Nat.add_comm] at h
  exact Nat.noConfusion h

/-- **The norm bound.** -/
theorem small (m n t1 t2 : Nat) (hn : 0 < n) (hm : m * n = t1 * t1 + t2 * t2) (h1 : t1 + t1 ≤ n) (h2 : t2 + t2 ≤ n) :
    m < n := by
  cases Nat.lt_or_ge m n with
  | inl h => exact h
  | inr h =>
    exfalso
    obtain ⟨j, hj⟩ := le_dest h
    obtain ⟨k1, e1⟩ := le_dest (Nat.mul_le_mul h1 h1)
    obtain ⟨k2, e2⟩ := le_dest (Nat.mul_le_mul h2 h2)
    obtain ⟨p, ep⟩ := le_dest (Nat.mul_le_mul hn hn)
    subst hj
    have E1 : Int.ofNat (n * n) = Int.ofNat ((t1 + t1) * (t1 + t1) + k1) := congrArg Int.ofNat e1
    have E2 : Int.ofNat (n * n) = Int.ofNat ((t2 + t2) * (t2 + t2) + k2) := congrArg Int.ofNat e2
    have E3 : Int.ofNat ((n + j) * n) = Int.ofNat (t1 * t1 + t2 * t2) := congrArg Int.ofNat hm
    have E4 : Int.ofNat (n * n) = Int.ofNat (1 * 1 + p) := congrArg Int.ofNat ep
    have F : Int.ofNat (1 + (p + (n * n + 4 * (j * n) + k1 + k2))) = 0 := by
      show 1 + (Int.ofNat p + (Int.ofNat n * Int.ofNat n + 4 * (Int.ofNat j * Int.ofNat n) + Int.ofNat k1 + Int.ofNat k2)) = 0
      have G : 1 + (Int.ofNat p + (Int.ofNat n * Int.ofNat n + 4 * (Int.ofNat j * Int.ofNat n) + Int.ofNat k1 + Int.ofNat k2)) =
          (Int.ofNat (1 * 1 + p) - Int.ofNat (n * n)) + (Int.ofNat (n * n) - Int.ofNat ((t1 + t1) * (t1 + t1) + k1)) * (-1)
            + (Int.ofNat (n * n) - Int.ofNat ((t2 + t2) * (t2 + t2) + k2)) * (-1) + 4 * (Int.ofNat ((n + j) * n) - Int.ofNat (t1 * t1 + t2 * t2)) := by
        show 1 + (Int.ofNat p + (Int.ofNat n * Int.ofNat n + 4 * (Int.ofNat j * Int.ofNat n) + Int.ofNat k1 + Int.ofNat k2)) =
          ((1 * 1 + Int.ofNat p) - Int.ofNat n * Int.ofNat n) + (Int.ofNat n * Int.ofNat n - ((Int.ofNat t1 + Int.ofNat t1) * (Int.ofNat t1 + Int.ofNat t1) + Int.ofNat k1)) * (-1)
            + (Int.ofNat n * Int.ofNat n - ((Int.ofNat t2 + Int.ofNat t2) * (Int.ofNat t2 + Int.ofNat t2) + Int.ofNat k2)) * (-1) + 4 * ((Int.ofNat n + Int.ofNat j) * Int.ofNat n - (Int.ofNat t1 * Int.ofNat t1 + Int.ofNat t2 * Int.ofNat t2))
        lib_int
      rw [G, ← E1, ← E2, ← E3, ← E4]
      lib_int
    exact one_add_ne _ (Int.ofNat.inj F)

/-- **Division with remainder in Z[i].** -/
theorem gauss_div (a b : Int × Int) (n : Nat) (hn : 0 < n) (hb : b.1 * b.1 + b.2 * b.2 = Int.ofNat n) :
    ∃ q r : Int × Int, a = gadd (gmul q b) r ∧ ∃ m : Nat, r.1 * r.1 + r.2 * r.2 = Int.ofNat m ∧ m < n := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨q1, r1, hr1, e1⟩ := IntDivMod.int_divmod n hn (a1 * b1 + a2 * b2)
  obtain ⟨q2, r2, hr2, e2⟩ := IntDivMod.int_divmod n hn (a2 * b1 - a1 * b2)
  obtain ⟨t1, s1, d1, f1, g1, k1⟩ := center n r1 hr1
  obtain ⟨t2, s2, d2, f2, g2, k2⟩ := center n r2 hr2
  obtain ⟨Q1, hQ1⟩ : ∃ x : Int, x = q1 + d1 := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ x : Int, x = q2 + d2 := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ x : Int, x = a1 - (Q1 * b1 - Q2 * b2) := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ x : Int, x = a2 - (Q1 * b2 + Q2 * b1) := ⟨_, rfl⟩
  have hb' : b1 * b1 + b2 * b2 = Int.ofNat n := hb
  have c1 : R1 * b1 + R2 * b2 = s1 := by
    rw [hR1, hR2, (pair_id a1 a2 b1 b2 Q1 Q2).1, hb', e1, f1, hQ1]
    lib_int
  have c2 : R2 * b1 - R1 * b2 = s2 := by
    rw [hR1, hR2, (pair_id a1 a2 b1 b2 Q1 Q2).2, hb', e2, f2, hQ2]
    lib_int
  obtain ⟨u1, hu1⟩ := sq_nonneg' R1
  obtain ⟨u2, hu2⟩ := sq_nonneg' R2
  have hN : R1 * R1 + R2 * R2 = Int.ofNat (u1 + u2) := by
    show intR.mul R1 R1 + intR.mul R2 R2 = Int.ofNat (u1 + u2)
    rw [hu1, hu2]
    rfl
  have hL : Int.ofNat ((u1 + u2) * n) = Int.ofNat (t1 * t1 + t2 * t2) := by
    show Int.ofNat (u1 + u2) * Int.ofNat n = Int.ofNat (t1 * t1) + Int.ofNat (t2 * t2)
    rw [← hN, ← hb', lagrange, c1, c2, sq_pm s1 t1 g1, sq_pm s2 t2 g2]
  refine ⟨(Q1, Q2), (R1, R2), ?_, u1 + u2, hN, small _ n t1 t2 hn (Int.ofNat.inj hL) k1 k2⟩
  show (a1, a2) = ((Q1 * b1 - Q2 * b2) + R1, (Q1 * b2 + Q2 * b1) + R2)
  rw [hR1, hR2, show (Q1 * b1 - Q2 * b2) + (a1 - (Q1 * b1 - Q2 * b2)) = a1 by lib_int,
    show (Q1 * b2 + Q2 * b1) + (a2 - (Q1 * b2 + Q2 * b1)) = a2 by lib_int]

end GaussDiv

#print axioms GaussDiv.center
#print axioms GaussDiv.pair_id
#print axioms GaussDiv.lagrange
#print axioms GaussDiv.sq_pm
#print axioms GaussDiv.one_add_ne
#print axioms GaussDiv.small
#print axioms GaussDiv.gauss_div
