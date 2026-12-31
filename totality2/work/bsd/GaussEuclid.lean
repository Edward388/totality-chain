/-
  bsd/GaussEuclid.lean — T39 goal BB-1q-2 (toward unique factorization in Z[i] by primary primes): the Euclidean
  algorithm in the Gaussian integers. For all a, b there is a common divisor g of a and b that is a combination
  g = x a + y b (gauss_bezout), by descent on the norm of b with the division of bsd/GaussDiv.
    pe          componentwise equality of pairs
    sq_zero     x x + y y = 0 gives x = 0 and y = 0 (integers)
    comb_id     x b + y r = y (q b + r) + (x - y q) b
    dvd_id      q (g c) + g d = g (q c + d)
    bez_fuel    the descent, by fuel on the norm
    gauss_bezout  g = x a + y b with g | a and g | b
  Lean 4 core plus bsd/GaussDiv. Proofs by hand.
-/
import bsd.GaussDiv

namespace GaussEuclid
open LibGcd LibInt LibIntOrder EulerMatch GaussDiv

/-- Componentwise subtraction. -/
def gsubL (u v : Int × Int) : Int × Int := (u.1 - v.1, u.2 - v.2)

/-- The norm. -/
def gnormI (u : Int × Int) : Int := u.1 * u.1 + u.2 * u.2

/-- Divisibility in Z[i]. -/
def GDvd (g a : Int × Int) : Prop := ∃ c, a = gmul g c

theorem pe (a b c d : Int) (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by
  rw [h1, h2]

/-- A natural number with square zero is zero. -/
theorem nat_sq_zero (k : Nat) (h : k * k = 0) : k = 0 :=
  match k, h with
  | 0, _ => rfl
  | k + 1, h => by
    have e : (k + 1) * (k + 1) = ((k + 1) * k + k) + 1 := rfl
    rw [e] at h
    exact Nat.noConfusion h

/-- An integer with square zero is zero. -/
theorem int_sq_zero : ∀ x : Int, x * x = 0 → x = 0
  | .ofNat k, h => by
    have h' : Int.ofNat (k * k) = Int.ofNat 0 := h
    rw [nat_sq_zero k (Int.ofNat.inj h')]
    rfl
  | .negSucc k, h => by
    have h' : Int.ofNat ((k + 1) * (k + 1)) = Int.ofNat 0 := h
    exact Nat.noConfusion (Int.ofNat.inj h')

/-- **A sum of two squares is zero only at zero.** -/
theorem sq_zero (x y : Int) (h : x * x + y * y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨u, hu⟩ := sq_nonneg' x
  obtain ⟨v, hv⟩ := sq_nonneg' y
  have e : Int.ofNat (u + v) = Int.ofNat 0 := by
    show Int.ofNat u + Int.ofNat v = 0
    rw [← hu, ← hv]
    exact h
  have huv := Int.ofNat.inj e
  match u, v, huv with
  | 0, 0, _ =>
    exact ⟨int_sq_zero x hu, int_sq_zero y hv⟩
  | u + 1, v, huv =>
    rw [Nat.succ_add] at huv
    exact Nat.noConfusion huv
  | 0, v + 1, huv =>
    exact Nat.noConfusion huv

/-- **The combination identity.** -/
theorem comb_id (x1 x2 y1 y2 q1 q2 b1 b2 r1 r2 : Int) :
    gadd (gmul (x1, x2) (b1, b2)) (gmul (y1, y2) (r1, r2)) =
      gadd (gmul (y1, y2) (gadd (gmul (q1, q2) (b1, b2)) (r1, r2))) (gmul (gsubL (x1, x2) (gmul (y1, y2) (q1, q2))) (b1, b2)) := by
  show (((x1 * b1 - x2 * b2) + (y1 * r1 - y2 * r2)), ((x1 * b2 + x2 * b1) + (y1 * r2 + y2 * r1))) = (((y1 * ((q1 * b1 - q2 * b2) + r1) - y2 * ((q1 * b2 + q2 * b1) + r2)) + ((x1 - (y1 * q1 - y2 * q2)) * b1 - (x2 - (y1 * q2 + y2 * q1)) * b2)), ((y1 * ((q1 * b2 + q2 * b1) + r2) + y2 * ((q1 * b1 - q2 * b2) + r1)) + ((x1 - (y1 * q1 - y2 * q2)) * b2 + (x2 - (y1 * q2 + y2 * q1)) * b1)))
  exact pe _ _ _ _ (by lib_int) (by lib_int)

/-- **The divisibility identity.** -/
theorem dvd_id (q1 q2 g1 g2 c1 c2 d1 d2 : Int) :
    gadd (gmul (q1, q2) (gmul (g1, g2) (c1, c2))) (gmul (g1, g2) (d1, d2)) =
      gmul (g1, g2) (gadd (gmul (q1, q2) (c1, c2)) (d1, d2)) := by
  show (((q1 * (g1 * c1 - g2 * c2) - q2 * (g1 * c2 + g2 * c1)) + (g1 * d1 - g2 * d2)), ((q1 * (g1 * c2 + g2 * c1) + q2 * (g1 * c1 - g2 * c2)) + (g1 * d2 + g2 * d1))) = ((g1 * ((q1 * c1 - q2 * c2) + d1) - g2 * ((q1 * c2 + q2 * c1) + d2)), (g1 * ((q1 * c2 + q2 * c1) + d2) + g2 * ((q1 * c1 - q2 * c2) + d1)))
  exact pe _ _ _ _ (by lib_int) (by lib_int)

/-- **The descent.** -/
theorem bez_fuel : ∀ (F n : Nat) (a b : Int × Int), n < F → gnormI b = Int.ofNat n →
    ∃ g x y : Int × Int, g = gadd (gmul x a) (gmul y b) ∧ GDvd g a ∧ GDvd g b
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | F + 1, 0, (a1, a2), (b1, b2), _, hb => by
    have z := sq_zero b1 b2 hb
    rw [z.1, z.2]
    refine ⟨(a1, a2), (1, 0), (0, 0), ?_, ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩⟩
    · show (a1, a2) = ((1 * a1 - 0 * a2) + (0 * 0 - 0 * 0), (1 * a2 + 0 * a1) + (0 * 0 + 0 * 0))
      exact pe _ _ _ _ (by lib_int) (by lib_int)
    · show (a1, a2) = (a1 * 1 - a2 * 0, a1 * 0 + a2 * 1)
      exact pe _ _ _ _ (by lib_int) (by lib_int)
    · show ((0 : Int), (0 : Int)) = (a1 * 0 - a2 * 0, a1 * 0 + a2 * 0)
      exact pe _ _ _ _ (by lib_int) (by lib_int)
  | F + 1, n + 1, a, b, hF, hb => by
    obtain ⟨q, r, ha, m, hr, hm⟩ := gauss_div a b (n + 1) (Nat.zero_lt_succ n) hb
    have hmF : m < F := Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ hF)
    obtain ⟨g, x, y, hg, ⟨c, hc⟩, ⟨d, hd⟩⟩ := bez_fuel F m b r hmF hr
    refine ⟨g, y, gsubL x (gmul y q), ?_, ⟨gadd (gmul q c) d, ?_⟩, ⟨c, hc⟩⟩
    · rw [hg, ha]
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      obtain ⟨q1, q2⟩ := q
      obtain ⟨b1, b2⟩ := b
      obtain ⟨r1, r2⟩ := r
      exact comb_id x1 x2 y1 y2 q1 q2 b1 b2 r1 r2
    · rw [ha, hc, hd]
      obtain ⟨q1, q2⟩ := q
      obtain ⟨g1, g2⟩ := g
      obtain ⟨c1, c2⟩ := c
      obtain ⟨d1, d2⟩ := d
      exact dvd_id q1 q2 g1 g2 c1 c2 d1 d2

/-- **Bezout in Z[i]: a common divisor that is a combination.** -/
theorem gauss_bezout (a b : Int × Int) :
    ∃ g x y : Int × Int, g = gadd (gmul x a) (gmul y b) ∧ GDvd g a ∧ GDvd g b := by
  obtain ⟨n, hn⟩ : ∃ n, gnormI b = Int.ofNat n := by
    obtain ⟨u, hu⟩ := sq_nonneg' b.1
    obtain ⟨v, hv⟩ := sq_nonneg' b.2
    exact ⟨u + v, by show intR.mul b.1 b.1 + intR.mul b.2 b.2 = Int.ofNat (u + v); rw [hu, hv]; rfl⟩
  exact bez_fuel (n + 1) n a b (Nat.lt_succ_self n) hn

end GaussEuclid

#print axioms GaussEuclid.gsubL
#print axioms GaussEuclid.gnormI
#print axioms GaussEuclid.GDvd
#print axioms GaussEuclid.pe
#print axioms GaussEuclid.nat_sq_zero
#print axioms GaussEuclid.int_sq_zero
#print axioms GaussEuclid.sq_zero
#print axioms GaussEuclid.comb_id
#print axioms GaussEuclid.dvd_id
#print axioms GaussEuclid.bez_fuel
#print axioms GaussEuclid.gauss_bezout
