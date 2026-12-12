/-
  bsd/IntModel.lean — T39 (goal G289e-6c): the denominator of x on y² = x³ − K·x is a square.
  If x = p/q (q > 0, gcd(|p|, q) = 1) and y = r/s satisfy y² = x³ − K·x, i.e. r²·q³ = s²·p(p² − K·q²), then q = t² and
  p(p² − K·t⁴) = Y² for an integer Y (the coprime integral model x = X/Z², X = p, Z = t).
    absN_pm        |p| = ±p
    cop_of_bez     u·m + v·n = 1 (integers)  ⇒  m, n coprime
    bez_cube       u·m + v·n = 1  ⇒  u′·m³ + v′·n = 1
    cop_cube       u·q + v·A = 1, A = ±a  ⇒  q³, a coprime
    int_model      the statement above
  Proof: gcd(q, A) = 1 for A = p(p² − Kq²) (A ≡ p³ mod q), so q³·A = (r q³/s)² = m² with q³, A coprime gives
  q³ = u² (bsd/CoprimeSq), then q ∣ u (bsd/SqDvd) and q = t²; finally A·(t³)² = m² gives A = Y² (bsd/SqNat).
  Lean 4 core plus lib/Gcd, lib/RatBase (absN), bsd/SqRes, bsd/SqDvd, bsd/CoprimeSq, bsd/SqNat, bsd/CopReduce.
-/
import bsd.SqNat
import bsd.CopReduce
import lib.RatBase

namespace IntModel
open LibGcd LibInt LibBurnside SqRes

theorem absN_pm : ∀ p : Int, Int.ofNat (LibRat.absN p) = p ∨ Int.ofNat (LibRat.absN p) = -p
  | Int.ofNat _ => Or.inl rfl
  | Int.negSucc _ => Or.inr rfl

theorem cop_of_bez {m n : Nat} {a b : Int} (h : a * Int.ofNat m + b * Int.ofNat n = 1) :
    ∀ d, d ∣ m → d ∣ n → d = 1 := fun d ⟨k1, h1⟩ ⟨k2, h2⟩ => by
  apply dvd_one'
  apply idv_nat
  refine ⟨a * Int.ofNat k1 + b * Int.ofNat k2, ?_⟩
  calc Int.ofNat 1 = a * Int.ofNat m + b * Int.ofNat n := h.symm
    _ = a * Int.ofNat (d * k1) + b * Int.ofNat (d * k2) := by rw [h1, h2]
    _ = Int.ofNat d * (a * Int.ofNat k1 + b * Int.ofNat k2) := by lib_int

theorem bez_cube {u v m n : Int} (h : u * m + v * n = 1) :
    (u * u * u) * (m * m * m) + (3 * u * u * v * m * m + 3 * u * v * v * m * n + v * v * v * n * n) * n = 1 := by
  calc (u * u * u) * (m * m * m) + (3 * u * u * v * m * m + 3 * u * v * v * m * n + v * v * v * n * n) * n
      = (u * m + v * n) * (u * m + v * n) * (u * m + v * n) := by lib_int
    _ = 1 := by rw [h]; lib_int

theorem pm_coef {A : Int} {a : Nat} (hA : PM A a) (W : Int) : ∃ W' : Int, W * A = W' * Int.ofNat a := by
  cases hA with
  | inl e => exact ⟨W, by rw [e]⟩
  | inr e => exact ⟨-W, by rw [e]; lib_int⟩

theorem cop_cube {q : Nat} {A : Int} {an : Nat} (hA : PM A an) {u v : Int} (h : u * Int.ofNat q + v * A = 1) :
    ∀ d, d ∣ q * q * q → d ∣ an → d = 1 := by
  have h3 := bez_cube h
  obtain ⟨W', hW'⟩ := pm_coef hA
    (3 * u * u * v * Int.ofNat q * Int.ofNat q + 3 * u * v * v * Int.ofNat q * A + v * v * v * A * A)
  rw [hW'] at h3
  exact cop_of_bez (a := u * u * u) (b := W')
    ((by lib_int : u * u * u * Int.ofNat (q * q * q) + W' * Int.ofNat an
        = (u * u * u) * (Int.ofNat q * Int.ofNat q * Int.ofNat q) + W' * Int.ofNat an).trans h3)

/-- **The denominator of x is a square.** -/
theorem int_model (K p r : Int) (q s : Nat) (hq : 0 < q) (hs : 0 < s)
    (hpq : ∀ d, d ∣ LibRat.absN p → d ∣ q → d = 1)
    (h : r * r * (Int.ofNat q * Int.ofNat q * Int.ofNat q)
      = Int.ofNat s * Int.ofNat s * (p * (p * p - K * (Int.ofNat q * Int.ofNat q)))) :
    ∃ t : Nat, ∃ Y : Int, q = t * t ∧
      Y * Y = p * (p * p - K * (Int.ofNat (t * t) * Int.ofNat (t * t))) := by
  -- Bezout for (p, q), then for (q, A), then for (q³, A)
  obtain ⟨a, b, hab⟩ := coprime_bezout hpq
  have hap : ∃ a' : Int, a * Int.ofNat (LibRat.absN p) = a' * p := by
    cases absN_pm p with
    | inl e => exact ⟨a, by rw [e]⟩
    | inr e => exact ⟨-a, by rw [e]; lib_int⟩
  obtain ⟨a', ha'⟩ := hap
  have hb1 : a' * p + b * Int.ofNat q = 1 := by rw [← ha']; exact hab
  -- (a′p + bq)³ = 1 and p³ = A + K·p·q²
  have hb2 : (a' * a' * a') * (p * (p * p - K * (Int.ofNat q * Int.ofNat q)))
      + ((a' * a' * a') * K * p * Int.ofNat q + 3 * a' * a' * b * p * p + 3 * a' * b * b * p * Int.ofNat q
          + b * b * b * Int.ofNat q * Int.ofNat q) * Int.ofNat q = 1 := by
    calc (a' * a' * a') * (p * (p * p - K * (Int.ofNat q * Int.ofNat q)))
          + ((a' * a' * a') * K * p * Int.ofNat q + 3 * a' * a' * b * p * p + 3 * a' * b * b * p * Int.ofNat q
            + b * b * b * Int.ofNat q * Int.ofNat q) * Int.ofNat q
        = (a' * p + b * Int.ofNat q) * (a' * p + b * Int.ofNat q) * (a' * p + b * Int.ofNat q) := by lib_int
      _ = 1 := by rw [hb1]; lib_int
  obtain ⟨an, hA⟩ := pm_exists (p * (p * p - K * (Int.ofNat q * Int.ofNat q)))
  have hb2' : ((a' * a' * a') * K * p * Int.ofNat q + 3 * a' * a' * b * p * p + 3 * a' * b * b * p * Int.ofNat q
          + b * b * b * Int.ofNat q * Int.ofNat q) * Int.ofNat q
        + (a' * a' * a') * (p * (p * p - K * (Int.ofNat q * Int.ofNat q))) = 1 := by
    rw [← hb2]; lib_int
  have hcop : ∀ d, d ∣ q * q * q → d ∣ an → d = 1 := cop_cube hA hb2'
  -- q³·A is a square
  have hsq : (Int.ofNat q * Int.ofNat q * Int.ofNat q * (p * (p * p - K * (Int.ofNat q * Int.ofNat q))))
      * (Int.ofNat s * Int.ofNat s)
      = (r * (Int.ofNat q * Int.ofNat q * Int.ofNat q)) * (r * (Int.ofNat q * Int.ofNat q * Int.ofNat q)) := by
    calc (Int.ofNat q * Int.ofNat q * Int.ofNat q * (p * (p * p - K * (Int.ofNat q * Int.ofNat q))))
          * (Int.ofNat s * Int.ofNat s)
        = (Int.ofNat q * Int.ofNat q * Int.ofNat q)
          * (Int.ofNat s * Int.ofNat s * (p * (p * p - K * (Int.ofNat q * Int.ofNat q)))) := by lib_int
      _ = (Int.ofNat q * Int.ofNat q * Int.ofNat q) * (r * r * (Int.ofNat q * Int.ofNat q * Int.ofNat q)) := by rw [h]
      _ = _ := by lib_int
  have hs0 : Int.ofNat s ≠ 0 := CopReduce.ofNat_ne_zero hs
  obtain ⟨m, hm⟩ := SqNat.int_sq_of_mul_sq _ _ _ hs0 hsq
  obtain ⟨mn, hmn⟩ := pm_exists m
  have hQ : PM (Int.ofNat q * Int.ofNat q * Int.ofNat q) (q * q * q) := Or.inl (by lib_int)
  have hnat : (q * q * q) * an = mn * mn := pm_nat_sq hQ hA hmn hm
  obtain ⟨u, hu⟩ := CoprimeSq.coprime_sq (q * q * q) an mn hcop hnat
  -- q ∣ u, q = t²
  have hd : q * q ∣ u * u := ⟨q, by rw [← hu]⟩
  obtain ⟨t, ht⟩ := SqDvd.dvd_of_sq_dvd q u hd
  have hqq : 0 < q * q := CopReduce.nat_pos_mul hq hq
  have hqt : q = t * t := by
    have e : q * (q * q) = (t * t) * (q * q) := by
      rw [show q * (q * q) = q * q * q by lib_nat, hu, ht]; lib_nat
    exact nat_cancel hqq _ _ e
  refine ⟨t, ?_⟩
  -- A·(t³)² = m²
  have ht0 : 0 < t := by
    cases t with
    | zero => rw [hqt] at hq; exact absurd hq (Nat.lt_irrefl 0)
    | succ t' => exact Nat.succ_pos t'
  have ht3 : Int.ofNat (t * t * t) ≠ 0 := CopReduce.ofNat_ne_zero (CopReduce.nat_pos_mul (CopReduce.nat_pos_mul ht0 ht0) ht0)
  have hA2 : (p * (p * p - K * (Int.ofNat (t * t) * Int.ofNat (t * t)))) * (Int.ofNat (t * t * t) * Int.ofNat (t * t * t))
      = m * m := by
    rw [← hm, hqt]; lib_int
  obtain ⟨Y, hY⟩ := SqNat.int_sq_of_mul_sq _ _ _ ht3 hA2
  exact ⟨Y, hqt, hY.symm⟩

end IntModel

#print axioms IntModel.absN_pm
#print axioms IntModel.cop_of_bez
#print axioms IntModel.bez_cube
#print axioms IntModel.pm_coef
#print axioms IntModel.cop_cube
#print axioms IntModel.int_model
