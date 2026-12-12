/-
  bsd/RedPt.lean — T39 goal G906a4-3d2d-2b: the reduced integer model of a rational point given with denominators
  d², d³. If Z² = W(W² − n²d⁴) (the point (W/d², Z/d³) of y² = x³ − n²x), d > 0, then there are λ, D > 0 and
  integers p, r with
      d = λ·D,   W = λ²·p,   Z = λ³·r,   gcd(p, D) = 1 (Bézout),   r² = p(p² − n²D⁴),
  i.e. (p/D², r/D³) is the same point in lowest terms. (bsd/RedFrac twice, bsd/DenCurve.den_sq, bsd/DenSq.sq_dvd.)
    cast_mul, red_eq, red_pt
  Lean 4 core plus bsd/RedFrac, bsd/DenCurve.
-/
import bsd.RedFrac
import bsd.DenCurve

namespace RedPt
open LibGcd LibInt

theorem cast_mul (x y : Nat) : Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := rfl

theorem ne_of_pos {g : Nat} (h : 0 < g) : Int.ofNat g ≠ 0 := fun e => by
  cases g with
  | zero => exact Nat.lt_irrefl 0 h
  | succ k => exact Int.noConfusion e (fun e' => Nat.noConfusion e')

/-- The reduced fractions satisfy the curve relation r²q³ = s²(p³ − n²pq²). -/
theorem red_eq (W Z n p r : Int) (d g q g' s : Nat) (hg : 0 < g)
    (heq : Z * Z = W * (W * W - n * n * (Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d))))
    (hW : W = Int.ofNat g * p) (hq : d * d = g * q) (hZ : Z = Int.ofNat g' * r) (hs : d * d * d = g' * s) :
    r * r * (Int.ofNat q * Int.ofNat q * Int.ofNat q)
      = Int.ofNat s * Int.ofNat s * (p * p * p - n * n * p * Int.ofNat q * Int.ofNat q) := by
  have hQ : Int.ofNat d * Int.ofNat d = Int.ofNat g * Int.ofNat q := by
    rw [← cast_mul, ← cast_mul, hq]
  have hS : Int.ofNat d * Int.ofNat d * Int.ofNat d = Int.ofNat g' * Int.ofNat s := by
    rw [← cast_mul, ← cast_mul, ← cast_mul, hs]
  have G3 : Int.ofNat g * Int.ofNat g * Int.ofNat g ≠ 0 := fun e =>
    match int_noZD _ _ e with
    | Or.inl h => match int_noZD _ _ h with
      | Or.inl h' => ne_of_pos hg h'
      | Or.inr h' => ne_of_pos hg h'
    | Or.inr h => ne_of_pos hg h
  apply CopReduce.int_cancel G3
  calc Int.ofNat g * Int.ofNat g * Int.ofNat g * (r * r * (Int.ofNat q * Int.ofNat q * Int.ofNat q))
      = r * r * ((Int.ofNat g * Int.ofNat q) * (Int.ofNat g * Int.ofNat q) * (Int.ofNat g * Int.ofNat q)) := by lib_int
    _ = r * r * ((Int.ofNat d * Int.ofNat d * Int.ofNat d) * (Int.ofNat d * Int.ofNat d * Int.ofNat d)) := by
        rw [← hQ]; lib_int
    _ = (Int.ofNat g' * r) * (Int.ofNat g' * r) * (Int.ofNat s * Int.ofNat s) := by rw [hS]; lib_int
    _ = W * (W * W - n * n * (Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d))) * (Int.ofNat s * Int.ofNat s) := by
        rw [← hZ, heq]
    _ = Int.ofNat g * Int.ofNat g * Int.ofNat g
          * (Int.ofNat s * Int.ofNat s * (p * p * p - n * n * p * Int.ofNat q * Int.ofNat q)) := by
        rw [hQ, hW]; lib_int

/-- **Reduced integer model.** -/
theorem red_pt (W Z n : Int) (d : Nat) (hd : 0 < d)
    (heq : Z * Z = W * (W * W - n * n * (Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d)))) :
    ∃ (lam D : Nat) (p r a b : Int), 0 < lam ∧ 0 < D ∧ d = lam * D ∧ W = Int.ofNat (lam * lam) * p ∧
      Z = Int.ofNat (lam * lam * lam) * r ∧ b * p + (a * Int.ofNat D) * Int.ofNat D = 1 ∧
      r * r = p * (p * p - n * n * (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D))) := by
  have hd2 : 0 < d * d := Nat.mul_le_mul hd hd
  have hd3 : 0 < d * d * d := Nat.mul_le_mul hd2 hd
  obtain ⟨g, p, q, hg, hW, hq, hq0, a, b, hab⟩ := RedFrac.red_int W (d * d) hd2
  obtain ⟨g', r, s, hg', hZ, hs, hs0, c, e, hce⟩ := RedFrac.red_int Z (d * d * d) hd3
  have key := red_eq W Z n p r d g q g' s hg heq hW hq hZ hs
  obtain ⟨D, hqD, hsD⟩ := DenCurve.den_sq q s hq0 hs0 p r n a b c e hab hce key
  have dv : D * D ∣ d * d := ⟨g, by rw [hq, hqD]; lib_nat⟩
  obtain ⟨lam, hl⟩ := DenSq.sq_dvd D d dv
  have hD : 0 < D := by
    cases D with
    | zero => rw [hl, FTAChain.nzero_mul] at hd; exact absurd hd (Nat.lt_irrefl 0)
    | succ k => exact Nat.succ_pos k
  have hlam : 0 < lam := by
    cases lam with
    | zero => rw [hl] at hd; exact absurd hd (Nat.lt_irrefl 0)
    | succ k => exact Nat.succ_pos k
  have hDD : 0 < D * D := Nat.mul_le_mul hD hD
  have hDDD : 0 < D * D * D := Nat.mul_le_mul hDD hD
  have eg : lam * lam = g := LibBurnside.nat_cancel hDD _ _ (by
    have : d * d = g * (D * D) := by rw [hq, hqD]
    rw [hl] at this; rw [show g * (D * D) = g * (D * D) from rfl, ← this]; lib_nat)
  have eg' : lam * lam * lam = g' := LibBurnside.nat_cancel hDDD _ _ (by
    have : d * d * d = g' * (D * D * D) := by rw [hs, hsD]
    rw [hl] at this; rw [← this]; lib_nat)
  refine ⟨lam, D, p, r, a, b, hlam, hD, by rw [hl]; lib_nat, by rw [eg]; exact hW, by rw [eg']; exact hZ, ?_, ?_⟩
  · rw [← hab, hqD, cast_mul]; lib_int
  · have D6 : Int.ofNat (D * D * D) * Int.ofNat (D * D * D) ≠ 0 := fun e0 =>
      match int_noZD _ _ e0 with
      | Or.inl h => ne_of_pos hDDD h
      | Or.inr h => ne_of_pos hDDD h
    apply CopReduce.int_cancel D6
    rw [hqD, hsD] at key
    rw [cast_mul, cast_mul] at key
    rw [cast_mul, cast_mul]
    calc Int.ofNat D * Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D * Int.ofNat D) * (r * r)
        = r * r * (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D) * (Int.ofNat D * Int.ofNat D)) := by lib_int
      _ = Int.ofNat D * Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D * Int.ofNat D)
          * (p * p * p - n * n * p * (Int.ofNat D * Int.ofNat D) * (Int.ofNat D * Int.ofNat D)) := by rw [key, cast_mul]
      _ = Int.ofNat D * Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D * Int.ofNat D)
          * (p * (p * p - n * n * (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D)))) := by lib_int

end RedPt

#print axioms RedPt.cast_mul
#print axioms RedPt.ne_of_pos
#print axioms RedPt.red_eq
#print axioms RedPt.red_pt
