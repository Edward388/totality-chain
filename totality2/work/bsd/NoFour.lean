/-
  bsd/NoFour.lean — T39 cycle 279 (goal G22): no rational point of E_n : y² = x³ − n²x doubles to a 2-torsion point,
  every n ≥ 1 — so E_n(Q) has no point of order 4, axiom-free (no reduction mod p, no citation).

  Lean 4 core plus lib/IntRing (lib_int, int_noZD), bsd/TorsionImage (neg_not_sq, no_sqrt2). A point with y ≠ 0 is
  P = (X/b², c/b³), b, c > 0, c² = X³ − n²Xb⁴. Its double has x(2P) = U²/V² with U = X² + n²b⁴, V = 2cb, and
      W² = U² + nV²,   W = X² + 2nXb² − n²b⁴                                     (w_sq, a polynomial identity on E)
  Then x(2P) = 0 needs U = 0, x(2P) = −n needs U² + nV² = 0, and x(2P) = n gives W² = 2U², √2 ∈ Q — all impossible:
    not_zero, not_neg, not_pos;  no_four: x(2P) ∉ {0, n, −n}, i.e. 2P ∉ E[2] \ {O}.
-/
import lib.IntRing
import bsd.TorsionImage

namespace NoFour
open LibInt TorsionImage

theorem sq_nat : ∀ X : Int, ∃ a : Nat, X * X = Int.ofNat (a * a)
  | Int.ofNat a => ⟨a, rfl⟩
  | Int.negSucc k => ⟨k + 1, rfl⟩

theorem w_sq (X n b c : Int) (hc : c * c = X * X * X - n * n * X * (b * b * b * b)) :
    (X * X + 2 * n * X * (b * b) - n * n * (b * b * b * b)) * (X * X + 2 * n * X * (b * b) - n * n * (b * b * b * b))
      = (X * X + n * n * (b * b * b * b)) * (X * X + n * n * (b * b * b * b)) + n * ((2 * c * b) * (2 * c * b)) := by
  have e : n * ((2 * c * b) * (2 * c * b)) = 4 * n * (b * b) * (c * c) := by lib_int
  rw [e, hc]; lib_int

theorem u_pos (n b a : Nat) (hn : 0 < n) (hb : 0 < b) : 0 < a * a + n * n * (b * b * b * b) := by
  cases h : a * a + n * n * (b * b * b * b) with
  | succ k => exact Nat.succ_pos k
  | zero =>
    have hbb : 0 < b * b := Nat.mul_pos hb hb
    have : a * a + (n * n) * ((b * b) * (b * b)) ≠ 0 := neg_not_sq a (n * n) (b * b) (Nat.mul_pos hn hn) hbb
    exact absurd (by rw [← h]; exact (congrArg (a * a + ·) (by lib_nat))) this

theorem U_nat (X : Int) (n b : Nat) : ∃ u : Nat, 0 < n → 0 < b → 0 < u ∧
    X * X + (n : Int) * n * ((b : Int) * b * b * b) = Int.ofNat u := by
  have ⟨a, ha⟩ := sq_nat X
  exact ⟨a * a + n * n * (b * b * b * b), fun hn hb => ⟨u_pos n b a hn hb, by rw [ha]; rfl⟩⟩

/-- **2P ≠ (0, 0).** -/
theorem not_zero (X : Int) (n b : Nat) (hn : 0 < n) (hb : 0 < b) :
    (X * X + (n : Int) * n * ((b : Int) * b * b * b)) * (X * X + (n : Int) * n * ((b : Int) * b * b * b)) ≠ 0 := by
  have ⟨u, hu⟩ := U_nat X n b
  have ⟨hpos, he⟩ := hu hn hb
  rw [he]
  intro h
  cases int_noZD _ _ h with
  | inl h1 => rw [Int.ofNat.inj h1] at hpos; exact Nat.lt_irrefl 0 hpos
  | inr h1 => rw [Int.ofNat.inj h1] at hpos; exact Nat.lt_irrefl 0 hpos

/-- **2P ≠ (−n, 0).** -/
theorem not_neg (X : Int) (n b c : Nat) (hn : 0 < n) (hb : 0 < b) (hc : 0 < c) :
    (X * X + (n : Int) * n * ((b : Int) * b * b * b)) * (X * X + (n : Int) * n * ((b : Int) * b * b * b))
      ≠ -(n : Int) * ((2 * (c : Int) * b) * (2 * (c : Int) * b)) := by
  have ⟨u, hu⟩ := U_nat X n b
  have ⟨_, he⟩ := hu hn hb
  rw [he]
  intro h
  have h2 : Int.ofNat (u * u + n * ((2 * c * b) * (2 * c * b))) = (0 : Int) := by
    have : Int.ofNat (u * u + n * ((2 * c * b) * (2 * c * b)))
        = Int.ofNat u * Int.ofNat u + (n : Int) * ((2 * (c : Int) * b) * (2 * (c : Int) * b)) := rfl
    rw [this, h]; lib_int
  have hv : 0 < 2 * c * b := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 1) hc) hb
  exact neg_not_sq u n (2 * c * b) hn hv (Int.ofNat.inj h2)

/-- **2P ≠ (n, 0)** (√2 is irrational). -/
theorem not_pos (X : Int) (n b c : Nat) (hn : 0 < n) (hb : 0 < b)
    (hcurve : (c : Int) * c = X * X * X - n * n * X * ((b : Int) * b * b * b)) :
    (X * X + (n : Int) * n * ((b : Int) * b * b * b)) * (X * X + (n : Int) * n * ((b : Int) * b * b * b))
      ≠ (n : Int) * ((2 * (c : Int) * b) * (2 * (c : Int) * b)) := by
  intro h
  have w := w_sq X n b c hcurve
  rw [← h] at w
  have ⟨u, hu⟩ := U_nat X n b
  have ⟨hpos, he⟩ := hu hn hb
  rw [he] at w
  have ⟨k, hk⟩ := sq_nat (X * X + 2 * n * X * (b * b) - n * n * (b * b * b * b))
  rw [hk] at w
  have w2 : Int.ofNat (k * k) = Int.ofNat (2 * (u * u)) := by
    rw [w]; show Int.ofNat u * Int.ofNat u + Int.ofNat u * Int.ofNat u = (2 : Int) * (Int.ofNat u * Int.ofNat u); lib_int
  exact no_sqrt2 u u (Nat.le_refl u) hpos k (Int.ofNat.inj w2)

/-- **No rational point of order 4 on E_n**: for P = (X/b², c/b³) on E_n with b, c > 0, x(2P) = U²/V² is none of
    0, n, −n. -/
theorem no_four (X : Int) (n b c : Nat) (hn : 0 < n) (hb : 0 < b) (hc : 0 < c)
    (hcurve : (c : Int) * c = X * X * X - n * n * X * ((b : Int) * b * b * b)) :
    let U := X * X + (n : Int) * n * ((b : Int) * b * b * b)
    let V := 2 * (c : Int) * b
    U * U ≠ 0 ∧ U * U ≠ -(n : Int) * (V * V) ∧ U * U ≠ (n : Int) * (V * V) :=
  ⟨not_zero X n b hn hb, not_neg X n b c hn hb hc, not_pos X n b c hn hb hcurve⟩

end NoFour

#print axioms NoFour.sq_nat
#print axioms NoFour.w_sq
#print axioms NoFour.not_zero
#print axioms NoFour.not_neg
#print axioms NoFour.not_pos
#print axioms NoFour.no_four
