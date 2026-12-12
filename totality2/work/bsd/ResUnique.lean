/-
  bsd/ResUnique.lean — T39 (goal G289e-5, piece d): residues below p that are congruent mod p are equal,
    res_unique   a, b < p, p ∣ (a − b) in ℤ ⇒ a = b,
    idv_trans    p ∣ (A − B), p ∣ (B − C) ⇒ p ∣ (A − C),
  used to pass from integer congruences (QuadShift) to the residue tables of bsd/Res97.
  Lean 4 core plus lib/Gcd (IDv), lib/ModN (div_unique), lib/IntRing (lib_int).
-/
import lib.Gcd
import lib.ModN

namespace ResUnique
open LibGcd LibInt

theorem idv_trans (p A B C : Int) (h1 : IDv p (A - B)) (h2 : IDv p (B - C)) : IDv p (A - C) := by
  obtain ⟨c1, e1⟩ := h1
  obtain ⟨c2, e2⟩ := h2
  exact ⟨c1 + c2, by
    calc A - C = (A - B) + (B - C) := by lib_int
      _ = p * c1 + p * c2 := by rw [e1, e2]
      _ = p * (c1 + c2) := by lib_int⟩

/-- b = a + p·(k + 1) with b < p is impossible -/
theorem big_ne (a b p k : Nat) (hb : b < p) (h : b = a + p * (k + 1)) : False := by
  have h1 : p ≤ b := by
    rw [h, show a + p * (k + 1) = p + (a + p * k) by lib_nat]
    exact le_add' p (a + p * k)
  exact Nat.lt_irrefl b (Nat.lt_of_lt_of_le hb h1)

/-- **a, b < p, p ∣ (a − b) ⇒ a = b** -/
theorem res_unique (p a b : Nat) (ha : a < p) (hb : b < p) (h : IDv (Int.ofNat p) (Int.ofNat a - Int.ofNat b)) :
    a = b := by
  obtain ⟨c, hc⟩ := h
  cases c with
  | ofNat k =>
    have e : Int.ofNat a = Int.ofNat (p * k + b) := by
      show Int.ofNat a = Int.ofNat p * Int.ofNat k + Int.ofNat b
      calc Int.ofNat a = (Int.ofNat a - Int.ofNat b) + Int.ofNat b := by lib_int
        _ = Int.ofNat p * Int.ofNat k + Int.ofNat b := by rw [hc]
    have e' := Int.ofNat.inj e
    exact ((LibMod.div_unique 0 k a b ha hb (by rw [e']; lib_nat)).2)
  | negSucc k =>
    have e : Int.ofNat b = Int.ofNat (a + p * (k + 1)) := by
      show Int.ofNat b = Int.ofNat a + Int.ofNat p * (Int.ofNat k + 1)
      calc Int.ofNat b = Int.ofNat a - (Int.ofNat a - Int.ofNat b) := by lib_int
        _ = Int.ofNat a - Int.ofNat p * Int.negSucc k := by rw [hc]
        _ = Int.ofNat a - Int.ofNat p * (-(Int.ofNat k + 1)) := rfl
        _ = Int.ofNat a + Int.ofNat p * (Int.ofNat k + 1) := by lib_int
    exact (big_ne a b p k hb (Int.ofNat.inj e)).elim

end ResUnique

#print axioms ResUnique.idv_trans
#print axioms ResUnique.big_ne
#print axioms ResUnique.res_unique
