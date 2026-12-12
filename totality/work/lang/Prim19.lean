/-
  lang/Prim19 — T48/T50: **the primary class** in ℤ[θ], θ = (1 + √−19)/2: ρ(a + bθ) = a + 10b is the reduction mod √−19;
  H19 = {ρ a nonzero square mod 19}. Closed under products and conjugation, ±α normalisation (19 ∤ N), unit uniqueness.
  (Generated, scratchpad genprim.py.)
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.Cop19
import lang.Sq2Prim8
import lang.W36Mul

namespace Prim19

open FTAChain DetChain LibInt Euc19

def rho (z : Int × Int) : Int := z.1 + 10 * z.2

def Prim19 (z : Int × Int) : Prop := ∃ e : Int, rho z = 19 * e + 1 ∨ rho z = 19 * e + 4 ∨ rho z = 19 * e + 5 ∨ rho z = 19 * e + 6 ∨ rho z = 19 * e + 7 ∨ rho z = 19 * e + 9 ∨ rho z = 19 * e + 11 ∨ rho z = 19 * e + 16 ∨ rho z = 19 * e + 17

theorem rho_mul (x y : Int × Int) : rho ((Ring19.ring19 LibInt.intR).mul x y) = rho x * rho y + -(95 * (x.2 * y.2)) := by
  show x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2) + 10 * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2) = (x.1 + 10 * x.2) * (y.1 + 10 * y.2) + -(95 * (x.2 * y.2))
  lib_int

theorem rho_neg (z : Int × Int) : rho (-z.1, -z.2) = -rho z := by
  show -z.1 + 10 * -z.2 = -(z.1 + 10 * z.2); lib_int

theorem mulgenD (u v e f w r s D : Int) (hx : u = D * e + r) (hy : v = D * f + s) :
    u * v + -(5 * D * w) = D * (D * e * f + e * s + r * f + -(5 * w)) + r * s := by
  rw [hx, hy]; lib_int

theorem mulgen (u v e f w r s : Int) (hx : u = 19 * e + r) (hy : v = 19 * f + s) :
    u * v + -(95 * w) = 19 * (19 * e * f + e * s + r * f + -(5 * w)) + r * s :=
  mulgenD u v e f w r s 19 hx hy

set_option maxHeartbeats 0 in
theorem mul_0 (u v e f w : Int) (hx : u = 19 * e + 1) (hy : v = 19 * f + 1 ∨ v = 19 * f + 4 ∨ v = 19 * f + 5 ∨ v = 19 * f + 6 ∨ v = 19 * f + 7 ∨ v = 19 * f + 9 ∨ v = 19 * f + 11 ∨ v = 19 * f + 16 ∨ v = 19 * f + 17) :
    ∃ E : Int, u * v + -(95 * w) = 19 * E + 1 ∨ u * v + -(95 * w) = 19 * E + 4 ∨ u * v + -(95 * w) = 19 * E + 5 ∨ u * v + -(95 * w) = 19 * E + 6 ∨ u * v + -(95 * w) = 19 * E + 7 ∨ u * v + -(95 * w) = 19 * E + 9 ∨ u * v + -(95 * w) = 19 * E + 11 ∨ u * v + -(95 * w) = 19 * E + 16 ∨ u * v + -(95 * w) = 19 * E + 17 := by
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy
  · exact ⟨19 * e * f + e * 1 + 1 * f + -(5 * w) + 0, (Or.inl (by rw [mulgen u v e f w 1 1 hx hy]; generalize 19 * e * f + e * 1 + 1 * f + -(5 * w) = X; lib_int))⟩
  · exact ⟨19 * e * f + e * 4 + 1 * f + -(5 * w) + 0, (Or.inr (Or.inl (by rw [mulgen u v e f w 1 4 hx hy]; generalize 19 * e * f + e * 4 + 1 * f + -(5 * w) = X; lib_int)))⟩
  · exact ⟨19 * e * f + e * 5 + 1 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 1 5 hx hy]; generalize 19 * e * f + e * 5 + 1 * f + -(5 * w) = X; lib_int))))⟩
  · exact ⟨19 * e * f + e * 6 + 1 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 1 6 hx hy]; generalize 19 * e * f + e * 6 + 1 * f + -(5 * w) = X; lib_int)))))⟩
  · exact ⟨19 * e * f + e * 7 + 1 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 1 7 hx hy]; generalize 19 * e * f + e * 7 + 1 * f + -(5 * w) = X; lib_int))))))⟩
  · exact ⟨19 * e * f + e * 9 + 1 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 1 9 hx hy]; generalize 19 * e * f + e * 9 + 1 * f + -(5 * w) = X; lib_int)))))))⟩
  · exact ⟨19 * e * f + e * 11 + 1 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 1 11 hx hy]; generalize 19 * e * f + e * 11 + 1 * f + -(5 * w) = X; lib_int))))))))⟩
  · exact ⟨19 * e * f + e * 16 + 1 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 1 16 hx hy]; generalize 19 * e * f + e * 16 + 1 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 17 + 1 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [mulgen u v e f w 1 17 hx hy]; generalize 19 * e * f + e * 17 + 1 * f + -(5 * w) = X; lib_int)))))))))⟩

set_option maxHeartbeats 0 in
theorem mul_1 (u v e f w : Int) (hx : u = 19 * e + 4) (hy : v = 19 * f + 1 ∨ v = 19 * f + 4 ∨ v = 19 * f + 5 ∨ v = 19 * f + 6 ∨ v = 19 * f + 7 ∨ v = 19 * f + 9 ∨ v = 19 * f + 11 ∨ v = 19 * f + 16 ∨ v = 19 * f + 17) :
    ∃ E : Int, u * v + -(95 * w) = 19 * E + 1 ∨ u * v + -(95 * w) = 19 * E + 4 ∨ u * v + -(95 * w) = 19 * E + 5 ∨ u * v + -(95 * w) = 19 * E + 6 ∨ u * v + -(95 * w) = 19 * E + 7 ∨ u * v + -(95 * w) = 19 * E + 9 ∨ u * v + -(95 * w) = 19 * E + 11 ∨ u * v + -(95 * w) = 19 * E + 16 ∨ u * v + -(95 * w) = 19 * E + 17 := by
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy
  · exact ⟨19 * e * f + e * 1 + 4 * f + -(5 * w) + 0, (Or.inr (Or.inl (by rw [mulgen u v e f w 4 1 hx hy]; generalize 19 * e * f + e * 1 + 4 * f + -(5 * w) = X; lib_int)))⟩
  · exact ⟨19 * e * f + e * 4 + 4 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 4 4 hx hy]; generalize 19 * e * f + e * 4 + 4 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 5 + 4 * f + -(5 * w) + 1, (Or.inl (by rw [mulgen u v e f w 4 5 hx hy]; generalize 19 * e * f + e * 5 + 4 * f + -(5 * w) = X; lib_int))⟩
  · exact ⟨19 * e * f + e * 6 + 4 * f + -(5 * w) + 1, (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 4 6 hx hy]; generalize 19 * e * f + e * 6 + 4 * f + -(5 * w) = X; lib_int))))⟩
  · exact ⟨19 * e * f + e * 7 + 4 * f + -(5 * w) + 1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 4 7 hx hy]; generalize 19 * e * f + e * 7 + 4 * f + -(5 * w) = X; lib_int)))))))⟩
  · exact ⟨19 * e * f + e * 9 + 4 * f + -(5 * w) + 1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [mulgen u v e f w 4 9 hx hy]; generalize 19 * e * f + e * 9 + 4 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 11 + 4 * f + -(5 * w) + 2, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 4 11 hx hy]; generalize 19 * e * f + e * 11 + 4 * f + -(5 * w) = X; lib_int)))))⟩
  · exact ⟨19 * e * f + e * 16 + 4 * f + -(5 * w) + 3, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 4 16 hx hy]; generalize 19 * e * f + e * 16 + 4 * f + -(5 * w) = X; lib_int))))))⟩
  · exact ⟨19 * e * f + e * 17 + 4 * f + -(5 * w) + 3, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 4 17 hx hy]; generalize 19 * e * f + e * 17 + 4 * f + -(5 * w) = X; lib_int))))))))⟩

set_option maxHeartbeats 0 in
theorem mul_2 (u v e f w : Int) (hx : u = 19 * e + 5) (hy : v = 19 * f + 1 ∨ v = 19 * f + 4 ∨ v = 19 * f + 5 ∨ v = 19 * f + 6 ∨ v = 19 * f + 7 ∨ v = 19 * f + 9 ∨ v = 19 * f + 11 ∨ v = 19 * f + 16 ∨ v = 19 * f + 17) :
    ∃ E : Int, u * v + -(95 * w) = 19 * E + 1 ∨ u * v + -(95 * w) = 19 * E + 4 ∨ u * v + -(95 * w) = 19 * E + 5 ∨ u * v + -(95 * w) = 19 * E + 6 ∨ u * v + -(95 * w) = 19 * E + 7 ∨ u * v + -(95 * w) = 19 * E + 9 ∨ u * v + -(95 * w) = 19 * E + 11 ∨ u * v + -(95 * w) = 19 * E + 16 ∨ u * v + -(95 * w) = 19 * E + 17 := by
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy
  · exact ⟨19 * e * f + e * 1 + 5 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 5 1 hx hy]; generalize 19 * e * f + e * 1 + 5 * f + -(5 * w) = X; lib_int))))⟩
  · exact ⟨19 * e * f + e * 4 + 5 * f + -(5 * w) + 1, (Or.inl (by rw [mulgen u v e f w 5 4 hx hy]; generalize 19 * e * f + e * 4 + 5 * f + -(5 * w) = X; lib_int))⟩
  · exact ⟨19 * e * f + e * 5 + 5 * f + -(5 * w) + 1, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 5 5 hx hy]; generalize 19 * e * f + e * 5 + 5 * f + -(5 * w) = X; lib_int)))))⟩
  · exact ⟨19 * e * f + e * 6 + 5 * f + -(5 * w) + 1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 5 6 hx hy]; generalize 19 * e * f + e * 6 + 5 * f + -(5 * w) = X; lib_int))))))))⟩
  · exact ⟨19 * e * f + e * 7 + 5 * f + -(5 * w) + 1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 5 7 hx hy]; generalize 19 * e * f + e * 7 + 5 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 9 + 5 * f + -(5 * w) + 2, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 5 9 hx hy]; generalize 19 * e * f + e * 9 + 5 * f + -(5 * w) = X; lib_int))))))⟩
  · exact ⟨19 * e * f + e * 11 + 5 * f + -(5 * w) + 2, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [mulgen u v e f w 5 11 hx hy]; generalize 19 * e * f + e * 11 + 5 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 16 + 5 * f + -(5 * w) + 4, (Or.inr (Or.inl (by rw [mulgen u v e f w 5 16 hx hy]; generalize 19 * e * f + e * 16 + 5 * f + -(5 * w) = X; lib_int)))⟩
  · exact ⟨19 * e * f + e * 17 + 5 * f + -(5 * w) + 4, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 5 17 hx hy]; generalize 19 * e * f + e * 17 + 5 * f + -(5 * w) = X; lib_int)))))))⟩

set_option maxHeartbeats 0 in
theorem mul_3 (u v e f w : Int) (hx : u = 19 * e + 6) (hy : v = 19 * f + 1 ∨ v = 19 * f + 4 ∨ v = 19 * f + 5 ∨ v = 19 * f + 6 ∨ v = 19 * f + 7 ∨ v = 19 * f + 9 ∨ v = 19 * f + 11 ∨ v = 19 * f + 16 ∨ v = 19 * f + 17) :
    ∃ E : Int, u * v + -(95 * w) = 19 * E + 1 ∨ u * v + -(95 * w) = 19 * E + 4 ∨ u * v + -(95 * w) = 19 * E + 5 ∨ u * v + -(95 * w) = 19 * E + 6 ∨ u * v + -(95 * w) = 19 * E + 7 ∨ u * v + -(95 * w) = 19 * E + 9 ∨ u * v + -(95 * w) = 19 * E + 11 ∨ u * v + -(95 * w) = 19 * E + 16 ∨ u * v + -(95 * w) = 19 * E + 17 := by
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy
  · exact ⟨19 * e * f + e * 1 + 6 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 6 1 hx hy]; generalize 19 * e * f + e * 1 + 6 * f + -(5 * w) = X; lib_int)))))⟩
  · exact ⟨19 * e * f + e * 4 + 6 * f + -(5 * w) + 1, (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 6 4 hx hy]; generalize 19 * e * f + e * 4 + 6 * f + -(5 * w) = X; lib_int))))⟩
  · exact ⟨19 * e * f + e * 5 + 6 * f + -(5 * w) + 1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 6 5 hx hy]; generalize 19 * e * f + e * 5 + 6 * f + -(5 * w) = X; lib_int))))))))⟩
  · exact ⟨19 * e * f + e * 6 + 6 * f + -(5 * w) + 1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [mulgen u v e f w 6 6 hx hy]; generalize 19 * e * f + e * 6 + 6 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 7 + 6 * f + -(5 * w) + 2, (Or.inr (Or.inl (by rw [mulgen u v e f w 6 7 hx hy]; generalize 19 * e * f + e * 7 + 6 * f + -(5 * w) = X; lib_int)))⟩
  · exact ⟨19 * e * f + e * 9 + 6 * f + -(5 * w) + 2, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 6 9 hx hy]; generalize 19 * e * f + e * 9 + 6 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 11 + 6 * f + -(5 * w) + 3, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 6 11 hx hy]; generalize 19 * e * f + e * 11 + 6 * f + -(5 * w) = X; lib_int)))))))⟩
  · exact ⟨19 * e * f + e * 16 + 6 * f + -(5 * w) + 5, (Or.inl (by rw [mulgen u v e f w 6 16 hx hy]; generalize 19 * e * f + e * 16 + 6 * f + -(5 * w) = X; lib_int))⟩
  · exact ⟨19 * e * f + e * 17 + 6 * f + -(5 * w) + 5, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 6 17 hx hy]; generalize 19 * e * f + e * 17 + 6 * f + -(5 * w) = X; lib_int))))))⟩

set_option maxHeartbeats 0 in
theorem mul_4 (u v e f w : Int) (hx : u = 19 * e + 7) (hy : v = 19 * f + 1 ∨ v = 19 * f + 4 ∨ v = 19 * f + 5 ∨ v = 19 * f + 6 ∨ v = 19 * f + 7 ∨ v = 19 * f + 9 ∨ v = 19 * f + 11 ∨ v = 19 * f + 16 ∨ v = 19 * f + 17) :
    ∃ E : Int, u * v + -(95 * w) = 19 * E + 1 ∨ u * v + -(95 * w) = 19 * E + 4 ∨ u * v + -(95 * w) = 19 * E + 5 ∨ u * v + -(95 * w) = 19 * E + 6 ∨ u * v + -(95 * w) = 19 * E + 7 ∨ u * v + -(95 * w) = 19 * E + 9 ∨ u * v + -(95 * w) = 19 * E + 11 ∨ u * v + -(95 * w) = 19 * E + 16 ∨ u * v + -(95 * w) = 19 * E + 17 := by
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy
  · exact ⟨19 * e * f + e * 1 + 7 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 7 1 hx hy]; generalize 19 * e * f + e * 1 + 7 * f + -(5 * w) = X; lib_int))))))⟩
  · exact ⟨19 * e * f + e * 4 + 7 * f + -(5 * w) + 1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 7 4 hx hy]; generalize 19 * e * f + e * 4 + 7 * f + -(5 * w) = X; lib_int)))))))⟩
  · exact ⟨19 * e * f + e * 5 + 7 * f + -(5 * w) + 1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 7 5 hx hy]; generalize 19 * e * f + e * 5 + 7 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 6 + 7 * f + -(5 * w) + 2, (Or.inr (Or.inl (by rw [mulgen u v e f w 7 6 hx hy]; generalize 19 * e * f + e * 6 + 7 * f + -(5 * w) = X; lib_int)))⟩
  · exact ⟨19 * e * f + e * 7 + 7 * f + -(5 * w) + 2, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 7 7 hx hy]; generalize 19 * e * f + e * 7 + 7 * f + -(5 * w) = X; lib_int))))))))⟩
  · exact ⟨19 * e * f + e * 9 + 7 * f + -(5 * w) + 3, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 7 9 hx hy]; generalize 19 * e * f + e * 9 + 7 * f + -(5 * w) = X; lib_int)))))⟩
  · exact ⟨19 * e * f + e * 11 + 7 * f + -(5 * w) + 4, (Or.inl (by rw [mulgen u v e f w 7 11 hx hy]; generalize 19 * e * f + e * 11 + 7 * f + -(5 * w) = X; lib_int))⟩
  · exact ⟨19 * e * f + e * 16 + 7 * f + -(5 * w) + 5, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [mulgen u v e f w 7 16 hx hy]; generalize 19 * e * f + e * 16 + 7 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 17 + 7 * f + -(5 * w) + 6, (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 7 17 hx hy]; generalize 19 * e * f + e * 17 + 7 * f + -(5 * w) = X; lib_int))))⟩

set_option maxHeartbeats 0 in
theorem mul_5 (u v e f w : Int) (hx : u = 19 * e + 9) (hy : v = 19 * f + 1 ∨ v = 19 * f + 4 ∨ v = 19 * f + 5 ∨ v = 19 * f + 6 ∨ v = 19 * f + 7 ∨ v = 19 * f + 9 ∨ v = 19 * f + 11 ∨ v = 19 * f + 16 ∨ v = 19 * f + 17) :
    ∃ E : Int, u * v + -(95 * w) = 19 * E + 1 ∨ u * v + -(95 * w) = 19 * E + 4 ∨ u * v + -(95 * w) = 19 * E + 5 ∨ u * v + -(95 * w) = 19 * E + 6 ∨ u * v + -(95 * w) = 19 * E + 7 ∨ u * v + -(95 * w) = 19 * E + 9 ∨ u * v + -(95 * w) = 19 * E + 11 ∨ u * v + -(95 * w) = 19 * E + 16 ∨ u * v + -(95 * w) = 19 * E + 17 := by
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy
  · exact ⟨19 * e * f + e * 1 + 9 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 9 1 hx hy]; generalize 19 * e * f + e * 1 + 9 * f + -(5 * w) = X; lib_int)))))))⟩
  · exact ⟨19 * e * f + e * 4 + 9 * f + -(5 * w) + 1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [mulgen u v e f w 9 4 hx hy]; generalize 19 * e * f + e * 4 + 9 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 5 + 9 * f + -(5 * w) + 2, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 9 5 hx hy]; generalize 19 * e * f + e * 5 + 9 * f + -(5 * w) = X; lib_int))))))⟩
  · exact ⟨19 * e * f + e * 6 + 9 * f + -(5 * w) + 2, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 9 6 hx hy]; generalize 19 * e * f + e * 6 + 9 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 7 + 9 * f + -(5 * w) + 3, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 9 7 hx hy]; generalize 19 * e * f + e * 7 + 9 * f + -(5 * w) = X; lib_int)))))⟩
  · exact ⟨19 * e * f + e * 9 + 9 * f + -(5 * w) + 4, (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 9 9 hx hy]; generalize 19 * e * f + e * 9 + 9 * f + -(5 * w) = X; lib_int))))⟩
  · exact ⟨19 * e * f + e * 11 + 9 * f + -(5 * w) + 5, (Or.inr (Or.inl (by rw [mulgen u v e f w 9 11 hx hy]; generalize 19 * e * f + e * 11 + 9 * f + -(5 * w) = X; lib_int)))⟩
  · exact ⟨19 * e * f + e * 16 + 9 * f + -(5 * w) + 7, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 9 16 hx hy]; generalize 19 * e * f + e * 16 + 9 * f + -(5 * w) = X; lib_int))))))))⟩
  · exact ⟨19 * e * f + e * 17 + 9 * f + -(5 * w) + 8, (Or.inl (by rw [mulgen u v e f w 9 17 hx hy]; generalize 19 * e * f + e * 17 + 9 * f + -(5 * w) = X; lib_int))⟩

set_option maxHeartbeats 0 in
theorem mul_6 (u v e f w : Int) (hx : u = 19 * e + 11) (hy : v = 19 * f + 1 ∨ v = 19 * f + 4 ∨ v = 19 * f + 5 ∨ v = 19 * f + 6 ∨ v = 19 * f + 7 ∨ v = 19 * f + 9 ∨ v = 19 * f + 11 ∨ v = 19 * f + 16 ∨ v = 19 * f + 17) :
    ∃ E : Int, u * v + -(95 * w) = 19 * E + 1 ∨ u * v + -(95 * w) = 19 * E + 4 ∨ u * v + -(95 * w) = 19 * E + 5 ∨ u * v + -(95 * w) = 19 * E + 6 ∨ u * v + -(95 * w) = 19 * E + 7 ∨ u * v + -(95 * w) = 19 * E + 9 ∨ u * v + -(95 * w) = 19 * E + 11 ∨ u * v + -(95 * w) = 19 * E + 16 ∨ u * v + -(95 * w) = 19 * E + 17 := by
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy
  · exact ⟨19 * e * f + e * 1 + 11 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 11 1 hx hy]; generalize 19 * e * f + e * 1 + 11 * f + -(5 * w) = X; lib_int))))))))⟩
  · exact ⟨19 * e * f + e * 4 + 11 * f + -(5 * w) + 2, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 11 4 hx hy]; generalize 19 * e * f + e * 4 + 11 * f + -(5 * w) = X; lib_int)))))⟩
  · exact ⟨19 * e * f + e * 5 + 11 * f + -(5 * w) + 2, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [mulgen u v e f w 11 5 hx hy]; generalize 19 * e * f + e * 5 + 11 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 6 + 11 * f + -(5 * w) + 3, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 11 6 hx hy]; generalize 19 * e * f + e * 6 + 11 * f + -(5 * w) = X; lib_int)))))))⟩
  · exact ⟨19 * e * f + e * 7 + 11 * f + -(5 * w) + 4, (Or.inl (by rw [mulgen u v e f w 11 7 hx hy]; generalize 19 * e * f + e * 7 + 11 * f + -(5 * w) = X; lib_int))⟩
  · exact ⟨19 * e * f + e * 9 + 11 * f + -(5 * w) + 5, (Or.inr (Or.inl (by rw [mulgen u v e f w 11 9 hx hy]; generalize 19 * e * f + e * 9 + 11 * f + -(5 * w) = X; lib_int)))⟩
  · exact ⟨19 * e * f + e * 11 + 11 * f + -(5 * w) + 6, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 11 11 hx hy]; generalize 19 * e * f + e * 11 + 11 * f + -(5 * w) = X; lib_int))))))⟩
  · exact ⟨19 * e * f + e * 16 + 11 * f + -(5 * w) + 9, (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 11 16 hx hy]; generalize 19 * e * f + e * 16 + 11 * f + -(5 * w) = X; lib_int))))⟩
  · exact ⟨19 * e * f + e * 17 + 11 * f + -(5 * w) + 9, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 11 17 hx hy]; generalize 19 * e * f + e * 17 + 11 * f + -(5 * w) = X; lib_int)))))))))⟩

set_option maxHeartbeats 0 in
theorem mul_7 (u v e f w : Int) (hx : u = 19 * e + 16) (hy : v = 19 * f + 1 ∨ v = 19 * f + 4 ∨ v = 19 * f + 5 ∨ v = 19 * f + 6 ∨ v = 19 * f + 7 ∨ v = 19 * f + 9 ∨ v = 19 * f + 11 ∨ v = 19 * f + 16 ∨ v = 19 * f + 17) :
    ∃ E : Int, u * v + -(95 * w) = 19 * E + 1 ∨ u * v + -(95 * w) = 19 * E + 4 ∨ u * v + -(95 * w) = 19 * E + 5 ∨ u * v + -(95 * w) = 19 * E + 6 ∨ u * v + -(95 * w) = 19 * E + 7 ∨ u * v + -(95 * w) = 19 * E + 9 ∨ u * v + -(95 * w) = 19 * E + 11 ∨ u * v + -(95 * w) = 19 * E + 16 ∨ u * v + -(95 * w) = 19 * E + 17 := by
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy
  · exact ⟨19 * e * f + e * 1 + 16 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 16 1 hx hy]; generalize 19 * e * f + e * 1 + 16 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 4 + 16 * f + -(5 * w) + 3, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 16 4 hx hy]; generalize 19 * e * f + e * 4 + 16 * f + -(5 * w) = X; lib_int))))))⟩
  · exact ⟨19 * e * f + e * 5 + 16 * f + -(5 * w) + 4, (Or.inr (Or.inl (by rw [mulgen u v e f w 16 5 hx hy]; generalize 19 * e * f + e * 5 + 16 * f + -(5 * w) = X; lib_int)))⟩
  · exact ⟨19 * e * f + e * 6 + 16 * f + -(5 * w) + 5, (Or.inl (by rw [mulgen u v e f w 16 6 hx hy]; generalize 19 * e * f + e * 6 + 16 * f + -(5 * w) = X; lib_int))⟩
  · exact ⟨19 * e * f + e * 7 + 16 * f + -(5 * w) + 5, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [mulgen u v e f w 16 7 hx hy]; generalize 19 * e * f + e * 7 + 16 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 9 + 16 * f + -(5 * w) + 7, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 16 9 hx hy]; generalize 19 * e * f + e * 9 + 16 * f + -(5 * w) = X; lib_int))))))))⟩
  · exact ⟨19 * e * f + e * 11 + 16 * f + -(5 * w) + 9, (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 16 11 hx hy]; generalize 19 * e * f + e * 11 + 16 * f + -(5 * w) = X; lib_int))))⟩
  · exact ⟨19 * e * f + e * 16 + 16 * f + -(5 * w) + 13, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 16 16 hx hy]; generalize 19 * e * f + e * 16 + 16 * f + -(5 * w) = X; lib_int)))))))⟩
  · exact ⟨19 * e * f + e * 17 + 16 * f + -(5 * w) + 14, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 16 17 hx hy]; generalize 19 * e * f + e * 17 + 16 * f + -(5 * w) = X; lib_int)))))⟩

set_option maxHeartbeats 0 in
theorem mul_8 (u v e f w : Int) (hx : u = 19 * e + 17) (hy : v = 19 * f + 1 ∨ v = 19 * f + 4 ∨ v = 19 * f + 5 ∨ v = 19 * f + 6 ∨ v = 19 * f + 7 ∨ v = 19 * f + 9 ∨ v = 19 * f + 11 ∨ v = 19 * f + 16 ∨ v = 19 * f + 17) :
    ∃ E : Int, u * v + -(95 * w) = 19 * E + 1 ∨ u * v + -(95 * w) = 19 * E + 4 ∨ u * v + -(95 * w) = 19 * E + 5 ∨ u * v + -(95 * w) = 19 * E + 6 ∨ u * v + -(95 * w) = 19 * E + 7 ∨ u * v + -(95 * w) = 19 * E + 9 ∨ u * v + -(95 * w) = 19 * E + 11 ∨ u * v + -(95 * w) = 19 * E + 16 ∨ u * v + -(95 * w) = 19 * E + 17 := by
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy
  · exact ⟨19 * e * f + e * 1 + 17 * f + -(5 * w) + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [mulgen u v e f w 17 1 hx hy]; generalize 19 * e * f + e * 1 + 17 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 4 + 17 * f + -(5 * w) + 3, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 17 4 hx hy]; generalize 19 * e * f + e * 4 + 17 * f + -(5 * w) = X; lib_int))))))))⟩
  · exact ⟨19 * e * f + e * 5 + 17 * f + -(5 * w) + 4, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 17 5 hx hy]; generalize 19 * e * f + e * 5 + 17 * f + -(5 * w) = X; lib_int)))))))⟩
  · exact ⟨19 * e * f + e * 6 + 17 * f + -(5 * w) + 5, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 17 6 hx hy]; generalize 19 * e * f + e * 6 + 17 * f + -(5 * w) = X; lib_int))))))⟩
  · exact ⟨19 * e * f + e * 7 + 17 * f + -(5 * w) + 6, (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 17 7 hx hy]; generalize 19 * e * f + e * 7 + 17 * f + -(5 * w) = X; lib_int))))⟩
  · exact ⟨19 * e * f + e * 9 + 17 * f + -(5 * w) + 8, (Or.inl (by rw [mulgen u v e f w 17 9 hx hy]; generalize 19 * e * f + e * 9 + 17 * f + -(5 * w) = X; lib_int))⟩
  · exact ⟨19 * e * f + e * 11 + 17 * f + -(5 * w) + 9, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 17 11 hx hy]; generalize 19 * e * f + e * 11 + 17 * f + -(5 * w) = X; lib_int)))))))))⟩
  · exact ⟨19 * e * f + e * 16 + 17 * f + -(5 * w) + 14, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [mulgen u v e f w 17 16 hx hy]; generalize 19 * e * f + e * 16 + 17 * f + -(5 * w) = X; lib_int)))))⟩
  · exact ⟨19 * e * f + e * 17 + 17 * f + -(5 * w) + 15, (Or.inr (Or.inl (by rw [mulgen u v e f w 17 17 hx hy]; generalize 19 * e * f + e * 17 + 17 * f + -(5 * w) = X; lib_int)))⟩

theorem prim_mul (x y : Int × Int) (hx : Prim19 x) (hy : Prim19 y) : Prim19 ((Ring19.ring19 LibInt.intR).mul x y) := by
  obtain ⟨e, hx⟩ := hx
  obtain ⟨f, hy⟩ := hy
  rw [Prim19, rho_mul]
  generalize x.2 * y.2 = w
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx
  · exact mul_0 _ _ e f w hx hy
  · exact mul_1 _ _ e f w hx hy
  · exact mul_2 _ _ e f w hx hy
  · exact mul_3 _ _ e f w hx hy
  · exact mul_4 _ _ e f w hx hy
  · exact mul_5 _ _ e f w hx hy
  · exact mul_6 _ _ e f w hx hy
  · exact mul_7 _ _ e f w hx hy
  · exact mul_8 _ _ e f w hx hy

theorem prim_cj (z : Int × Int) (hz : Prim19 z) : Prim19 (cj z) := by
  obtain ⟨e, h⟩ := hz
  have hr : rho (cj z) = rho z + -(19 * z.2) := by show z.1 + z.2 + 10 * -z.2 = z.1 + 10 * z.2 + -(19 * z.2); lib_int
  refine ⟨e + -z.2, ?_⟩
  rw [hr]
  rcases h with h | h | h | h | h | h | h | h | h
  · exact (Or.inl (by rw [h]; lib_int))
  · exact (Or.inr (Or.inl (by rw [h]; lib_int)))
  · exact (Or.inr (Or.inr (Or.inl (by rw [h]; lib_int))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; lib_int)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; lib_int))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; lib_int)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; lib_int))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; lib_int)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; lib_int)))))))))

theorem unit_pm (u : Int × Int) (h : en u = 1) : u = (Ring19.ring19 LibInt.intR).one ∨ u = (-1, 0) := by
  have h4 := four_nrm u
  have hn : nrm u = 1 := Int.ofNat.inj (by rw [nrm_cast, h]; rfl)
  rw [hn] at h4
  have hB : Int.natAbs u.2 * Int.natAbs u.2 = 0 := by
    cases hb : Int.natAbs u.2 * Int.natAbs u.2 with
    | zero => rfl
    | succ t => rw [hb, show Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) + 19 * (t + 1) = (Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) + 19 * t + 15) + 4 by lib_nat] at h4
                exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h4))))
  have b0 : u.2 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ hB with | inl e => exact e | inr e => exact e)
  rw [hB] at h4
  have hT : Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) = 2 * 2 := h4.symm
  have hT2 : Int.natAbs (2 * u.1 + u.2) = 2 := by
    match hx : Int.natAbs (2 * u.1 + u.2) with
    | 0 => rw [hx] at hT; exact Nat.noConfusion hT
    | 1 => rw [hx] at hT; exact Nat.noConfusion (Nat.succ.inj hT)
    | 2 => rfl
    | t + 3 => rw [hx, show (t + 3) * (t + 3) = (t * t + 6 * t + 5) + 4 by lib_nat] at hT; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hT))))
  rw [b0] at hT2
  obtain ⟨a, b⟩ := u
  show (a, b) = (1, 0) ∨ (a, b) = (-1, 0)
  have b0' : b = 0 := b0
  rcases EisEuclid.sgn (2 * a + 0) with s | s <;> rw [hT2] at s
  · exact Or.inl (Prod.ext (W36Mul.two_cancel_int a 1 (by rw [show 2 * a = 2 * a + 0 by lib_int, s]; rfl)) b0')
  · exact Or.inr (Prod.ext (W36Mul.two_cancel_int a (-1) (by rw [show 2 * a = 2 * a + 0 by lib_int, s]; rfl)) b0')

theorem neg_mul' (z : Int × Int) : (Ring19.ring19 LibInt.intR).mul (-1, 0) z = (-z.1, -z.2) :=
  Prod.ext (by show -1 * z.1 + -(0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2 + 0 * z.2) = -z.1; lib_int) (by show -1 * z.2 + 0 * z.1 + 0 * z.2 = -z.2; lib_int)

set_option maxHeartbeats 0 in
theorem normalize (α : Int × Int) (hd : ∀ k, en α ≠ 19 * k) : ∃ u, en u = 1 ∧ Prim19 ((Ring19.ring19 LibInt.intR).mul u α) := by
  obtain ⟨q, r, hq, hr⟩ := GaussEuclid.rnd (rho α) 18
  have hq' : rho α = 19 * q + r := by rw [hq]; show q * 19 + r = 19 * q + r; lib_int
  have plus : ∀ e, (rho α = 19 * e + 1 ∨ rho α = 19 * e + 4 ∨ rho α = 19 * e + 5 ∨ rho α = 19 * e + 6 ∨ rho α = 19 * e + 7 ∨ rho α = 19 * e + 9 ∨ rho α = 19 * e + 11 ∨ rho α = 19 * e + 16 ∨ rho α = 19 * e + 17) → ∃ u, en u = 1 ∧ Prim19 ((Ring19.ring19 LibInt.intR).mul u α) :=
    fun e he => ⟨(Ring19.ring19 LibInt.intR).one, rfl, by rw [(Ring19.ring19 LibInt.intR).one_mul]; exact ⟨e, he⟩⟩
  have minus : ∀ e, (-rho α = 19 * e + 1 ∨ -rho α = 19 * e + 4 ∨ -rho α = 19 * e + 5 ∨ -rho α = 19 * e + 6 ∨ -rho α = 19 * e + 7 ∨ -rho α = 19 * e + 9 ∨ -rho α = 19 * e + 11 ∨ -rho α = 19 * e + 16 ∨ -rho α = 19 * e + 17) → ∃ u, en u = 1 ∧ Prim19 ((Ring19.ring19 LibInt.intR).mul u α) :=
    fun e he => ⟨(-1, 0), rfl, by rw [neg_mul']; exact ⟨e, by rw [rho_neg]; exact he⟩⟩
  cases r with
  | ofNat t =>
    match t, hr with
    | 0, _ =>
      exfalso
      obtain ⟨a, b⟩ := α
      have ha : a = 19 * q + -(10 * b) := by
        have : a + 10 * b = 19 * q + Int.ofNat 0 := hq'
        calc a = (a + 10 * b) + -(10 * b) := by lib_int
          _ = _ := by rw [this]; show 19 * q + 0 + -(10 * b) = _; lib_int
      exact hd (19 * q * q + -(19 * q * b) + 5 * b * b) (by show a * a + a * b + 5 * (b * b) = _; rw [ha]; lib_int)
    | 1, _ => exact plus q (Or.inl (hq'))
    | 2, _ => exact minus (-q + -1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hq']; show -(19 * q + 2) = _; lib_int)))))))))
    | 3, _ => exact minus (-q + -1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hq']; show -(19 * q + 3) = _; lib_int)))))))))
    | 4, _ => exact plus q (Or.inr (Or.inl (hq')))
    | 5, _ => exact plus q (Or.inr (Or.inr (Or.inl (hq'))))
    | 6, _ => exact plus q (Or.inr (Or.inr (Or.inr (Or.inl (hq')))))
    | 7, _ => exact plus q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hq'))))))
    | 8, _ => exact minus (-q + -1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hq']; show -(19 * q + 8) = _; lib_int))))))))
    | 9, _ => exact plus q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hq')))))))
    | t + 10, hr' =>
      exfalso
      have : 2 * (t + 10) ≤ 19 := hr'
      rw [show 2 * (t + 10) = 2 * t + 1 + 19 by lib_nat] at this
      exact Nat.not_succ_le_self 19 (Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (2 * t)) 20) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) this))
  | negSucc t =>
    match t, hr with
    | 0, _ => exact minus (-q) (Or.inl (by rw [hq']; show -(19 * q + -1) = _; lib_int))
    | 1, _ => exact plus (q + -1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hq']; show 19 * q + -2 = _; lib_int)))))))))
    | 2, _ => exact plus (q + -1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hq']; show 19 * q + -3 = _; lib_int)))))))))
    | 3, _ => exact minus (-q) (Or.inr (Or.inl (by rw [hq']; show -(19 * q + -4) = _; lib_int)))
    | 4, _ => exact minus (-q) (Or.inr (Or.inr (Or.inl (by rw [hq']; show -(19 * q + -5) = _; lib_int))))
    | 5, _ => exact minus (-q) (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hq']; show -(19 * q + -6) = _; lib_int)))))
    | 6, _ => exact minus (-q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hq']; show -(19 * q + -7) = _; lib_int))))))
    | 7, _ => exact plus (q + -1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hq']; show 19 * q + -8 = _; lib_int))))))))
    | 8, _ => exact minus (-q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hq']; show -(19 * q + -9) = _; lib_int)))))))
    | t + 9, hr' =>
      exfalso
      have : 2 * (t + 10) ≤ 19 := hr'
      rw [show 2 * (t + 10) = 2 * t + 1 + 19 by lib_nat] at this
      exact Nat.not_succ_le_self 19 (Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (2 * t)) 20) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) this))

set_option maxHeartbeats 0 in
theorem one_0 (x e f : Int) (h1 : x = 19 * e + 1) (h2 : -x = 19 * f + 1 ∨ -x = 19 * f + 4 ∨ -x = 19 * f + 5 ∨ -x = 19 * f + 6 ∨ -x = 19 * f + 7 ∨ -x = 19 * f + 9 ∨ -x = 19 * f + 11 ∨ -x = 19 * f + 16 ∨ -x = 19 * f + 17) : False := by
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 16 1 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 1) + (19 * f + 1) + 17 := by lib_int
        _ = x + -x + 17 := by rw [← h1, ← h2]
        _ = 17 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 13 4 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 1) + (19 * f + 4) + 14 := by lib_int
        _ = x + -x + 14 := by rw [← h1, ← h2]
        _ = 14 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 12 5 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 1) + (19 * f + 5) + 13 := by lib_int
        _ = x + -x + 13 := by rw [← h1, ← h2]
        _ = 13 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 11 6 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 1) + (19 * f + 6) + 12 := by lib_int
        _ = x + -x + 12 := by rw [← h1, ← h2]
        _ = 12 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 10 7 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 1) + (19 * f + 7) + 11 := by lib_int
        _ = x + -x + 11 := by rw [← h1, ← h2]
        _ = 11 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 8 9 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 1) + (19 * f + 9) + 9 := by lib_int
        _ = x + -x + 9 := by rw [← h1, ← h2]
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 6 11 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 1) + (19 * f + 11) + 7 := by lib_int
        _ = x + -x + 7 := by rw [← h1, ← h2]
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 1 16 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 1) + (19 * f + 16) + 2 := by lib_int
        _ = x + -x + 2 := by rw [← h1, ← h2]
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 0 17 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 1) + (19 * f + 17) + 1 := by lib_int
        _ = x + -x + 1 := by rw [← h1, ← h2]
        _ = 1 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem one_1 (x e f : Int) (h1 : x = 19 * e + 4) (h2 : -x = 19 * f + 1 ∨ -x = 19 * f + 4 ∨ -x = 19 * f + 5 ∨ -x = 19 * f + 6 ∨ -x = 19 * f + 7 ∨ -x = 19 * f + 9 ∨ -x = 19 * f + 11 ∨ -x = 19 * f + 16 ∨ -x = 19 * f + 17) : False := by
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 13 4 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 4) + (19 * f + 1) + 14 := by lib_int
        _ = x + -x + 14 := by rw [← h1, ← h2]
        _ = 14 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 10 7 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 4) + (19 * f + 4) + 11 := by lib_int
        _ = x + -x + 11 := by rw [← h1, ← h2]
        _ = 11 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 9 8 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 4) + (19 * f + 5) + 10 := by lib_int
        _ = x + -x + 10 := by rw [← h1, ← h2]
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 8 9 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 4) + (19 * f + 6) + 9 := by lib_int
        _ = x + -x + 9 := by rw [← h1, ← h2]
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 7 10 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 4) + (19 * f + 7) + 8 := by lib_int
        _ = x + -x + 8 := by rw [← h1, ← h2]
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 5 12 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 4) + (19 * f + 9) + 6 := by lib_int
        _ = x + -x + 6 := by rw [← h1, ← h2]
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 3 14 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 4) + (19 * f + 11) + 4 := by lib_int
        _ = x + -x + 4 := by rw [← h1, ← h2]
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 17 0 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 4) + (19 * f + 16) + 18 := by lib_int
        _ = x + -x + 18 := by rw [← h1, ← h2]
        _ = 18 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 16 1 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 4) + (19 * f + 17) + 17 := by lib_int
        _ = x + -x + 17 := by rw [← h1, ← h2]
        _ = 17 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem one_2 (x e f : Int) (h1 : x = 19 * e + 5) (h2 : -x = 19 * f + 1 ∨ -x = 19 * f + 4 ∨ -x = 19 * f + 5 ∨ -x = 19 * f + 6 ∨ -x = 19 * f + 7 ∨ -x = 19 * f + 9 ∨ -x = 19 * f + 11 ∨ -x = 19 * f + 16 ∨ -x = 19 * f + 17) : False := by
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 12 5 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 5) + (19 * f + 1) + 13 := by lib_int
        _ = x + -x + 13 := by rw [← h1, ← h2]
        _ = 13 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 9 8 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 5) + (19 * f + 4) + 10 := by lib_int
        _ = x + -x + 10 := by rw [← h1, ← h2]
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 8 9 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 5) + (19 * f + 5) + 9 := by lib_int
        _ = x + -x + 9 := by rw [← h1, ← h2]
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 7 10 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 5) + (19 * f + 6) + 8 := by lib_int
        _ = x + -x + 8 := by rw [← h1, ← h2]
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 6 11 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 5) + (19 * f + 7) + 7 := by lib_int
        _ = x + -x + 7 := by rw [← h1, ← h2]
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 4 13 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 5) + (19 * f + 9) + 5 := by lib_int
        _ = x + -x + 5 := by rw [← h1, ← h2]
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 2 15 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 5) + (19 * f + 11) + 3 := by lib_int
        _ = x + -x + 3 := by rw [← h1, ← h2]
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 16 1 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 5) + (19 * f + 16) + 17 := by lib_int
        _ = x + -x + 17 := by rw [← h1, ← h2]
        _ = 17 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 15 2 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 5) + (19 * f + 17) + 16 := by lib_int
        _ = x + -x + 16 := by rw [← h1, ← h2]
        _ = 16 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem one_3 (x e f : Int) (h1 : x = 19 * e + 6) (h2 : -x = 19 * f + 1 ∨ -x = 19 * f + 4 ∨ -x = 19 * f + 5 ∨ -x = 19 * f + 6 ∨ -x = 19 * f + 7 ∨ -x = 19 * f + 9 ∨ -x = 19 * f + 11 ∨ -x = 19 * f + 16 ∨ -x = 19 * f + 17) : False := by
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 11 6 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 6) + (19 * f + 1) + 12 := by lib_int
        _ = x + -x + 12 := by rw [← h1, ← h2]
        _ = 12 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 8 9 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 6) + (19 * f + 4) + 9 := by lib_int
        _ = x + -x + 9 := by rw [← h1, ← h2]
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 7 10 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 6) + (19 * f + 5) + 8 := by lib_int
        _ = x + -x + 8 := by rw [← h1, ← h2]
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 6 11 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 6) + (19 * f + 6) + 7 := by lib_int
        _ = x + -x + 7 := by rw [← h1, ← h2]
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 5 12 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 6) + (19 * f + 7) + 6 := by lib_int
        _ = x + -x + 6 := by rw [← h1, ← h2]
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 3 14 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 6) + (19 * f + 9) + 4 := by lib_int
        _ = x + -x + 4 := by rw [← h1, ← h2]
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 1 16 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 6) + (19 * f + 11) + 2 := by lib_int
        _ = x + -x + 2 := by rw [← h1, ← h2]
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 15 2 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 6) + (19 * f + 16) + 16 := by lib_int
        _ = x + -x + 16 := by rw [← h1, ← h2]
        _ = 16 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 14 3 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 6) + (19 * f + 17) + 15 := by lib_int
        _ = x + -x + 15 := by rw [← h1, ← h2]
        _ = 15 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem one_4 (x e f : Int) (h1 : x = 19 * e + 7) (h2 : -x = 19 * f + 1 ∨ -x = 19 * f + 4 ∨ -x = 19 * f + 5 ∨ -x = 19 * f + 6 ∨ -x = 19 * f + 7 ∨ -x = 19 * f + 9 ∨ -x = 19 * f + 11 ∨ -x = 19 * f + 16 ∨ -x = 19 * f + 17) : False := by
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 10 7 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 7) + (19 * f + 1) + 11 := by lib_int
        _ = x + -x + 11 := by rw [← h1, ← h2]
        _ = 11 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 7 10 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 7) + (19 * f + 4) + 8 := by lib_int
        _ = x + -x + 8 := by rw [← h1, ← h2]
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 6 11 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 7) + (19 * f + 5) + 7 := by lib_int
        _ = x + -x + 7 := by rw [← h1, ← h2]
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 5 12 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 7) + (19 * f + 6) + 6 := by lib_int
        _ = x + -x + 6 := by rw [← h1, ← h2]
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 4 13 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 7) + (19 * f + 7) + 5 := by lib_int
        _ = x + -x + 5 := by rw [← h1, ← h2]
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 2 15 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 7) + (19 * f + 9) + 3 := by lib_int
        _ = x + -x + 3 := by rw [← h1, ← h2]
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 0 17 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 7) + (19 * f + 11) + 1 := by lib_int
        _ = x + -x + 1 := by rw [← h1, ← h2]
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 14 3 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 7) + (19 * f + 16) + 15 := by lib_int
        _ = x + -x + 15 := by rw [← h1, ← h2]
        _ = 15 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 13 4 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 7) + (19 * f + 17) + 14 := by lib_int
        _ = x + -x + 14 := by rw [← h1, ← h2]
        _ = 14 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem one_5 (x e f : Int) (h1 : x = 19 * e + 9) (h2 : -x = 19 * f + 1 ∨ -x = 19 * f + 4 ∨ -x = 19 * f + 5 ∨ -x = 19 * f + 6 ∨ -x = 19 * f + 7 ∨ -x = 19 * f + 9 ∨ -x = 19 * f + 11 ∨ -x = 19 * f + 16 ∨ -x = 19 * f + 17) : False := by
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 8 9 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 9) + (19 * f + 1) + 9 := by lib_int
        _ = x + -x + 9 := by rw [← h1, ← h2]
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 5 12 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 9) + (19 * f + 4) + 6 := by lib_int
        _ = x + -x + 6 := by rw [← h1, ← h2]
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 4 13 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 9) + (19 * f + 5) + 5 := by lib_int
        _ = x + -x + 5 := by rw [← h1, ← h2]
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 3 14 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 9) + (19 * f + 6) + 4 := by lib_int
        _ = x + -x + 4 := by rw [← h1, ← h2]
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 2 15 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 9) + (19 * f + 7) + 3 := by lib_int
        _ = x + -x + 3 := by rw [← h1, ← h2]
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 0 17 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 9) + (19 * f + 9) + 1 := by lib_int
        _ = x + -x + 1 := by rw [← h1, ← h2]
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 17 0 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 9) + (19 * f + 11) + 18 := by lib_int
        _ = x + -x + 18 := by rw [← h1, ← h2]
        _ = 18 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 12 5 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 9) + (19 * f + 16) + 13 := by lib_int
        _ = x + -x + 13 := by rw [← h1, ← h2]
        _ = 13 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 11 6 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 9) + (19 * f + 17) + 12 := by lib_int
        _ = x + -x + 12 := by rw [← h1, ← h2]
        _ = 12 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem one_6 (x e f : Int) (h1 : x = 19 * e + 11) (h2 : -x = 19 * f + 1 ∨ -x = 19 * f + 4 ∨ -x = 19 * f + 5 ∨ -x = 19 * f + 6 ∨ -x = 19 * f + 7 ∨ -x = 19 * f + 9 ∨ -x = 19 * f + 11 ∨ -x = 19 * f + 16 ∨ -x = 19 * f + 17) : False := by
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 6 11 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 11) + (19 * f + 1) + 7 := by lib_int
        _ = x + -x + 7 := by rw [← h1, ← h2]
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 3 14 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 11) + (19 * f + 4) + 4 := by lib_int
        _ = x + -x + 4 := by rw [← h1, ← h2]
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 2 15 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 11) + (19 * f + 5) + 3 := by lib_int
        _ = x + -x + 3 := by rw [← h1, ← h2]
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 1 16 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 11) + (19 * f + 6) + 2 := by lib_int
        _ = x + -x + 2 := by rw [← h1, ← h2]
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 0 17 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 11) + (19 * f + 7) + 1 := by lib_int
        _ = x + -x + 1 := by rw [← h1, ← h2]
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 17 0 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 11) + (19 * f + 9) + 18 := by lib_int
        _ = x + -x + 18 := by rw [← h1, ← h2]
        _ = 18 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 15 2 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 11) + (19 * f + 11) + 16 := by lib_int
        _ = x + -x + 16 := by rw [← h1, ← h2]
        _ = 16 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 10 7 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 11) + (19 * f + 16) + 11 := by lib_int
        _ = x + -x + 11 := by rw [← h1, ← h2]
        _ = 11 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 9 8 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 11) + (19 * f + 17) + 10 := by lib_int
        _ = x + -x + 10 := by rw [← h1, ← h2]
        _ = 10 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem one_7 (x e f : Int) (h1 : x = 19 * e + 16) (h2 : -x = 19 * f + 1 ∨ -x = 19 * f + 4 ∨ -x = 19 * f + 5 ∨ -x = 19 * f + 6 ∨ -x = 19 * f + 7 ∨ -x = 19 * f + 9 ∨ -x = 19 * f + 11 ∨ -x = 19 * f + 16 ∨ -x = 19 * f + 17) : False := by
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 1 16 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 16) + (19 * f + 1) + 2 := by lib_int
        _ = x + -x + 2 := by rw [← h1, ← h2]
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 17 0 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 16) + (19 * f + 4) + 18 := by lib_int
        _ = x + -x + 18 := by rw [← h1, ← h2]
        _ = 18 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 16 1 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 16) + (19 * f + 5) + 17 := by lib_int
        _ = x + -x + 17 := by rw [← h1, ← h2]
        _ = 17 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 15 2 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 16) + (19 * f + 6) + 16 := by lib_int
        _ = x + -x + 16 := by rw [← h1, ← h2]
        _ = 16 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 14 3 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 16) + (19 * f + 7) + 15 := by lib_int
        _ = x + -x + 15 := by rw [← h1, ← h2]
        _ = 15 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 12 5 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 16) + (19 * f + 9) + 13 := by lib_int
        _ = x + -x + 13 := by rw [← h1, ← h2]
        _ = 13 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 10 7 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 16) + (19 * f + 11) + 11 := by lib_int
        _ = x + -x + 11 := by rw [← h1, ← h2]
        _ = 11 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 5 12 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 16) + (19 * f + 16) + 6 := by lib_int
        _ = x + -x + 6 := by rw [← h1, ← h2]
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 4 13 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 16) + (19 * f + 17) + 5 := by lib_int
        _ = x + -x + 5 := by rw [← h1, ← h2]
        _ = 5 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem one_8 (x e f : Int) (h1 : x = 19 * e + 17) (h2 : -x = 19 * f + 1 ∨ -x = 19 * f + 4 ∨ -x = 19 * f + 5 ∨ -x = 19 * f + 6 ∨ -x = 19 * f + 7 ∨ -x = 19 * f + 9 ∨ -x = 19 * f + 11 ∨ -x = 19 * f + 16 ∨ -x = 19 * f + 17) : False := by
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · exact Sq2Prim8.noM 18 (e + f + -(-1)) 0 17 (by calc (19 : Int) * (e + f + -(-1)) = (19 * e + 17) + (19 * f + 1) + 1 := by lib_int
        _ = x + -x + 1 := by rw [← h1, ← h2]
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 16 1 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 17) + (19 * f + 4) + 17 := by lib_int
        _ = x + -x + 17 := by rw [← h1, ← h2]
        _ = 17 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 15 2 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 17) + (19 * f + 5) + 16 := by lib_int
        _ = x + -x + 16 := by rw [← h1, ← h2]
        _ = 16 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 14 3 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 17) + (19 * f + 6) + 15 := by lib_int
        _ = x + -x + 15 := by rw [← h1, ← h2]
        _ = 15 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 13 4 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 17) + (19 * f + 7) + 14 := by lib_int
        _ = x + -x + 14 := by rw [← h1, ← h2]
        _ = 14 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 11 6 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 17) + (19 * f + 9) + 12 := by lib_int
        _ = x + -x + 12 := by rw [← h1, ← h2]
        _ = 12 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 9 8 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 17) + (19 * f + 11) + 10 := by lib_int
        _ = x + -x + 10 := by rw [← h1, ← h2]
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 4 13 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 17) + (19 * f + 16) + 5 := by lib_int
        _ = x + -x + 5 := by rw [← h1, ← h2]
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (e + f + -(-2)) 3 14 (by calc (19 : Int) * (e + f + -(-2)) = (19 * e + 17) + (19 * f + 17) + 4 := by lib_int
        _ = x + -x + 4 := by rw [← h1, ← h2]
        _ = 4 := by lib_int) rfl

theorem unit_one (u α : Int × Int) (hu : en u = 1) (pα : Prim19 α) (pu : Prim19 ((Ring19.ring19 LibInt.intR).mul u α)) : u = (Ring19.ring19 LibInt.intR).one := by
  rcases unit_pm u hu with e0 | e0
  · exact e0
  exfalso
  rw [e0, neg_mul'] at pu
  obtain ⟨e, h1⟩ := pα
  obtain ⟨f, h2⟩ := pu
  rw [rho_neg] at h2
  generalize rho α = x at h1 h2
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact one_0 x e f h1 h2
  · exact one_1 x e f h1 h2
  · exact one_2 x e f h1 h2
  · exact one_3 x e f h1 h2
  · exact one_4 x e f h1 h2
  · exact one_5 x e f h1 h2
  · exact one_6 x e f h1 h2
  · exact one_7 x e f h1 h2
  · exact one_8 x e f h1 h2

end Prim19

#print axioms Prim19.rho_mul
#print axioms Prim19.rho_neg
#print axioms Prim19.mulgenD
#print axioms Prim19.mulgen
#print axioms Prim19.mul_0
#print axioms Prim19.mul_1
#print axioms Prim19.mul_2
#print axioms Prim19.mul_3
#print axioms Prim19.mul_4
#print axioms Prim19.mul_5
#print axioms Prim19.mul_6
#print axioms Prim19.mul_7
#print axioms Prim19.mul_8
#print axioms Prim19.prim_mul
#print axioms Prim19.prim_cj
#print axioms Prim19.unit_pm
#print axioms Prim19.neg_mul'
#print axioms Prim19.normalize
#print axioms Prim19.one_0
#print axioms Prim19.one_1
#print axioms Prim19.one_2
#print axioms Prim19.one_3
#print axioms Prim19.one_4
#print axioms Prim19.one_5
#print axioms Prim19.one_6
#print axioms Prim19.one_7
#print axioms Prim19.one_8
#print axioms Prim19.unit_one
