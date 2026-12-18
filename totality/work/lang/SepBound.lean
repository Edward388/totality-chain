/-
  lang/SepBound — the pair constant is below the separating power of ℓ (LGL P2d-0, T4, K7c, MG9d-3c-3h: distinct
  root sequences from distinct picked conjugates, toward Tower.galois). A picked sample is a root modulo
  ℓ^(cG+1) with cG + 1 = (a+1)^(T+1) = 2δ + 1 + t (a + 1 = D′ + 1 the enlarged pair constant), and its root sequence
  stays within ℓ^(δ+1+t) of it (lang/PRootNear). Two samples with pair relation b (x − x′) = ι(a+1) + ℓ^N E can
  therefore be separated at ℓ^(δ+1+t) once a + 1 < ℓ^(δ+1+t). For ℓ = l′ + 2:
      (n+1) + (n+1) ≤ ℓ^(n+1)                                                                      (dbl_le)
      (a+1)^(T+1) = δ + δ + 1 + t  ⇒  a + 1 < ℓ^(δ+1+t)                                            (sep)
  since a + 1 ≤ (a+1)^(T+1) = δ + (δ+1+t) < 2(δ+1+t); the exponent tri(r+2) of lang/WRootsF has this form (sep_tri).
    dbl_le, sep, sep_tri
  Lean 4 core plus lang/PairScale (lib_nat); proofs by hand, no axioms.
-/
import lang.PairScale

namespace SepBound

open HSplitD (tri)

/-- **2(n+1) ≤ ℓ^(n+1).** -/
theorem dbl_le (l' : Nat) : ∀ n : Nat, n + 1 + (n + 1) ≤ (l' + 2) ^ (n + 1)
  | 0 => by
    show 2 ≤ (l' + 2) ^ 0 * (l' + 2)
    have e : (l' + 2) ^ 0 * (l' + 2) = 2 + l' := by
      show 1 * (l' + 2) = 2 + l'
      lib_nat
    rw [e]
    exact Nat.le_add_right 2 l'
  | n + 1 => by
    have ih := dbl_le l' n
    have e : (l' + 2) ^ (n + 1 + 1) = (l' + 2) ^ (n + 1) * l' + ((l' + 2) ^ (n + 1) + (l' + 2) ^ (n + 1)) := by
      show (l' + 2) ^ (n + 1) * (l' + 2) = _
      generalize (l' + 2) ^ (n + 1) = P
      lib_nat
    have h1 : n + 1 + 1 + (n + 1 + 1) ≤ (n + 1 + (n + 1)) + (n + 1 + (n + 1)) := by
      have e1 : (n + 1 + (n + 1)) + (n + 1 + (n + 1)) = (n + 1 + 1 + (n + 1 + 1)) + (n + n) := by lib_nat
      rw [e1]
      exact Nat.le_add_right _ _
    have h2 : (n + 1 + (n + 1)) + (n + 1 + (n + 1)) ≤ (l' + 2) ^ (n + 1) + (l' + 2) ^ (n + 1) := Nat.add_le_add ih ih
    rw [e]
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_add_left _ _))

/-- **the pair constant a + 1 is below ℓ^(δ+1+t) when (a+1)^(T+1) = 2δ + 1 + t.** -/
theorem sep (l' a δ T t : Nat) (h : (a + 1) ^ (T + 1) = δ + δ + 1 + t) : a + 1 < (l' + 2) ^ (δ + 1 + t) := by
  obtain ⟨u, hu⟩ := PairScale.pow_ge a T
  have e1 : a + 1 + u = δ + δ + 1 + t := hu.symm.trans h
  have h1 : a + 1 ≤ δ + (δ + 1 + t) := by
    have e : δ + (δ + 1 + t) = a + 1 + u := Eq.trans (by lib_nat : δ + (δ + 1 + t) = δ + δ + 1 + t) e1.symm
    rw [e]
    exact Nat.le_add_right (a + 1) u
  have h2 : δ + (δ + 1 + t) < δ + t + 1 + (δ + t + 1) := by
    show δ + (δ + 1 + t) + 1 ≤ _
    have e : δ + t + 1 + (δ + t + 1) = δ + (δ + 1 + t) + 1 + t := by lib_nat
    rw [e]
    exact Nat.le_add_right _ _
  have h3 := dbl_le l' (δ + t)
  have e3 : δ + 1 + t = δ + t + 1 := by lib_nat
  rw [e3]
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)

/-- **the same for the exponent tri(r + 2) of lang/WRootsF.** -/
theorem sep_tri (l' a δ r t : Nat) (h : (a + 1) ^ tri (r + 1 + 1) = δ + δ + 1 + t) : a + 1 < (l' + 2) ^ (δ + 1 + t) :=
  sep l' a δ (tri (r + 1) + r) t h

end SepBound

#print axioms SepBound.dbl_le
#print axioms SepBound.sep
#print axioms SepBound.sep_tri
