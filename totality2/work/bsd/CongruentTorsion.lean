/-
  bsd/CongruentTorsion.lean — T39 cycle 96: the torsion term of the congruent number curves.

  Lean 4 core plus bsd/SupersingularCount (affSS). E_n : y² = x³ − n²x reduces mod p to y² = x³ + Dx with
  D ≡ −n². Counting by rfl over the residues of n²:
    count_mod3    3 ∤ n:              #E_n(F_3) = 4          (n² ≡ 1)
    count_mod7    7 ∤ n:              #E_n(F_7) = 8          (n² ≡ 1, 2, 4)
    count_mod11   11 ∤ n:             #E_n(F_11) = 12        (n² ≡ 1, 3, 4, 5, 9)
    affSS_congr   the count depends only on D mod p
  Reduction is injective on torsion at good odd primes (cited, Silverman VII.3.1), so #E_n(Q)_tors divides
  4 if 3 ∤ n, and divides gcd(8, 12) = 4 if 3 ∣ n but 7, 11 ∤ n; E_n[2] has order 4, so E_n(Q)_tors = E_n[2]
  — the tors = 4 used in the BSD computations of the family (n ≤ 200; n = 231 = 3·7·11 would need p = 19).
-/
import bsd.SupersingularCount

namespace CongruentTorsion
open FTAChain FrobChain QRChain ESChain SupersingularCount

theorem affSS_congr (m' D D' : Nat) (h : rem (m' + 1) D = rem (m' + 1) D') :
    affSS (m' + 1) D = affSS (m' + 1) D' := by
  unfold affSS
  apply sum_ext; intro x _
  apply sum_ext; intro y _
  rw [rem_add_congr' m' _ _ (x * x * x) (rem_mul_congr m' D D' x h)]

set_option maxRecDepth 100000 in
theorem count_mod3 (n : Nat) (hn : rem 3 (n * n) = 1) : affSS 3 (2 * (n * n)) + 1 = 4 := by
  have e : rem 3 (2 * (n * n)) = rem 3 (2 * rem 3 (n * n)) := rem_mul_congr' 2 _ _ 2 (rem_idem 2 _).symm
  rw [hn] at e
  rw [affSS_congr 2 _ _ e]; rfl

set_option maxRecDepth 100000 in
/-- D = 6·n² ≡ −n² (mod 7). -/
theorem count_mod7 (n : Nat) (hn : rem 7 (n * n) = 1 ∨ rem 7 (n * n) = 2 ∨ rem 7 (n * n) = 4) :
    affSS 7 (6 * (n * n)) + 1 = 8 := by
  rcases hn with h | h | h <;>
  · have e : rem 7 (6 * (n * n)) = rem 7 (6 * rem 7 (n * n)) := rem_mul_congr' 6 _ _ 6 (rem_idem 6 _).symm
    rw [h] at e
    rw [affSS_congr 6 _ _ e]; rfl

set_option maxRecDepth 100000 in
/-- D = 10·n² ≡ −n² (mod 11). -/
theorem count_mod11 (n : Nat)
    (hn : rem 11 (n * n) = 1 ∨ rem 11 (n * n) = 3 ∨ rem 11 (n * n) = 4 ∨ rem 11 (n * n) = 5 ∨ rem 11 (n * n) = 9) :
    affSS 11 (10 * (n * n)) + 1 = 12 := by
  rcases hn with h | h | h | h | h <;>
  · have e : rem 11 (10 * (n * n)) = rem 11 (10 * rem 11 (n * n)) := rem_mul_congr' 10 _ _ 10 (rem_idem 10 _).symm
    rw [h] at e
    rw [affSS_congr 10 _ _ e]; rfl

end CongruentTorsion

#print axioms CongruentTorsion.affSS_congr
#print axioms CongruentTorsion.count_mod3
#print axioms CongruentTorsion.count_mod7
#print axioms CongruentTorsion.count_mod11
