/-
  lib/DeltaTP2.lean — T46 shared library (G1371): the LC-minor matrix Δ_{a,b} = A_a A_b − A_(a−1) A_(b+1) is TP2.

  Any commutative ring; ordered commutative ring (YMChain.ORing) for the inequality. Indices shifted to avoid a − 1:
    dl A a b        Δ_{a+1,b} = A_(a+1) A_b − A_a A_(b+1)
    dl_identity     dl i k · dl j l − dl i l · dl j k = (A_(i+1) A_j − A_i A_(j+1)) (A_(k+1) A_l − A_k A_(l+1))
                    (2×2 Cauchy–Binet for ⟨(A_(a+1), A_a), (A_b, −A_(b+1))⟩)
    dl_tp2          A ≥ 0 with the inner inequality, i < j, k < l ⇒ dl i l · dl j k ≤ dl i k · dl j l
  (Key lemma of the r = 1 self-convolution inequality, agent3 T45 G61.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DPFin

namespace LibDeltaTP2
open DetChain LibRing YMChain LibLCConv LibPascalLC LibDPFin

variable {R : Type} (K : CRing R) (O : ORing K)

def dl (A : Nat → R) (a b : Nat) : R := sub K (K.mul (A (a + 1)) (A b)) (K.mul (A a) (A (b + 1)))

theorem dl_identity (A : Nat → R) (i j k l : Nat) :
    sub K (K.mul (dl K A i k) (dl K A j l)) (K.mul (dl K A i l) (dl K A j k))
      = K.mul (sub K (K.mul (A (i + 1)) (A j)) (K.mul (A i) (A (j + 1)))) (sub K (K.mul (A (k + 1)) (A l)) (K.mul (A k) (A (l + 1)))) := by
  unfold dl sub; lib_ring

/-- **Δ is TP2.** -/
theorem dl_tp2 (A : Nat → R) (hi : Inner K O A) (i j k l : Nat) (hij : i < j) (hkl : k < l) :
    O.le (K.mul (dl K A i l) (dl K A j k)) (K.mul (dl K A i k) (dl K A j l)) := by
  apply le_of_sub_nonneg K O
  rw [dl_identity]
  obtain ⟨p, hp⟩ := LibMacMahon.exists_add (show i + 1 ≤ j from hij)
  obtain ⟨q, hq⟩ := LibMacMahon.exists_add (show k + 1 ≤ l from hkl)
  have h1 := hi i 1 p
  have h2 := hi k 1 q
  rw [show i + 1 + 1 + p = j + 1 by rw [hp]; lib_nat, show i + 1 + p = j by rw [hp]] at h1
  rw [show k + 1 + 1 + q = l + 1 by rw [hq]; lib_nat, show k + 1 + q = l by rw [hq]] at h2
  exact O.mul_nonneg _ _ (sub_nonneg_of_le K O _ _ h1) (sub_nonneg_of_le K O _ _ h2)

end LibDeltaTP2

#print axioms LibDeltaTP2.dl_identity
#print axioms LibDeltaTP2.dl_tp2
