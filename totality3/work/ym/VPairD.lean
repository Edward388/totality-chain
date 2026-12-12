/-
  ym/VPairD — T45, G56e-4b5f (a): every pair term of the u gap in one formula. For all e, f,
      g(j+2e+1)·g(j+2f+1) − g(j+2e)·g(j+2f+2) = 4·y^{2M²}·[φ_M(|e − f|) − φ_M(|e − f − 1|)],   M = j + 1 + e + f,
  (|e − f − 1| written dist e (f + 1)); M depends only on the antidiagonal T = e + f.  From VPair.prod_gM.
  Lean 4 core only, no axioms.
-/
import ym.VPair
import ym.ThetaDup4

namespace VPairD

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

theorem pg (y : R) (m u M a b : Nat) (h : m + u = M) (ha : a = m) (hb : b = m + 2 * u) :
    K.mul (VFourG.g K y a) (VFourG.g K y b) = K.mul (K.mul (cN K 4) (pwR K y (2 * (M * M)))) (VPair.phi K y M u) := by
  rw [ha, hb, ← h]
  exact VPair.prod_gM K y m u

theorem pair_dist (y : R) (j e f : Nat) :
    K.add (K.mul (VFourG.g K y (j + 2 * e + 1)) (VFourG.g K y (j + 2 * f + 1)))
        (K.neg (K.mul (VFourG.g K y (j + 2 * e)) (VFourG.g K y (j + 2 * f + 2))))
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + (e + f)) * (j + 1 + (e + f))))))
          (K.add (VPair.phi K y (j + 1 + (e + f)) (CgSplit.dist e f))
            (K.neg (VPair.phi K y (j + 1 + (e + f)) (CgSplit.dist e (f + 1))))) := by
  cases Nat.lt_or_ge f e with
  | inl hlt =>
    match Nat.le.dest hlt with
    | ⟨t, ht⟩ =>
      rw [K.mul_comm (VFourG.g K y (j + 2 * e + 1)), K.mul_comm (VFourG.g K y (j + 2 * e)),
        pg K y (j + 2 * f + 1) (t + 1) (j + 1 + (e + f)) _ _ (by rw [← ht]; lib_nat) rfl (by rw [← ht]; lib_nat),
        pg K y (j + 2 * f + 2) t (j + 1 + (e + f)) _ _ (by rw [← ht]; lib_nat) rfl (by rw [← ht]; lib_nat),
        show CgSplit.dist e f = t + 1 by rw [← ht, show f + 1 + t = f + (t + 1) by lib_nat]; exact ThetaDup4.dist_right f (t + 1),
        show CgSplit.dist e (f + 1) = t by rw [← ht]; exact ThetaDup4.dist_right (f + 1) t]
      generalize K.mul (cN K 4) (pwR K y (2 * ((j + 1 + (e + f)) * (j + 1 + (e + f))))) = W
      generalize VPair.phi K y (j + 1 + (e + f)) (t + 1) = p; generalize VPair.phi K y (j + 1 + (e + f)) t = q
      lib_ring
  | inr hge =>
    match Nat.le.dest hge with
    | ⟨t, ht⟩ =>
      rw [pg K y (j + 2 * e + 1) t (j + 1 + (e + f)) _ _ (by rw [← ht]; lib_nat) rfl (by rw [← ht]; lib_nat),
        pg K y (j + 2 * e) (t + 1) (j + 1 + (e + f)) _ _ (by rw [← ht]; lib_nat) rfl (by rw [← ht]; lib_nat),
        show CgSplit.dist e f = t by rw [← ht]; exact ThetaDup4.dist_left e t,
        show CgSplit.dist e (f + 1) = t + 1 by rw [← ht, show e + t + 1 = e + (t + 1) by lib_nat]; exact ThetaDup4.dist_left e (t + 1)]
      generalize K.mul (cN K 4) (pwR K y (2 * ((j + 1 + (e + f)) * (j + 1 + (e + f))))) = W
      generalize VPair.phi K y (j + 1 + (e + f)) (t + 1) = p; generalize VPair.phi K y (j + 1 + (e + f)) t = q
      lib_ring

end VPairD

#print axioms VPairD.pg
#print axioms VPairD.pair_dist
