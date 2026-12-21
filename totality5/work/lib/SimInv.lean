/-
  lib/SimInv.lean — T46 shared library, cycle 487 (G152): similarity invariance of local factors.

  Any commutative ring, n×n, P Q = I (i, j < n):
    lin_left     (P (I − xM))_{il} = P_il − x (PM)_il                      (l < n not needed, i arbitrary)
    sandwich     (P (I − xM) Q)_{ij} = δ_ij − x (P M Q)_{ij}               (i, j < n)
    det_sim      det(I − x·PMQ) = det(I − xM)
  (The L-factor det(1 − AX) depends only on the similarity class of the Satake matrix — basis for diagonalization (G151).)
  Lean 4 core only, no axioms.
-/
import lib.CGDiag

namespace LibSimInv
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum

variable {R : Type} (K : CRing R) (n : Nat)

theorem lin_left (P M : Nat → Nat → R) (x : R) (i l : Nat) (hl : l < n) :
    mmul (toSemi K) n P (imx K M x) i l = K.add (P i l) (K.neg (K.mul x (mmul (toSemi K) n P M i l))) := by
  show sum (toSemi K) (fun k => K.mul (P i k) (K.add (idM K k l) (K.neg (K.mul x (M k l))))) (rng n) = _
  rw [sum_ext (toSemi K) _ (fun k => K.add (K.mul (indK (toSemi K) (decide (k = l))) (P i k)) (K.neg (K.mul x (K.mul (P i k) (M k l)))))
    (fun k => by show K.mul (P i k) (K.add (indK (toSemi K) (decide (k = l))) (K.neg (K.mul x (M k l)))) = _; lib_ring)]
  refine Eq.trans (sum_add (toSemi K) _ _ _) ?_
  rw [LibDetKernel.pick_rng K n l hl, LibSum.sum_neg]
  show K.add (P i l) (K.neg (sum (toSemi K) (fun k => K.mul x (K.mul (P i k) (M k l))) (rng n))) = _
  rw [show sum (toSemi K) (fun k => K.mul x (K.mul (P i k) (M k l))) (rng n)
      = K.mul x (sum (toSemi K) (fun k => K.mul (P i k) (M k l)) (rng n)) from (mul_sum (toSemi K) x _ _).symm]; rfl

theorem sandwich (P M Q : Nat → Nat → R) (x : R) (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    mmul (toSemi K) n (mmul (toSemi K) n P (imx K M x)) Q i j
      = imx K (mmul (toSemi K) n (mmul (toSemi K) n P M) Q) x i j := by
  show sum (toSemi K) (fun l => K.mul (mmul (toSemi K) n P (imx K M x) i l) (Q l j)) (rng n) = _
  rw [sum_ext_mem (toSemi K) _ (fun l => K.add (K.mul (P i l) (Q l j)) (K.neg (K.mul x (K.mul (mmul (toSemi K) n P M i l) (Q l j))))) (rng n)
    (fun l hl => by rw [lin_left K n P M x i l (LibBinom.mem_rng hl)]; lib_ring)]
  refine Eq.trans (sum_add (toSemi K) _ _ _) ?_
  rw [LibSum.sum_neg]
  show K.add (mmul (toSemi K) n P Q i j)
    (K.neg (sum (toSemi K) (fun l => K.mul x (K.mul (mmul (toSemi K) n P M i l) (Q l j))) (rng n))) = _
  rw [hPQ i j hi hj, show sum (toSemi K) (fun l => K.mul x (K.mul (mmul (toSemi K) n P M i l) (Q l j))) (rng n)
      = K.mul x (sum (toSemi K) (fun l => K.mul (mmul (toSemi K) n P M i l) (Q l j)) (rng n)) from (mul_sum (toSemi K) x _ _).symm]; rfl

/-- **P Q = I ⇒ det(I − x PMQ) = det(I − xM).** -/
theorem det_sim (P M Q : Nat → Nat → R) (x : R) (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j) :
    det K n (imx K (mmul (toSemi K) n (mmul (toSemi K) n P M) Q) x) = det K n (imx K M x) := by
  have hPQd : K.mul (det K n P) (det K n Q) = K.one := by
    rw [← LibDetMul.det_mul]
    exact (det_ext K n _ _ hPQ).trans (det_ident K n)
  rw [← det_ext K n _ _ (fun i j hi hj => sandwich K n P M Q x hPQ i j hi hj)]
  refine Eq.trans (LibDetMul.det_mul K n _ Q) ?_
  rw [LibDetMul.det_mul, show K.mul (K.mul (det K n P) (det K n (imx K M x))) (det K n Q)
      = K.mul (det K n (imx K M x)) (K.mul (det K n P) (det K n Q)) by lib_ring, hPQd]
  lib_ring

end LibSimInv

#print axioms LibSimInv.lin_left
#print axioms LibSimInv.sandwich
#print axioms LibSimInv.det_sim
