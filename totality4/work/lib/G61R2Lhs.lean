/-
  lib/G61R2Lhs.lean — T46 shared library (G1374k, L4): products of weighted self-convolutions as grid sums.

  X_k = (k+1) A_k, W(i,m) = (i+1)(m−i+1), Pr A m i = A_i A_(m−i):
    cv_w       (X ⋆ X)_m = Σ_(i ≤ m) W(i,m) · Pr A m i
    prod_gs    (X ⋆ X)_m · (X ⋆ X)_m' = gs (W(i,m) W(j,m')) (Pr A m) (Pr A m') m m'
    pr_sym     Pr A m (m − i) = Pr A m i  (i ≤ m)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GridSym8

namespace LibG61R2Lhs
open DetChain LibRing LibSum LibSemi LibGridSym

variable {R : Type} (K : CRing R)

def Xw (A : Nat → R) (k : Nat) : R := K.mul (castN K (k + 1)) (A k)
def W (i m : Nat) : R := K.mul (castN K (i + 1)) (castN K (m - i + 1))
def Pr (A : Nat → R) (m i : Nat) : R := K.mul (A i) (A (m - i))

theorem cv_w (A : Nat → R) (m : Nat) :
    LibNewton.cv K (Xw K A) (Xw K A) m = sum (toSemi K) (fun i => K.mul (W K i m) (Pr K A m i)) (rng (m + 1)) := by
  rw [LibMacMahon.cv_as_sum' K m]
  exact sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (K.mul (castN K (i + 1)) (A i)) (K.mul (castN K (m - i + 1)) (A (m - i)))
      = K.mul (K.mul (castN K (i + 1)) (castN K (m - i + 1))) (K.mul (A i) (A (m - i)))
    lib_ring) _

theorem prod_gs (A : Nat → R) (m m' : Nat) :
    K.mul (LibNewton.cv K (Xw K A) (Xw K A) m) (LibNewton.cv K (Xw K A) (Xw K A) m')
      = gs K (fun i j => K.mul (W K i m) (W K j m')) (Pr K A m) (Pr K A m') m m' := by
  rw [cv_w, cv_w]
  refine Eq.trans (sum_mul_sum (toSemi K) _ _ _ _) ?_
  unfold gs
  exact sum_ext (toSemi K) _ _ (fun i => sum_ext (toSemi K) _ _ (fun j => by
    show K.mul (K.mul (W K i m) (Pr K A m i)) (K.mul (W K j m') (Pr K A m' j))
      = K.mul (K.mul (W K i m) (W K j m')) (K.mul (Pr K A m i) (Pr K A m' j))
    lib_ring) _) _

theorem pr_sym (A : Nat → R) (m i : Nat) (h : i ≤ m) : Pr K A m (m - i) = Pr K A m i := by
  unfold Pr
  obtain ⟨k, hk⟩ := LibMacMahon.exists_add h
  rw [hk, LibMacMahon.sub_left' i k, show i + k - k = i by rw [Nat.add_comm]; exact LibMacMahon.sub_left' k i, K.mul_comm]

end LibG61R2Lhs

#print axioms LibG61R2Lhs.cv_w
#print axioms LibG61R2Lhs.prod_gs
#print axioms LibG61R2Lhs.pr_sym
