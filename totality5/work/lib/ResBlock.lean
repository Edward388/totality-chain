/-
  lib/ResBlock.lean — T46 shared library: a Sylvester-shaped matrix whose top n rows are x^i f (f monic of degree
  m = m' + 1) and whose lower rows vanish in the columns ≥ m has determinant ± det of its lower-left m × m block.
  Columns m … m + n − 1 are cycled to the front (transpose + lib/ResSwap.det_cr), the result is block upper
  triangular (lib/DetBlock.det_block) and its top-left block is unit lower triangular.
    Bc, det_bc               the column-cycled matrix and its determinant
    det_res_block            det_(m)(A_(n+i, j)) = ((−1)^(n+m'))^n · det_(n+m) A
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResTop
import lib.DetBlock

namespace LibResBlock
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibResMulA LibResSwap LibResTop LibResRed
  LibMat LibDetTrans

variable {R : Type} (K : CRing R)

/-- columns m' + 1 … of A cycled to the front. -/
def Bc (n m' : Nat) (A : Nat → Nat → R) : Nat → Nat → R := fun r c =>
  cond (Nat.blt c n) (A r (n + m' + 1 - n + c)) (A r (c - n))

theorem det_bc (n m' : Nat) (A : Nat → Nat → R) :
    det K (n + m' + 1) (Bc n m' A) = K.mul (pw K (sg K (n + m')) n) (det K (n + m' + 1) A) := by
  rw [← LibDetCol.tr K (Bc n m' A), det_ext K _ (fun i j => Bc n m' A j i) (Cr (n + m') (fun i j => A j i) n) (fun i j _ _ => rfl),
    det_cr K (n + m') _ n (Nat.le_trans (Nat.le_add_right n m') (Nat.le_succ _)), LibDetCol.tr K A]

theorem det_res_block (n m' : Nat) (A : Nat → Nat → R) (f : List R) (hf : f.length = m' + 2)
    (hm : cf K f (m' + 1) = K.one)
    (htop : ∀ i c, i < n → A i c = cf K (zeros K i ++ f) c)
    (hlow : ∀ j c, j < m' + 1 → m' + 1 ≤ c → A (n + j) c = K.zero) :
    det K (m' + 1) (fun i j => A (n + i) j) = K.mul (pw K (sg K (n + m')) n) (det K (n + (m' + 1)) A) := by
  have hsub : n + m' + 1 - n = m' + 1 := by
    rw [show n + m' + 1 = n + (m' + 1) by lib_nat]; exact add_sub_left' n (m' + 1)
  have hblk : det K (n + (m' + 1)) (Bc n m' A)
      = K.mul (det K n (Bc n m' A)) (det K (m' + 1) (fun i j => Bc n m' A (n + i) (n + j))) :=
    LibDetBlock.det_block K (m' + 1) n _ (fun r c hr1 hr2 hc => by
      show cond (Nat.blt c n) (A r (n + m' + 1 - n + c)) (A r (c - n)) = K.zero
      rw [blt_of_lt hc, hsub]
      obtain ⟨j, hj⟩ := Nat.le.dest hr1
      subst hj
      exact hlow j _ (Nat.lt_of_add_lt_add_left hr2) (Nat.le_add_right _ _))
  have htl : det K n (Bc n m' A) = K.one := by
    rw [det_lower K n _ (fun i c hic hc => by
      show cond (Nat.blt c n) (A i (n + m' + 1 - n + c)) (A i (c - n)) = K.zero
      rw [blt_of_lt hc, hsub, htop i _ (Nat.lt_trans hic hc)]
      obtain ⟨d, hd⟩ := Nat.le.dest hic
      rw [show m' + 1 + c = i + (m' + 2 + d) by rw [← hd]; lib_nat, cf_zeros_add,
        cf_ge K f _ (by rw [hf]; exact Nat.le_add_right _ _)]; rfl)]
    exact LibResLin.diag_one K n _ (fun i hi => by
      show cond (Nat.blt i n) (A i (n + m' + 1 - n + i)) (A i (i - n)) = K.one
      rw [blt_of_lt hi, hsub, htop i _ hi, show m' + 1 + i = i + (m' + 1) by lib_nat, cf_zeros_add, hm]; rfl)
  have hbr : det K (m' + 1) (fun i j => Bc n m' A (n + i) (n + j)) = det K (m' + 1) (fun i j => A (n + i) j) :=
    det_ext K (m' + 1) _ _ (fun i j _ _ => by
      show cond (Nat.blt (n + j) n) (A (n + i) (n + m' + 1 - n + (n + j))) (A (n + i) (n + j - n)) = A (n + i) j
      rw [blt_false_of_le (Nat.le_add_right n j), add_sub_left']; rfl)
  have hB := det_bc K n m' A
  rw [show n + m' + 1 = n + (m' + 1) by lib_nat, hblk, htl, hbr] at hB
  rw [show n + (m' + 1) = n + m' + 1 by lib_nat] at hB ⊢
  rw [← hB]; lib_ring

end LibResBlock

#print axioms LibResBlock.det_bc
#print axioms LibResBlock.det_res_block
