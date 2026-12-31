/-
  lib/PermMul.lean — T46 shared library, cycle 356 (G33): multiplicativity of permutation determinants.

    nth_map          i < |l| ⇒ (l.map f)_i = f(l_i)
    sel_mul          for l with values < n (|l| = n), I_l · I_m = I_{m∘l}  (i, j < n)
    sign_mul         det(I_{m∘l}) = det(I_l)·det(I_m)          (m∘l = l.map (nth m))
  (For permutations, sgn(m∘l) = sgn(l) sgn(m); together with PermSign, the sign is a homomorphism.)
  Lean 4 core only, no axioms.
-/
import lib.LinSolve

namespace LibPermMul
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetExpand LibDetSel

variable {R : Type} (K : CRing R)

theorem nth_map (f : Nat → Nat) : ∀ (l : List Nat) (i : Nat), i < l.length → nth (l.map f) i = f (nth l i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nth_map f l i (Nat.lt_of_succ_lt_succ h)

theorem sel_mul (n : Nat) (l m : List Nat) (hl : l.length = n) (hv : ∀ x, x ∈ l → x < n) (i j : Nat) (hi : i < n) :
    mmul (toSemi K) n (selR (idM K) l) (selR (idM K) m) i j = selR (idM K) (l.map (nth m)) i j := by
  show sum (toSemi K) (fun k => K.mul (idM K (nth l i) k) (idM K (nth m k) j)) (rng n) = idM K (nth (l.map (nth m)) i) j
  rw [nth_map _ l i (by rw [hl]; exact hi)]
  exact LibSM.pick_l K n (nth l i) (hv _ (LibDetPermList.nth_mem l i (by rw [hl]; exact hi))) (fun k => idM K (nth m k) j)

/-- **det(I_{m∘l}) = det(I_l)·det(I_m).** -/
theorem sign_mul (n : Nat) (l m : List Nat) (hl : l.length = n) (hv : ∀ x, x ∈ l → x < n) :
    det K n (selR (idM K) (l.map (nth m))) = K.mul (det K n (selR (idM K) l)) (det K n (selR (idM K) m)) := by
  rw [← LibDetMul.det_mul]
  exact det_ext K n _ _ (fun i j hi _ => (sel_mul K n l m hl hv i j hi).symm)

end LibPermMul

#print axioms LibPermMul.nth_map
#print axioms LibPermMul.sign_mul

#print axioms LibPermMul.sel_mul
