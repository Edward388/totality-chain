/-
  lib/DqId.lean — T46 shared library, cycle 615 (G359b-1): derivative of the determinant at the identity = trace.

  Any commutative ring (DetPert.dq, dq A B 0 = derivative of det at A in direction B):
    dq_ext     equal entries within range ⇒ equal dq
    det_col0   first column 0 ⇒ det = 0
    dq_id      dq n I B 0 = tr B                  (det(I + xB) = 1 + x tr B + x²·…)
  Lean 4 core only, no axioms.
-/
import lib.DetPert2

namespace LibDqId
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetPert LibDetPert2 LibCharLin

variable {R : Type} (K : CRing R)

theorem skip_lt (n j k : Nat) (hk : k < n) : cond (Nat.blt k j) k (k + 1) < n + 1 := by
  cases Nat.blt k j
  · exact Nat.succ_lt_succ hk
  · exact Nat.lt_succ_of_lt hk

theorem dq_ext : ∀ (n : Nat) (A A' B B' : Nat → Nat → R) (x : R),
    (∀ i j, i < n → j < n → A i j = A' i j) → (∀ i j, i < n → j < n → B i j = B' i j) →
    dq K n A B x = dq K n A' B' x
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, A, A', B, B', x, hA, hB => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (det K n (minor (pl K A B x) j))) (K.mul (A 0 j) (dq K n (minor A j) (minor B j) x)))) (rng (n + 1))
      = sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B' 0 j) (det K n (minor (pl K A' B' x) j))) (K.mul (A' 0 j) (dq K n (minor A' j) (minor B' j) x)))) (rng (n + 1))
    apply sum_ext_mem (toSemi K); intro j hj
    have hj' := LibBinom.mem_rng hj
    have mA : ∀ r k, r < n → k < n → minor A j r k = minor A' j r k := fun r k hr hk =>
      hA _ _ (Nat.succ_lt_succ hr) (skip_lt n j k hk)
    have mB : ∀ r k, r < n → k < n → minor B j r k = minor B' j r k := fun r k hr hk =>
      hB _ _ (Nat.succ_lt_succ hr) (skip_lt n j k hk)
    have hd : det K n (minor (pl K A B x) j) = det K n (minor (pl K A' B' x) j) :=
      det_ext K n _ _ (fun r k hr hk => by
        show K.add (minor A j r k) (K.mul x (minor B j r k)) = K.add (minor A' j r k) (K.mul x (minor B' j r k))
        rw [mA r k hr hk, mB r k hr hk])
    rw [hd, dq_ext n (minor A j) (minor A' j) (minor B j) (minor B' j) x mA mB,
      hA 0 j (Nat.succ_pos n) hj', hB 0 j (Nat.succ_pos n) hj']

theorem det_col0 (n : Nat) (A : Nat → Nat → R) (hn : 0 < n) (h : ∀ r, A r 0 = K.zero) : det K n A = K.zero := by
  rw [← LibDetCol.tr K A n]
  exact LibDetRow.det_row_zero K n _ 0 hn (fun j => h j)

/-- **dq n I B 0 = tr B.** -/
theorem dq_id : ∀ (n : Nat) (B : Nat → Nat → R), dq K n (idM K) B K.zero = trace (toSemi K) n B
  | 0, _ => rfl
  | n + 1, B => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (det K n (minor (pl K (idM K) B K.zero) j))) (K.mul (idM K 0 j) (dq K n (minor (idM K) j) (minor B j) K.zero)))) (rng (n + 1))
      = trace (toSemi K) (n + 1) B
    rw [LibDetKernel.sum_split0]
    have hz : sum (toSemi K) (fun k => K.mul (sg K (k + 1))
        (K.add (K.mul (B 0 (k + 1)) (det K n (minor (pl K (idM K) B K.zero) (k + 1))))
          (K.mul (idM K 0 (k + 1)) (dq K n (minor (idM K) (k + 1)) (minor B (k + 1)) K.zero)))) (rng n) = K.zero := by
      refine Eq.trans (sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun k hk => by
        have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) (LibBinom.mem_rng hk)
        have e0 : det K n (minor (pl K (idM K) B K.zero) (k + 1)) = K.zero := by
          refine Eq.trans (pl_zero K (minor (idM K) (k + 1)) (minor B (k + 1)) n) ?_
          exact det_col0 K n _ hn (fun r => idM_succ_zero K r)
        rw [e0, idM_zero_succ]
        generalize sg K (k + 1) = s; generalize B 0 (k + 1) = b; generalize dq K n (minor (idM K) (k + 1)) (minor B (k + 1)) K.zero = q
        lib_ring)) ?_
      exact sum_zero (toSemi K) _
    rw [hz]
    have e1 : det K n (minor (pl K (idM K) B K.zero) 0) = K.one := by
      refine Eq.trans (pl_zero K (minor (idM K) 0) (minor B 0) n) ?_
      refine Eq.trans (det_ext K n _ (idM K) (fun r k _ _ => idM_succ K r k)) ?_
      exact det_ident K n
    have e2 : dq K n (minor (idM K) 0) (minor B 0) K.zero = trace (toSemi K) n (LibCharQuad.sh B) := by
      refine Eq.trans (dq_ext K n _ (idM K) _ (LibCharQuad.sh B) K.zero (fun r k _ _ => idM_succ K r k) (fun _ _ _ _ => rfl)) ?_
      exact dq_id n (LibCharQuad.sh B)
    rw [e1, e2, show idM K 0 0 = K.one from rfl]
    rw [show trace (toSemi K) (n + 1) B = K.add (B 0 0) (trace (toSemi K) n (LibCharQuad.sh B)) from LibDetKernel.sum_split0 K n _]
    generalize trace (toSemi K) n (LibCharQuad.sh B) = T
    show K.add (K.mul K.one (K.add (K.mul (B 0 0) K.one) (K.mul K.one T))) K.zero = _
    lib_ring

end LibDqId

#print axioms LibDqId.dq_ext
#print axioms LibDqId.dq_id

#print axioms LibDqId.skip_lt
#print axioms LibDqId.det_col0
