/-
  lib/DetKernel.lean — T46 shared library, cycle 338 (G15-1): tools for elimination.

    pick_rng        Σ_{j<n} [j = c]·f j = f c   (c < n)
    sum_split0      Σ_{j<n+1} f j = f 0 + Σ_{k<n} f (k+1)
    colop           (A·E)_{ik} = A_ik + A_ic (v_k − δ_ck),  E = I with row c replaced by v     (k < n)
    det_E           det E = v_c                                              (c < n)
    det_row0_single row 0 is 0 outside c ⇒ det (n+1) A = (−1)^c A_0c det(minor A c)
    colmap_surj     k ≠ c, k < n+1 ⇒ ∃ k' < n, (k' < c ? k' : k'+1) = k
  Lean 4 core only, no axioms.
-/
import lib.CharFF
import lib.Adjugate

namespace LibDetKernel
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetDep LibCramerRow

variable {R : Type} (K : CRing R)

theorem pick_rng (n c : Nat) (hc : c < n) (f : Nat → R) :
    sum (toSemi K) (fun j => K.mul (indK (toSemi K) (decide (j = c))) (f j)) (rng n) = f c :=
  pickK (toSemi K) (rng n) c (onehot_rng (toSemi K) c n hc) f

theorem sum_split0 (n : Nat) (f : Nat → R) :
    sum (toSemi K) f (rng (n + 1)) = K.add (f 0) (sum (toSemi K) (fun k => f (k + 1)) (rng n)) := by
  rw [show n + 1 = 1 + n by lib_nat, rng_add, sum_append (toSemi K), sum_map]
  show K.add (K.add (f 0) K.zero) _ = _
  rw [sum_ext (toSemi K) (fun a => f (1 + a)) (fun k => f (k + 1)) (fun k => by rw [Nat.add_comm])]
  lib_ring

theorem colop (n : Nat) (A : Nat → Nat → R) (c : Nat) (v : Nat → R) (i k : Nat) (hk : k < n) (hc : c < n) :
    mmul (toSemi K) n A (setRow (idM K) c v) i k
      = K.add (A i k) (K.mul (A i c) (K.add (v k) (K.neg (idM K c k)))) := by
  have pt : ∀ j, K.mul (A i j) (setRow (idM K) c v j k)
      = K.add (K.mul (A i j) (idM K j k)) (K.mul (indK (toSemi K) (decide (j = c))) (K.mul (A i j) (K.add (v k) (K.neg (idM K c k))))) := by
    intro j
    cases Nat.decEq j c with
    | isTrue e =>
      rw [e, setRow_k, decide_eq_true rfl]
      show _ = K.add _ (K.mul K.one _); lib_ring
    | isFalse e =>
      rw [setRow_o (idM K) c v j k e, decide_eq_false e]
      show _ = K.add _ (K.mul K.zero _); lib_ring
  show sum (toSemi K) (fun j => K.mul (A i j) (setRow (idM K) c v j k)) (rng n) = _
  rw [sum_ext (toSemi K) _ _ pt, LibDetRow.sum_addK K]
  rw [pick_rng K n c hc (fun j => K.mul (A i j) (K.add (v k) (K.neg (idM K c k))))]
  rw [show sum (toSemi K) (fun j => K.mul (A i j) (idM K j k)) (rng n) = A i k from mmul_ident_r (toSemi K) n A i hk]

theorem det_E (n : Nat) (c : Nat) (hc : c < n) (v : Nat → R) : det K n (setRow (idM K) c v) = v c := by
  rw [det_ext K n (setRow (idM K) c v) (setRow (idM K) c (fun j => comb K (idM K) v n j)) (fun r j _ hj => by
      cases Nat.decEq r c with
      | isTrue e =>
        rw [e, setRow_k, setRow_k]
        show v j = sum (toSemi K) (fun i => K.mul (v i) (idM K i j)) (rng n)
        exact ((sum_ext (toSemi K) (fun i => K.mul (v i) (idM K i j)) (fun i => K.mul (indK (toSemi K) (decide (i = j))) (v i))
          (fun i => K.mul_comm _ _) (rng n)).trans (pick_rng K n j hj v)).symm
      | isFalse e => rw [setRow_o _ c _ r j e, setRow_o _ c _ r j e])]
  rw [cramer_row K n (idM K) c hc v _ (fun _ => rfl), det_ident]; lib_ring

theorem det_row0_single (n : Nat) (A : Nat → Nat → R) (c : Nat) (hc : c < n + 1)
    (h0 : ∀ j, j < n + 1 → j ≠ c → A 0 j = K.zero) :
    det K (n + 1) A = K.mul (K.mul (sg K c) (A 0 c)) (det K n (minor A c)) := by
  show sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j))) (rng (n + 1)) = _
  rw [sum_ext_mem (toSemi K) _ (fun j => K.mul (indK (toSemi K) (decide (j = c)))
      (K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j)))) (rng (n + 1)) (fun j hj => by
    cases Nat.decEq j c with
    | isTrue e => rw [e, decide_eq_true rfl]; show _ = K.mul K.one _; lib_ring
    | isFalse e =>
      rw [h0 j (LibBinom.mem_rng hj) e, decide_eq_false e]; show _ = K.mul K.zero _; lib_ring)]
  exact pick_rng K (n + 1) c hc _

theorem colmap_surj (n c k : Nat) (hc : c < n + 1) (hk : k < n + 1) (hkc : k ≠ c) :
    ∃ k', k' < n ∧ cond (Nat.blt k' c) k' (k' + 1) = k := by
  cases Nat.lt_or_ge k c with
  | inl lt =>
    exact ⟨k, Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hc), by rw [LibDetAlt.blt_true lt]; rfl⟩
  | inr ge =>
    cases k with
    | zero =>
      have : c = 0 := Nat.le_antisymm ge (Nat.zero_le c)
      exact absurd this.symm hkc
    | succ m =>
      have hcm : c ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne ge (fun e => hkc e.symm))
      exact ⟨m, Nat.lt_of_succ_lt_succ hk, by rw [LibDetAlt.blt_false hcm]; rfl⟩

end LibDetKernel
#print axioms LibDetKernel.colop
#print axioms LibDetKernel.det_E
#print axioms LibDetKernel.det_row0_single
#print axioms LibDetKernel.colmap_surj

#print axioms LibDetKernel.pick_rng
#print axioms LibDetKernel.sum_split0
