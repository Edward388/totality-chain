/-
  lib/DetKernel2.lean — T46 shared library, cycle 339 (G15-2): det A = 0 ⇒ rows are linearly dependent (field).

  Field K (decidable equality, inv: a ≠ 0 ⇒ a·inv a = 1):
    LDep n A x       x ≠ 0 (some x_k, k < n) and Σ_i x_i A_ij = 0 (j < n)
    find_nz          (∀ j < m, f j = 0) ∨ ∃ j < m, f j ≠ 0
    sg_ne            (−1)^c ≠ 0
    ker              det A = 0 ⇒ ∃ x, LDep n A x
    det_ne_iff       det A ≠ 0 ⇔ (xᵀA = 0 ⇒ x = 0)        (⇒ is CramerRow.indep_of_det)
  (Induction on n: if row 0 is 0 then x = e_0; otherwise use A_0c ≠ 0 for column elimination B = A·E (det E = 1), row-0 expansion gives det(minor B c) = 0,
   prepend x_0 to the y from the induction hypothesis, and undo E to return to A.)
  Lean 4 core only, no axioms.
-/
import lib.DetKernel

namespace LibDetKernel2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetDep LibDetKernel

variable {R : Type} [DecidableEq R] (K : CRing R)

def LDep (n : Nat) (A : Nat → Nat → R) (x : Nat → R) : Prop :=
  (∃ k, k < n ∧ x k ≠ K.zero) ∧ ∀ j, j < n → sum (toSemi K) (fun i => K.mul (x i) (A i j)) (rng n) = K.zero

theorem find_nz (f : Nat → R) : ∀ m, (∀ j, j < m → f j = K.zero) ∨ ∃ j, j < m ∧ f j ≠ K.zero
  | 0 => Or.inl (fun j h => absurd h (Nat.not_lt_zero j))
  | m + 1 => by
    cases find_nz f m with
    | inr h => obtain ⟨j, hj, e⟩ := h; exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, e⟩
    | inl h =>
      by_cases e : f m = K.zero
      · exact Or.inl (fun j hj => by
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
          | inl ej => rw [ej]; exact e
          | inr lj => exact h j lj)
      · exact Or.inr ⟨m, Nat.lt_succ_self m, e⟩

omit [DecidableEq R] in
theorem sg_sq : ∀ c, K.mul (sg K c) (sg K c) = K.one
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | c + 1 => by
    show K.mul (K.mul (sg K c) (K.neg K.one)) (K.mul (sg K c) (K.neg K.one)) = K.one
    have := sg_sq c
    rw [show K.mul (K.mul (sg K c) (K.neg K.one)) (K.mul (sg K c) (K.neg K.one)) = K.mul (sg K c) (sg K c) by lib_ring, this]

omit [DecidableEq R] in
theorem sg_ne (h10 : K.one ≠ K.zero) (c : Nat) : sg K c ≠ K.zero := fun e => h10 (by
  rw [← sg_sq K c, e]; lib_ring)

def xv (x0 : R) (y : Nat → R) : Nat → R
  | 0 => x0
  | i + 1 => y i

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)

include hK h10 hinv in
/-- **det A = 0 ⇒ rows are linearly dependent.** -/
theorem ker : ∀ (n : Nat) (A : Nat → Nat → R), det K n A = K.zero → ∃ x, LDep K n A x
  | 0, _, h => absurd h h10
  | n + 1, A, hA => by
    cases find_nz K (fun j => A 0 j) (n + 1) with
    | inl h0 =>
      refine ⟨fun i => idM K i 0, ⟨0, Nat.zero_lt_succ n, by show indK (toSemi K) (decide (0 = 0)) ≠ K.zero; rw [decide_eq_true rfl]; exact h10⟩,
        fun j hj => ?_⟩
      exact (pick_rng K (n + 1) 0 (Nat.zero_lt_succ n) (fun i => A i j)).trans (h0 j hj)
    | inr hc =>
      obtain ⟨c, hcn, ha⟩ := hc
      let a := A 0 c
      let v : Nat → R := fun k => cond (decide (k = c)) K.one (K.neg (K.mul (A 0 k) (inv a)))
      let B := mmul (toSemi K) (n + 1) A (setRow (idM K) c v)
      have hB : ∀ i k, k < n + 1 → B i k = K.add (A i k) (K.mul (A i c) (K.add (v k) (K.neg (idM K c k)))) :=
        fun i k hk => colop K (n + 1) A c v i k hk hcn
      have hvc : v c = K.one := by show cond (decide (c = c)) _ _ = _; rw [decide_eq_true rfl]; rfl
      have hic : idM K c c = K.one := by show indK (toSemi K) (decide (c = c)) = K.one; rw [decide_eq_true rfl]; rfl
      have hBc : ∀ i, B i c = A i c := fun i => by rw [hB i c hcn, hvc, hic]; lib_ring
      have hB0 : ∀ k, k < n + 1 → k ≠ c → B 0 k = K.zero := fun k hk hkc => by
        rw [hB 0 k hk]
        have hv : v k = K.neg (K.mul (A 0 k) (inv a)) := by show cond (decide (k = c)) _ _ = _; rw [decide_eq_false hkc]; rfl
        have hi : idM K c k = K.zero := by show indK (toSemi K) (decide (c = k)) = K.zero; rw [decide_eq_false (fun e => hkc e.symm)]; rfl
        rw [hv, hi]
        have t : K.add (A 0 k) (K.mul (A 0 c) (K.add (K.neg (K.mul (A 0 k) (inv a))) (K.neg K.zero)))
            = K.add (A 0 k) (K.neg (K.mul (A 0 k) (K.mul a (inv a)))) := by show _ = K.add (A 0 k) (K.neg (K.mul (A 0 k) (K.mul (A 0 c) (inv (A 0 c))))); lib_ring
        rw [t, hinv a ha]; lib_ring
      have hdetB : det K (n + 1) B = K.zero := by
        show det K (n + 1) (mmul (toSemi K) (n + 1) A (setRow (idM K) c v)) = K.zero
        rw [LibDetMul.det_mul, hA]; lib_ring
      rw [det_row0_single K n B c hcn hB0] at hdetB
      have hm : det K n (minor B c) = K.zero := by
        cases hK _ _ hdetB with
        | inr e => exact e
        | inl e =>
          cases hK _ _ e with
          | inl e' => exact absurd e' (sg_ne K h10 c)
          | inr e' => exact absurd ((hBc 0).symm.trans e') ha
      obtain ⟨y, ⟨k, hk, hyk⟩, hy⟩ := ker n (minor B c) hm
      let S := sum (toSemi K) (fun i => K.mul (y i) (B (i + 1) c)) (rng n)
      let x := xv (K.neg (K.mul (inv a) S)) y
      have hxB : ∀ j, j < n + 1 → sum (toSemi K) (fun i => K.mul (x i) (B i j)) (rng (n + 1)) = K.zero := by
        intro j hj
        rw [sum_split0]
        show K.add (K.mul (K.neg (K.mul (inv a) S)) (B 0 j)) (sum (toSemi K) (fun i => K.mul (y i) (B (i + 1) j)) (rng n)) = K.zero
        cases Nat.decEq j c with
        | isTrue e =>
          rw [e, hBc 0]
          show K.add (K.mul (K.neg (K.mul (inv a) S)) a) S = K.zero
          have t : K.add (K.mul (K.neg (K.mul (inv a) S)) a) S = K.mul S (K.add K.one (K.neg (K.mul a (inv a)))) := by lib_ring
          rw [t, hinv a ha]; lib_ring
        | isFalse e =>
          rw [hB0 j hj e]
          obtain ⟨k', hk', ek⟩ := colmap_surj n c j hcn hj e
          have := hy k' hk'
          rw [← ek]
          show K.add (K.mul _ K.zero) (sum (toSemi K) (fun i => K.mul (y i) (minor B c i k')) (rng n)) = K.zero
          rw [this]; lib_ring
      refine ⟨x, ⟨k + 1, Nat.succ_lt_succ hk, hyk⟩, fun j hj => ?_⟩
      -- A_ij = B_ij − B_ic w
      let w := K.add (v j) (K.neg (idM K c j))
      have pt : ∀ i, K.mul (x i) (A i j) = K.add (K.mul (x i) (B i j)) (K.mul (K.neg w) (K.mul (x i) (B i c))) := by
        intro i
        rw [hB i j hj, hBc i]
        show _ = K.add (K.mul (x i) (K.add (A i j) (K.mul (A i c) w))) (K.mul (K.neg w) (K.mul (x i) (A i c)))
        lib_ring
      rw [sum_ext (toSemi K) _ _ pt, LibDetRow.sum_addK K, hxB j hj]
      rw [show sum (toSemi K) (fun i => K.mul (K.neg w) (K.mul (x i) (B i c))) (rng (n + 1))
          = K.mul (K.neg w) (sum (toSemi K) (fun i => K.mul (x i) (B i c)) (rng (n + 1))) from (mul_sum (toSemi K) _ _ _).symm,
        hxB c hcn]
      lib_ring

include hK h10 hinv in
/-- **det A ≠ 0 ⇔ rows are linearly independent** (field). -/
theorem det_ne_iff (n : Nat) (A : Nat → Nat → R) :
    det K n A ≠ K.zero ↔ ∀ x : Nat → R, (∀ j, j < n → sum (toSemi K) (fun i => K.mul (x i) (A i j)) (rng n) = K.zero) →
      ∀ k, k < n → x k = K.zero := by
  refine ⟨fun hA x hx k hk => ?_, fun hI hA => ?_⟩
  · let A' : Nat → Nat → R := fun i j => cond (Nat.blt j n) (A i j) K.zero
    have hdet : det K n A' = det K n A := det_ext K n A' A (fun i j _ hj => by
      show cond (Nat.blt j n) _ _ = _; rw [LibDetAlt.blt_true hj]; rfl)
    refine LibCramerRow.indep_of_det K hK n A' (by rw [hdet]; exact hA) x (fun j => ?_) k hk
    cases Nat.lt_or_ge j n with
    | inl hj =>
      refine Eq.trans ?_ (hx j hj)
      apply sum_ext (toSemi K); intro i
      show K.mul (x i) (cond (Nat.blt j n) (A i j) K.zero) = _; rw [LibDetAlt.blt_true hj]; rfl
    | inr hj =>
      show sum (toSemi K) (fun i => K.mul (x i) (cond (Nat.blt j n) (A i j) K.zero)) (rng n) = K.zero
      rw [LibDetAlt.blt_false hj]
      rw [sum_ext (toSemi K) _ (fun _ => K.mul K.zero K.zero) (fun i => by show K.mul (x i) K.zero = K.mul K.zero K.zero; lib_ring)]
      exact (sum_mul (toSemi K) K.zero (fun _ => K.zero) (rng n)).symm.trans (by show K.mul _ K.zero = K.zero; lib_ring)
  · obtain ⟨x, ⟨k, hk, hxk⟩, hx⟩ := ker K hK h10 inv hinv n A hA
    exact hxk (hI x hx k hk)

end LibDetKernel2
#print axioms LibDetKernel2.ker
#print axioms LibDetKernel2.det_ne_iff

#print axioms LibDetKernel2.find_nz
#print axioms LibDetKernel2.sg_sq
#print axioms LibDetKernel2.sg_ne
