/-
  lib/Det.lean — T46 shared library, cycle 113: n×n determinant (Laplace expansion along the first row).

  Commutative ring K, matrices LibMat.Mat (Nat → Nat → R):
    minor A j          matrix with row 0 and column j deleted
    det n A            det 0 = 1, det (n+1) A = Σ_{j ≤ n} (−1)^j A₀ⱼ det n (minor A j)
    det_ext            equal on the first n rows/columns ⇒ equal determinants
    det_lower          lower triangular (j > i ⇒ A i j = 0) ⇒ det = product of the diagonal
    det_ident          det I = 1
    det_row0_add, det_row0_smul   linear in the first row
    det_two            det 2 = DetChain.det2
  (General version of det2 in DetChain; linear algebra (priority c).)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Matrix
import lib.RingTac

namespace LibDet
open DetChain LibRing LibSum LibSemi LibMat LibLegSum

variable {R : Type} (K : CRing R)

def minor (A : (Nat → Nat → R)) (j : Nat) : (Nat → Nat → R) := fun i k => A (i + 1) (cond (Nat.blt k j) k (k + 1))

def sg (j : Nat) : R := LibRing.pw K (K.neg K.one) j

def det : Nat → (Nat → Nat → R) → R
  | 0, _ => K.one
  | n + 1, A => sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (det n (minor A j))) (rng (n + 1))

theorem det_ext : ∀ (n : Nat) (A B : (Nat → Nat → R)), (∀ i j, i < n → j < n → A i j = B i j) → det K n A = det K n B
  | 0, _, _, _ => rfl
  | n + 1, A, B, h => by
    show sum (toSemi K) _ (rng (n + 1)) = sum (toSemi K) _ (rng (n + 1))
    apply sum_ext_mem (toSemi K); intro j hj
    have hjn := LibBinom.mem_rng hj
    rw [h 0 j (Nat.succ_le_succ (Nat.zero_le n)) hjn,
      det_ext n (minor A j) (minor B j) (fun i k hi hk => by
        unfold minor
        apply h
        · exact Nat.succ_lt_succ hi
        · cases Nat.blt k j
          · exact Nat.succ_lt_succ hk
          · exact Nat.lt_succ_of_lt hk)]

/-- If the first row is (A₀₀, 0, …, 0), then det = A₀₀ · det(minor 0). -/
theorem det_row0_single (n : Nat) (A : (Nat → Nat → R)) (h : ∀ j, 0 < j → j < n + 1 → A 0 j = K.zero) :
    det K (n + 1) A = K.mul (A 0 0) (det K n (minor A 0)) := by
  show sum (toSemi K) _ (rng (n + 1)) = _
  rw [show rng (n + 1) = [0] ++ (rng n).map (fun i => 1 + i) by
    rw [show n + 1 = 1 + n by lib_nat]; exact rng_add 1 n]
  rw [sum_append, sum_map]
  rw [sum_ext_mem (toSemi K) _ (fun _ => (toSemi K).zero) (rng n) (fun i hi => by
    show K.mul (K.mul (sg K (1 + i)) (A 0 (1 + i))) (det K n (minor A (1 + i))) = K.zero
    rw [h (1 + i) (by rw [show 1 + i = i + 1 by lib_nat]; exact Nat.succ_le_succ (Nat.zero_le i))
      (by rw [show 1 + i = i + 1 by lib_nat]; exact Nat.succ_lt_succ (LibBinom.mem_rng hi))]
    show K.mul (K.mul (sg K (1 + i)) K.zero) (det K n (minor A (1 + i))) = K.zero
    lib_ring), sum_zero]
  show K.add (K.add (K.mul (K.mul K.one (A 0 0)) (det K n (minor A 0))) K.zero) K.zero = _
  lib_ring

/-- Identity matrix (same values as LibMat.ident). -/
def idM : Nat → Nat → R := fun i j => indK (toSemi K) (decide (i = j))

/-- Product of the diagonal Π_{i<n} A i i. -/
def diagProd (A : (Nat → Nat → R)) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (A 0 0) (diagProd (fun i k => A (i + 1) (k + 1)) n)

/-- **Determinant of a lower triangular matrix.** -/
theorem det_lower : ∀ (n : Nat) (A : (Nat → Nat → R)), (∀ i j, i < j → j < n → A i j = K.zero) → det K n A = diagProd K A n
  | 0, _, _ => rfl
  | n + 1, A, h => by
    rw [det_row0_single K n A (fun j hj hjn => h 0 j hj hjn)]
    show _ = K.mul (A 0 0) (diagProd K (fun i k => A (i + 1) (k + 1)) n)
    rw [det_ext K n (minor A 0) (fun i k => A (i + 1) (k + 1)) (fun i k _ _ => by
      show A (i + 1) (cond (Nat.blt k 0) k (k + 1)) = A (i + 1) (k + 1)
      rfl)]
    rw [det_lower n (fun i k => A (i + 1) (k + 1)) (fun i j hij hj => h (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj))]

theorem diagProd_ext : ∀ (n : Nat) (A B : (Nat → Nat → R)), (∀ i j, A i j = B i j) → diagProd K A n = diagProd K B n
  | 0, _, _, _ => rfl
  | n + 1, A, B, h => by
    show K.mul (A 0 0) (diagProd K (fun i k => A (i + 1) (k + 1)) n) = K.mul (B 0 0) (diagProd K (fun i k => B (i + 1) (k + 1)) n)
    rw [h 0 0, diagProd_ext n _ _ (fun i k => h (i + 1) (k + 1))]

theorem diagProd_ident : ∀ n, diagProd K (idM K) n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul (indK (toSemi K) (decide ((0 : Nat) = 0))) (diagProd K (fun i k => idM K (i + 1) (k + 1)) n) = K.one
    rw [diagProd_ext K n (fun i k => idM K (i + 1) (k + 1)) (idM K) (fun i k => by
      unfold idM
      rw [LibGS.decide_congr (p := i + 1 = k + 1) (q := i = k) Nat.succ.inj (fun e => by rw [e])]),
      diagProd_ident n]
    show K.mul K.one K.one = K.one; lib_ring

/-- **det I = 1.** -/
theorem det_ident (n : Nat) : det K n (idM K) = K.one := by
  rw [det_lower K n _ (fun i j hij _ => by
    unfold idM
    rw [decide_eq_false (fun e => Nat.lt_irrefl _ (e ▸ hij))]; rfl), diagProd_ident]

/-- Linear in the first row: for A, B, C differing only in the first row (C₀ = A₀ + B₀), det C = det A + det B. -/
theorem det_row0_add (n : Nat) (A B C : (Nat → Nat → R)) (hA : ∀ i j, 0 < i → A i j = C i j) (hB : ∀ i j, 0 < i → B i j = C i j)
    (h0 : ∀ j, C 0 j = K.add (A 0 j) (B 0 j)) : det K (n + 1) C = K.add (det K (n + 1) A) (det K (n + 1) B) := by
  show sum (toSemi K) _ (rng (n + 1)) = K.add (sum (toSemi K) _ (rng (n + 1))) (sum (toSemi K) _ (rng (n + 1)))
  show _ = (toSemi K).add _ _
  rw [← sum_add]
  apply sum_ext (toSemi K); intro j
  have ma : det K n (minor A j) = det K n (minor C j) :=
    det_ext K n _ _ (fun i k _ _ => hA (i + 1) _ (Nat.succ_le_succ (Nat.zero_le i)))
  have mb : det K n (minor B j) = det K n (minor C j) :=
    det_ext K n _ _ (fun i k _ _ => hB (i + 1) _ (Nat.succ_le_succ (Nat.zero_le i)))
  show K.mul (K.mul (sg K j) (C 0 j)) (det K n (minor C j))
    = K.add (K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j))) (K.mul (K.mul (sg K j) (B 0 j)) (det K n (minor B j)))
  rw [ma, mb, h0]; lib_ring

theorem det_row0_smul (n : Nat) (A C : (Nat → Nat → R)) (c : R) (hA : ∀ i j, 0 < i → A i j = C i j)
    (h0 : ∀ j, C 0 j = K.mul c (A 0 j)) : det K (n + 1) C = K.mul c (det K (n + 1) A) := by
  show sum (toSemi K) _ (rng (n + 1)) = K.mul c (sum (toSemi K) _ (rng (n + 1)))
  rw [show K.mul c (sum (toSemi K) _ (rng (n + 1))) = (toSemi K).mul c (sum (toSemi K) _ (rng (n + 1))) from rfl, mul_sum]
  apply sum_ext (toSemi K); intro j
  have ma : det K n (minor A j) = det K n (minor C j) :=
    det_ext K n _ _ (fun i k _ _ => hA (i + 1) _ (Nat.succ_le_succ (Nat.zero_le i)))
  show K.mul (K.mul (sg K j) (C 0 j)) (det K n (minor C j)) = K.mul c (K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j)))
  rw [ma, h0]; lib_ring

theorem det_one (A : Nat → Nat → R) : det K 1 A = A 0 0 := by
  show sum (toSemi K) _ (rng 1) = A 0 0
  rw [sum_rng_succ]
  show K.add K.zero (K.mul (K.mul K.one (A 0 0)) K.one) = A 0 0
  lib_ring

/-- **det 2 = ad − bc.** -/
theorem det_two (A : Nat → Nat → R) : det K 2 A = det2 K (A 0 0) (A 0 1) (A 1 0) (A 1 1) := by
  show sum (toSemi K) _ (rng 2) = _
  rw [sum_rng_succ, sum_rng_succ, det_one, det_one]
  show K.add (K.add K.zero (K.mul (K.mul K.one (A 0 0)) (A 1 1))) (K.mul (K.mul (K.mul K.one (K.neg K.one)) (A 0 1)) (A 1 0)) = _
  unfold det2; lib_ring

end LibDet

#print axioms LibDet.det_ext
#print axioms LibDet.det_lower
#print axioms LibDet.det_ident
#print axioms LibDet.det_row0_add
#print axioms LibDet.det_two

#print axioms LibDet.det_row0_single
#print axioms LibDet.diagProd_ext
#print axioms LibDet.diagProd_ident
#print axioms LibDet.det_row0_smul
#print axioms LibDet.det_one
