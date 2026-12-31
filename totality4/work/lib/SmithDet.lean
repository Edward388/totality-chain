/-
  lib/SmithDet.lean — T46 shared library (determinants through Smith-form certificates):
    det_mul3        P = U·(D·V) on n × n  ⇒  det P = det U · (det D · det V)
    smith_det       U·(P·V) = D, D lower triangular  ⇒  det U · (det P · det V) = Π_i D_ii
    diag_ne_zero    no zero divisors, all D_ii ≠ 0  ⇒  Π_i D_ii ≠ 0
    int_unit        a · b = 1 in ℤ  ⇒  a = 1 ∨ a = −1
    det_unimod      A·B = I over ℤ  ⇒  det A = ±1
    smith_det_int   U, V invertible over ℤ, U·(P·V) = D lower triangular  ⇒  det P = ±Π D_ii
    smith_ne_zero   … and all D_ii ≠ 0  ⇒  det P ≠ 0
    diag_unit       all D_ii = ±1  ⇒  Π D_ii = ±1;   smith_unit  ⇒  det P = ±1
  (A dual basis F_i · W_j = δ_ij of a Smith certificate gives such U, V; a perfect pairing is det P = ±1.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DetScale
import lib.IntRing

namespace LibSmithDet
open DetChain LibRing LibSum LibSemi LibMat LibDet LibDetMul LibDetScale LibInt

section General
variable {R : Type} (K : CRing R)

/-- **det of a triple product.** -/
theorem det_mul3 (n : Nat) (U D V P : Nat → Nat → R)
    (h : ∀ i k, i < n → k < n → P i k = mmul (toSemi K) n U (mmul (toSemi K) n D V) i k) :
    det K n P = K.mul (det K n U) (K.mul (det K n D) (det K n V)) := by
  exact (det_ext K n P _ h).trans ((det_mul K n U _).trans (congrArg (K.mul (det K n U)) (det_mul K n D V)))

/-- **Smith certificate: U·(P·V) = D with D lower triangular ⇒ det U · (det P · det V) = Π D_ii.** -/
theorem smith_det (n : Nat) (U P V D : Nat → Nat → R)
    (h : ∀ i k, i < n → k < n → mmul (toSemi K) n U (mmul (toSemi K) n P V) i k = D i k)
    (hD : ∀ i j, i < j → j < n → D i j = K.zero) :
    K.mul (det K n U) (K.mul (det K n P) (det K n V)) = diagProd K D n := by
  rw [← det_lower K n D hD, ← det_mul3 K n U P V D (fun i k hi hk => (h i k hi hk).symm)]

theorem diag_ne_zero (hz : NoZD K) (h10 : K.one ≠ K.zero) : ∀ (n : Nat) (D : Nat → Nat → R),
    (∀ i, i < n → D i i ≠ K.zero) → diagProd K D n ≠ K.zero
  | 0, _, _ => h10
  | n + 1, D, hd => by
    intro e
    have hd' : ∀ i, i < n → D (i + 1) (i + 1) ≠ K.zero := fun i hi => hd (i + 1) (Nat.succ_lt_succ hi)
    have ih := diag_ne_zero hz h10 n (fun i k => D (i + 1) (k + 1)) hd'
    cases hz _ _ e with
    | inl h0 => exact hd 0 (Nat.succ_pos n) h0
    | inr h1 => exact ih h1

end General

/-! ### Integers -/

theorem nat_mul_one : ∀ m k : Nat, m * k = 1 → m = 1
  | 0, k, h => by rw [Nat.zero_mul] at h; exact Nat.noConfusion h
  | 1, _, _ => rfl
  | m + 2, 0, h => by rw [Nat.mul_zero] at h; exact Nat.noConfusion h
  | m + 2, k + 1, h => by
    rw [show (m + 2) * (k + 1) = (m * k + m + 2 * k + 1) + 1 by lib_nat] at h
    exact absurd (Nat.succ.inj h) (fun e => Nat.noConfusion e)

theorem negOfNat_ne_one : ∀ m : Nat, Int.negOfNat m ≠ 1
  | 0, h => Int.noConfusion h (fun e => Nat.noConfusion e)
  | _ + 1, h => Int.noConfusion h

/-- **Units of ℤ.** -/
theorem int_unit (a b : Int) (h : a * b = 1) : a = 1 ∨ a = -1 := by
  cases a with
  | ofNat m => cases b with
    | ofNat k =>
      have h' : m * k = 1 := Int.ofNat.inj h
      exact Or.inl (congrArg Int.ofNat (nat_mul_one m k h'))
    | negSucc k => exact (negOfNat_ne_one _ h).elim
  | negSucc m => cases b with
    | ofNat k => exact (negOfNat_ne_one _ h).elim
    | negSucc k =>
      have h' : (m + 1) * (k + 1) = 1 := Int.ofNat.inj h
      have e : m + 1 = 1 := nat_mul_one _ _ h'
      have e0 : m = 0 := Nat.succ.inj e
      rw [e0]; exact Or.inr rfl

/-- **A·B = I over ℤ ⇒ det A = ±1.** -/
theorem det_unimod (n : Nat) (A B : Nat → Nat → Int)
    (h : ∀ i k, i < n → k < n → mmul (toSemi intR) n A B i k = idM intR i k) :
    det intR n A = 1 ∨ det intR n A = -1 :=
  int_unit _ _ (det_inv intR n A B h)

theorem sign_cancel (u v p d : Int) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) (h : u * (p * v) = d) :
    p = d ∨ p = -d := by
  cases hu with
  | inl e1 => cases hv with
    | inl e2 => rw [e1, e2] at h; exact Or.inl (by rw [← h]; lib_int)
    | inr e2 => rw [e1, e2] at h; exact Or.inr (by rw [← h]; lib_int)
  | inr e1 => cases hv with
    | inl e2 => rw [e1, e2] at h; exact Or.inr (by rw [← h]; lib_int)
    | inr e2 => rw [e1, e2] at h; exact Or.inl (by rw [← h]; lib_int)

/-- **Smith certificate over ℤ: unimodular U, V with U·(P·V) = D lower triangular ⇒ det P = ±Π D_ii.** -/
theorem smith_det_int (n : Nat) (U U' P V V' D : Nat → Nat → Int)
    (hU : ∀ i k, i < n → k < n → mmul (toSemi intR) n U U' i k = idM intR i k)
    (hV : ∀ i k, i < n → k < n → mmul (toSemi intR) n V V' i k = idM intR i k)
    (h : ∀ i k, i < n → k < n → mmul (toSemi intR) n U (mmul (toSemi intR) n P V) i k = D i k)
    (hD : ∀ i j, i < j → j < n → D i j = 0) :
    det intR n P = diagProd intR D n ∨ det intR n P = -diagProd intR D n :=
  sign_cancel _ _ _ _ (det_unimod n U U' hU) (det_unimod n V V' hV) (smith_det intR n U P V D h hD)

theorem neg_ne_zero_int {x : Int} (h : x ≠ 0) : -x ≠ 0 := fun e => h (by
  have : x = -(-x) := by lib_int
  rw [this, e]; rfl)

theorem one_ne_zero_int : (1 : Int) ≠ 0 := fun e => Int.noConfusion e (fun e => Nat.noConfusion e)

/-- **Smith certificate with nonzero diagonal ⇒ det P ≠ 0.** -/
theorem smith_ne_zero (n : Nat) (U U' P V V' D : Nat → Nat → Int)
    (hU : ∀ i k, i < n → k < n → mmul (toSemi intR) n U U' i k = idM intR i k)
    (hV : ∀ i k, i < n → k < n → mmul (toSemi intR) n V V' i k = idM intR i k)
    (h : ∀ i k, i < n → k < n → mmul (toSemi intR) n U (mmul (toSemi intR) n P V) i k = D i k)
    (hD : ∀ i j, i < j → j < n → D i j = 0) (hd : ∀ i, i < n → D i i ≠ 0) :
    det intR n P ≠ 0 := by
  have hne := diag_ne_zero intR int_noZD one_ne_zero_int n D hd
  cases smith_det_int n U U' P V V' D hU hV h hD with
  | inl e => rw [e]; exact hne
  | inr e => rw [e]; exact neg_ne_zero_int hne

theorem pm_mul (a b : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  cases ha with
  | inl e1 => cases hb with
    | inl e2 => rw [e1, e2]; exact Or.inl rfl
    | inr e2 => rw [e1, e2]; exact Or.inr rfl
  | inr e1 => cases hb with
    | inl e2 => rw [e1, e2]; exact Or.inr rfl
    | inr e2 => rw [e1, e2]; exact Or.inl rfl

/-- **Diagonal of units ⇒ product ±1.** -/
theorem diag_unit : ∀ (n : Nat) (D : Nat → Nat → Int), (∀ i, i < n → D i i = 1 ∨ D i i = -1) →
    diagProd intR D n = 1 ∨ diagProd intR D n = -1
  | 0, _, _ => Or.inl rfl
  | n + 1, D, hd =>
    pm_mul (D 0 0) _ (hd 0 (Nat.succ_pos n))
      (diag_unit n (fun i k => D (i + 1) (k + 1)) (fun i hi => hd (i + 1) (Nat.succ_lt_succ hi)))

/-- **Perfect pairing: a Smith certificate with unit diagonal ⇒ det P = ±1.** -/
theorem smith_unit (n : Nat) (U U' P V V' D : Nat → Nat → Int)
    (hU : ∀ i k, i < n → k < n → mmul (toSemi intR) n U U' i k = idM intR i k)
    (hV : ∀ i k, i < n → k < n → mmul (toSemi intR) n V V' i k = idM intR i k)
    (h : ∀ i k, i < n → k < n → mmul (toSemi intR) n U (mmul (toSemi intR) n P V) i k = D i k)
    (hD : ∀ i j, i < j → j < n → D i j = 0) (hd : ∀ i, i < n → D i i = 1 ∨ D i i = -1) :
    det intR n P = 1 ∨ det intR n P = -1 := by
  cases smith_det_int n U U' P V V' D hU hV h hD with
  | inl e => rw [e]; exact diag_unit n D hd
  | inr e =>
    rw [e]
    cases diag_unit n D hd with
    | inl e1 => rw [e1]; exact Or.inr rfl
    | inr e1 => rw [e1]; exact Or.inl rfl

end LibSmithDet

#print axioms LibSmithDet.det_mul3
#print axioms LibSmithDet.smith_det
#print axioms LibSmithDet.diag_ne_zero
#print axioms LibSmithDet.int_unit
#print axioms LibSmithDet.det_unimod
#print axioms LibSmithDet.smith_det_int
#print axioms LibSmithDet.smith_ne_zero
#print axioms LibSmithDet.diag_unit
#print axioms LibSmithDet.smith_unit

#print axioms LibSmithDet.nat_mul_one
#print axioms LibSmithDet.negOfNat_ne_one
#print axioms LibSmithDet.sign_cancel
#print axioms LibSmithDet.neg_ne_zero_int
#print axioms LibSmithDet.one_ne_zero_int
#print axioms LibSmithDet.pm_mul
