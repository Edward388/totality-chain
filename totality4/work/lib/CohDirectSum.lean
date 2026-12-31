/-
  lib/CohDirectSum.lean — T46 shared library: cohomology of a direct sum of cochain complexes is componentwise.
    vcat n x y          (x_0, …, x_(n−1), y_0, y_1, …)
    blk m n A B         block diagonal matrix diag(A, B) with A of size m × n
    vcat_lo, vcat_hi    vcat n x y i = x i (i < n),  vcat n x y (n + j) = y j
    mvec_blk            diag(A, B)·(x ⊕ y) = Ax ⊕ By
    cocyc_cat, cocyc_split   x ⊕ y is a cocycle of diag(d1, e1) ↔ x and y are cocycles
    cobd_cat, cobd_split     x ⊕ y is a coboundary of diag(d0, e0) ↔ x and y are coboundaries
    coh_cat, coh_split       x ⊕ y ≡ x' ⊕ y' ↔ x ≡ x' and y ≡ y'
  Index arithmetic by hand (Nat.add_sub_cancel_left and friends are avoided).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap

namespace LibCohDirectSum
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap

variable {R : Type} (K : CRing R)

theorem blt_t (t s : Nat) (h : t < s) : Nat.blt t s = true := Nat.ble_eq_true_of_le h
theorem blt_f (t s : Nat) (h : ¬ t < s) : Nat.blt t s = false := by
  cases e : Nat.blt t s with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true e) h

theorem add_sub_self : ∀ n m : Nat, n + m - n = m
  | 0, m => by rw [Nat.zero_add]; rfl
  | n + 1, m => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact add_sub_self n m

theorem not_lt_add (n j : Nat) : ¬ n + j < n := fun h => Nat.not_succ_le_self n (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right n j)) h)

theorem sub_add_c : ∀ n p : Nat, n ≤ p → n + (p - n) = p
  | 0, p, _ => by rw [Nat.zero_add]; rfl
  | n + 1, 0, h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, p + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_add]
    exact congrArg Nat.succ (sub_add_c n p (Nat.le_of_succ_le_succ h))

theorem lt_sub (m : Nat) : ∀ n p : Nat, ¬ p < n → p < n + m → p - n < m
  | 0, p, _, h => by rw [Nat.zero_add] at h; exact h
  | n + 1, 0, h, _ => absurd (Nat.succ_pos n) h
  | n + 1, p + 1, h, hp => by
    rw [Nat.succ_sub_succ]
    rw [Nat.succ_add] at hp
    exact lt_sub m n p (fun q => h (Nat.succ_lt_succ q)) (Nat.lt_of_succ_lt_succ hp)

theorem le_of_not_lt' (n p : Nat) (h : ¬ p < n) : n ≤ p := by
  cases Nat.decLe n p with
  | isTrue e => exact e
  | isFalse e => exact absurd (Nat.lt_of_succ_le (Nat.succ_le_of_lt (Nat.gt_of_not_le e))) h

def vcat (n : Nat) (x y : Nat → R) : Nat → R := fun i => cond (Nat.blt i n) (x i) (y (i - n))

def blk (m n : Nat) (A B : Nat → Nat → R) : Nat → Nat → R := fun i j =>
  cond (Nat.blt i m) (cond (Nat.blt j n) (A i j) K.zero) (cond (Nat.blt j n) K.zero (B (i - m) (j - n)))

theorem vcat_lo (n : Nat) (x y : Nat → R) (i : Nat) (h : i < n) : vcat n x y i = x i := by
  show cond (Nat.blt i n) (x i) (y (i - n)) = x i
  rw [blt_t i n h]; rfl

theorem vcat_hi (n : Nat) (x y : Nat → R) (j : Nat) : vcat n x y (n + j) = y j := by
  show cond (Nat.blt (n + j) n) (x (n + j)) (y (n + j - n)) = y j
  rw [blt_f _ _ (not_lt_add n j), add_sub_self]; rfl

/-- **diag(A, B)(x ⊕ y) = Ax ⊕ By.** -/
theorem mvec_blk (m n n' : Nat) (A B : Nat → Nat → R) (x y : Nat → R) (i : Nat) :
    mvec (toSemi K) (n + n') (blk K m n A B) (vcat n x y) i
      = vcat m (mvec (toSemi K) n A x) (mvec (toSemi K) n' B y) i := by
  show sum (toSemi K) (fun j => K.mul (blk K m n A B i j) (vcat n x y j)) (rng (n + n')) = _
  rw [sum_rng_add]
  rw [sum_ext_mem (toSemi K) (fun j => K.mul (blk K m n A B i j) (vcat n x y j))
      (fun j => K.mul (cond (Nat.blt i m) (A i j) K.zero) (x j)) (rng n) (fun j hj => by
        have hj' := LibBinom.mem_rng hj
        show K.mul (cond (Nat.blt i m) (cond (Nat.blt j n) (A i j) K.zero) (cond (Nat.blt j n) K.zero (B (i - m) (j - n))))
          (vcat n x y j) = _
        rw [blt_t j n hj', vcat_lo n x y j hj']
        cases Nat.blt i m <;> rfl)]
  rw [sum_ext (toSemi K) (fun j => K.mul (blk K m n A B i (n + j)) (vcat n x y (n + j)))
      (fun j => K.mul (cond (Nat.blt i m) K.zero (B (i - m) j)) (y j)) (fun j => by
        show K.mul (cond (Nat.blt i m) (cond (Nat.blt (n + j) n) (A i (n + j)) K.zero)
          (cond (Nat.blt (n + j) n) K.zero (B (i - m) (n + j - n)))) (vcat n x y (n + j)) = _
        rw [blt_f _ _ (not_lt_add n j), add_sub_self, vcat_hi]
        cases Nat.blt i m <;> rfl)]
  show _ = cond (Nat.blt i m) (mvec (toSemi K) n A x i) (mvec (toSemi K) n' B y (i - m))
  cases Nat.blt i m with
  | true =>
    show K.add (sum (toSemi K) (fun j => K.mul (A i j) (x j)) (rng n)) (sum (toSemi K) (fun j => K.mul K.zero (y j)) (rng n'))
      = sum (toSemi K) (fun j => K.mul (A i j) (x j)) (rng n)
    have z0 : sum (toSemi K) (fun _ => K.zero) (rng n') = K.zero := sum_zero (toSemi K) _
    rw [sum_ext (toSemi K) (fun j => K.mul K.zero (y j)) (fun _ => K.zero) (fun j => by lib_ring), z0]
    lib_ring
  | false =>
    show K.add (sum (toSemi K) (fun j => K.mul K.zero (x j)) (rng n)) (sum (toSemi K) (fun j => K.mul (B (i - m) j) (y j)) (rng n'))
      = sum (toSemi K) (fun j => K.mul (B (i - m) j) (y j)) (rng n')
    have z0 : sum (toSemi K) (fun _ => K.zero) (rng n) = K.zero := sum_zero (toSemi K) _
    rw [sum_ext (toSemi K) (fun j => K.mul K.zero (x j)) (fun _ => K.zero) (fun j => by lib_ring), z0]
    lib_ring

/-- A property on [0, n + n') of a concatenation, from its two halves. -/
theorem cat_cases (n n' : Nat) (x y : Nat → R) (P : R → Prop)
    (hx : ∀ i, i < n → P (x i)) (hy : ∀ j, j < n' → P (y j)) (i : Nat) (hi : i < n + n') : P (vcat n x y i) := by
  cases Nat.decLt i n with
  | isTrue h => rw [vcat_lo n x y i h]; exact hx i h
  | isFalse h =>
    have e : vcat n x y i = y (i - n) := by
      show cond (Nat.blt i n) (x i) (y (i - n)) = y (i - n); rw [blt_f i n h]; rfl
    rw [e]; exact hy _ (lt_sub n' n i h hi)

theorem cat_eq (n n' : Nat) (x y x' y' : Nat → R) (hx : ∀ i, i < n → x i = x' i) (hy : ∀ j, j < n' → y j = y' j)
    (i : Nat) (hi : i < n + n') : vcat n x y i = vcat n x' y' i := by
  cases Nat.decLt i n with
  | isTrue h => rw [vcat_lo n x y i h, vcat_lo n x' y' i h]; exact hx i h
  | isFalse h =>
    show cond (Nat.blt i n) (x i) (y (i - n)) = cond (Nat.blt i n) (x' i) (y' (i - n))
    rw [blt_f i n h]; exact hy _ (lt_sub n' n i h hi)

theorem vcat_sub (n : Nat) (x y x' y' : Nat → R) (i : Nat) :
    vadd K (vcat n x y) (vneg K (vcat n x' y')) i = vcat n (vadd K x (vneg K x')) (vadd K y (vneg K y')) i := by
  show K.add (cond (Nat.blt i n) (x i) (y (i - n))) (K.neg (cond (Nat.blt i n) (x' i) (y' (i - n))))
    = cond (Nat.blt i n) (K.add (x i) (K.neg (x' i))) (K.add (y (i - n)) (K.neg (y' (i - n))))
  cases Nat.blt i n <;> rfl

section DS
variable (mA nA pA mB nB pB : Nat) (d0 d1 e0 e1 : Nat → Nat → R)

/-- **Cocycles of the sum from cocycles of the parts.** -/
theorem cocyc_cat (x y : Nat → R) (hx : Cocyc K mA nA d1 x) (hy : Cocyc K mB nB e1 y) :
    Cocyc K (mA + mB) (nA + nB) (blk K mA nA d1 e1) (vcat nA x y) := fun i hi => by
  rw [mvec_blk]
  exact cat_cases mA mB _ _ (fun r => r = K.zero) hx hy i hi

/-- **Cocycles of the parts from a cocycle of the sum.** -/
theorem cocyc_split (x y : Nat → R) (h : Cocyc K (mA + mB) (nA + nB) (blk K mA nA d1 e1) (vcat nA x y)) :
    Cocyc K mA nA d1 x ∧ Cocyc K mB nB e1 y :=
  ⟨fun i hi => by
    have t := h i (Nat.lt_of_lt_of_le hi (Nat.le_add_right mA mB))
    rw [mvec_blk, vcat_lo _ _ _ i hi] at t; exact t,
   fun j hj => by
    have t := h (mA + j) (Nat.add_lt_add_left hj mA)
    rw [mvec_blk, vcat_hi] at t; exact t⟩

/-- **Coboundaries of the sum from coboundaries of the parts.** -/
theorem cobd_cat (x y : Nat → R) (hx : Cobd K nA pA d0 x) (hy : Cobd K nB pB e0 y) :
    Cobd K (nA + nB) (pA + pB) (blk K nA pA d0 e0) (vcat nA x y) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  exact ⟨vcat pA u v, fun i hi => (mvec_blk K nA pA pB d0 e0 u v i).trans (cat_eq nA nB _ _ _ _ hu hv i hi)⟩

/-- **Coboundaries of the parts from a coboundary of the sum.** -/
theorem cobd_split (x y : Nat → R) (h : Cobd K (nA + nB) (pA + pB) (blk K nA pA d0 e0) (vcat nA x y)) :
    Cobd K nA pA d0 x ∧ Cobd K nB pB e0 y := by
  obtain ⟨z, hz⟩ := h
  have hz2 : VEq (pA + pB) z (vcat pA z (fun j => z (pA + j))) := fun j hj => by
    cases Nat.decLt j pA with
    | isTrue h => exact (vcat_lo pA z _ j h).symm
    | isFalse h =>
      show z j = cond (Nat.blt j pA) (z j) (z (pA + (j - pA)))
      rw [blt_f j pA h, sub_add_c pA j (le_of_not_lt' pA j h)]; rfl
  have e : ∀ i, mvec (toSemi K) (pA + pB) (blk K nA pA d0 e0) z i
      = vcat nA (mvec (toSemi K) pA d0 z) (mvec (toSemi K) pB e0 (fun j => z (pA + j))) i :=
    fun i => (mvec_congr K (pA + pB) _ _ _ hz2 i).trans (mvec_blk K nA pA pB d0 e0 _ _ i)
  refine ⟨⟨z, fun i hi => ?_⟩, ⟨fun j => z (pA + j), fun j hj => ?_⟩⟩
  · have t := hz i (Nat.lt_of_lt_of_le hi (Nat.le_add_right nA nB))
    rw [e, vcat_lo _ _ _ i hi, vcat_lo _ _ _ i hi] at t; exact t
  · have t := hz (nA + j) (Nat.add_lt_add_left hj nA)
    rw [e, vcat_hi, vcat_hi] at t; exact t

/-- **Cohomologous sums from cohomologous parts.** -/
theorem coh_cat (x y x' y' : Nat → R) (hx : CohEq K nA pA d0 x x') (hy : CohEq K nB pB e0 y y') :
    CohEq K (nA + nB) (pA + pB) (blk K nA pA d0 e0) (vcat nA x y) (vcat nA x' y') :=
  (cobd_sub K (nA + nB) (pA + pB) _).congr _ _ (fun i _ => (vcat_sub K nA x y x' y' i).symm)
    (cobd_cat K nA pA nB pB d0 e0 _ _ hx hy)

/-- **Cohomologous parts from cohomologous sums.** -/
theorem coh_split (x y x' y' : Nat → R)
    (h : CohEq K (nA + nB) (pA + pB) (blk K nA pA d0 e0) (vcat nA x y) (vcat nA x' y')) :
    CohEq K nA pA d0 x x' ∧ CohEq K nB pB e0 y y' :=
  cobd_split K nA pA nB pB d0 e0 _ _
    ((cobd_sub K (nA + nB) (pA + pB) _).congr _ _ (fun i _ => vcat_sub K nA x y x' y' i) h)

end DS

end LibCohDirectSum

#print axioms LibCohDirectSum.mvec_blk
#print axioms LibCohDirectSum.cocyc_cat
#print axioms LibCohDirectSum.cocyc_split
#print axioms LibCohDirectSum.cobd_cat
#print axioms LibCohDirectSum.cobd_split
#print axioms LibCohDirectSum.coh_cat
#print axioms LibCohDirectSum.coh_split

#print axioms LibCohDirectSum.blt_t
#print axioms LibCohDirectSum.blt_f
#print axioms LibCohDirectSum.add_sub_self
#print axioms LibCohDirectSum.not_lt_add
#print axioms LibCohDirectSum.sub_add_c
#print axioms LibCohDirectSum.lt_sub
#print axioms LibCohDirectSum.le_of_not_lt'
#print axioms LibCohDirectSum.vcat_lo
#print axioms LibCohDirectSum.vcat_hi
#print axioms LibCohDirectSum.cat_cases
#print axioms LibCohDirectSum.cat_eq
#print axioms LibCohDirectSum.vcat_sub
