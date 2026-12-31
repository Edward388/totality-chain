/-
  lib/VandDet.lean — T46 shared library, cycle 284: Vandermonde determinant.

  Commutative ring without zero divisors, distinct points x_0, …, x_{n−1}:
    vand x i j = x_i^j
    pts x n    [x_1, …, x_n]
    vp x n     vp x (n+1) = (−1)^n Π_{i=1}^{n} (x_0 − x_i) · vp (x ∘ succ) n,  vp x 0 = 1     (= Π_{i<j} (x_j − x_i))
    vand_det   det n (vand x) = vp x n
    vand_ne    if 1 ≠ 0 then det n (vand x) ≠ 0                                              (cycle 288)
  Proof: with row 0 set to t^j, det is Σ_j c_j t^j (c_j independent of t); at t = x_i (i ≥ 1) two rows coincide (DetRowOp.det_eq_rows') so it is 0,
  hence c_n Π (t − x_i) by VandPrep.poly_roots, and the top coefficient c_n = (−1)^n det (vand (x ∘ succ)) by induction.
  Lean 4 core only, no axioms.
-/
import lib.VandPrep
import lib.DetDep

namespace LibVandDet
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPoly LibPolyFactor LibVandPrep LibDetAlt

variable {R : Type} (K : CRing R)

def vand (x : Nat → R) : Nat → Nat → R := fun i j => pw K (x i) j

def pts (x : Nat → R) : Nat → List R
  | 0 => []
  | n + 1 => x 1 :: pts (fun i => x (i + 1)) n

theorem len_pts : ∀ (x : Nat → R) (n : Nat), (pts x n).length = n
  | _, 0 => rfl
  | x, n + 1 => by show (pts (fun i => x (i + 1)) n).length + 1 = n + 1; rw [len_pts _ n]

theorem mem_pts : ∀ (x : Nat → R) (n : Nat) (y : R), y ∈ pts x n → ∃ i, i < n ∧ y = x (i + 1)
  | _, 0, _, h => nomatch h
  | x, n + 1, y, h => by
    cases h with
    | head => exact ⟨0, Nat.zero_lt_succ n, rfl⟩
    | tail _ h' =>
      obtain ⟨i, hi, e⟩ := mem_pts (fun i => x (i + 1)) n y h'
      exact ⟨i + 1, Nat.succ_lt_succ hi, e⟩

theorem dist_pts : ∀ (x : Nat → R) (n : Nat), (∀ i j, i < n + 1 → j < n + 1 → i ≠ j → x i ≠ x j) → Dist (pts x n)
  | _, 0, _ => trivial
  | x, n + 1, h => by
    refine ⟨fun b hb e => ?_, dist_pts (fun i => x (i + 1)) n (fun i j hi hj hij => h (i + 1) (j + 1)
      (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (fun e => hij (Nat.succ.inj e)))⟩
    obtain ⟨i, hi, eb⟩ := mem_pts (fun i => x (i + 1)) n b hb
    exact h 1 (i + 2) (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (Nat.succ_lt_succ (Nat.succ_lt_succ hi))
      (fun e' => by have e2 : 0 = i + 1 := Nat.succ.inj e'; exact Nat.noConfusion e2) (e.symm.trans eb)

def vp : (Nat → R) → Nat → R
  | _, 0 => K.one
  | x, n + 1 => K.mul (K.mul (sg K n) (prodX K (x 0) (pts x n))) (vp (fun i => x (i + 1)) n)

/-- Points with only row 0 replaced by t. -/
def xt (x : Nat → R) (t : R) : Nat → R := fun i => Nat.casesOn i t (fun i' => x (i' + 1))

/-- **Vandermonde determinant.** -/
theorem vand_det (hK : NoZD K) : ∀ (n : Nat) (x : Nat → R), (∀ i j, i < n → j < n → i ≠ j → x i ≠ x j) →
    det K n (vand K x) = vp K x n
  | 0, _, _ => rfl
  | n + 1, x, hx => by
    let c : Nat → R := fun j => K.mul (sg K j) (det K n (minor (vand K x) j))
    -- det as a polynomial in t
    have hP : ∀ t, det K (n + 1) (vand K (xt x t)) = ev K (cl c (n + 1)) t := by
      intro t
      rw [ev_cl]
      show sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (pw K t j)) (det K n (minor (vand K (xt x t)) j))) (rng (n + 1)) = _
      apply sum_ext (toSemi K); intro j
      rw [det_ext K n (minor (vand K (xt x t)) j) (minor (vand K x) j) (fun i k _ _ => rfl)]
      show _ = K.mul (K.mul (sg K j) (det K n (minor (vand K x) j))) (pw K t j); lib_ring
    have hroot : ∀ y, y ∈ pts x n → ev K (cl c (n + 1)) y = K.zero := by
      intro y hy
      obtain ⟨i, hi, ey⟩ := mem_pts x n y hy
      rw [← hP]
      exact LibDetRowOp.det_eq_rows' K (n + 1) _ 0 (i + 1) (fun e => Nat.noConfusion e) (Nat.zero_lt_succ n)
        (Nat.succ_lt_succ hi) (fun j => by rw [ey]; rfl)
    have hdist : Dist (pts x n) := dist_pts x n hx
    have hfac := poly_roots K hK c (pts x n) hdist (by rw [len_pts]; exact hroot) (x 0)
    rw [len_pts] at hfac
    have e0 : det K (n + 1) (vand K x) = det K (n + 1) (vand K (xt x (x 0))) :=
      det_ext K (n + 1) _ _ (fun i j _ _ => by cases i <;> rfl)
    rw [e0, hP, hfac]
    have htop : det K n (minor (vand K x) n) = vp K (fun i => x (i + 1)) n := by
      rw [det_ext K n (minor (vand K x) n) (vand K (fun i => x (i + 1))) (fun i k _ hk => by
        show pw K (x (i + 1)) (colMap n k) = pw K (x (i + 1)) k
        rw [colMap_lt hk])]
      exact vand_det hK n (fun i => x (i + 1)) (fun i j hi hj hij => hx (i + 1) (j + 1) (Nat.succ_lt_succ hi)
        (Nat.succ_lt_succ hj) (fun e => hij (Nat.succ.inj e)))
    show K.mul (K.mul (sg K n) (det K n (minor (vand K x) n))) (prodX K (x 0) (pts x n)) = K.mul (K.mul (sg K n) (prodX K (x 0) (pts x n))) (vp K (fun i => x (i + 1)) n)
    rw [htop]; lib_ring

theorem sg_ne (h10 : K.one ≠ K.zero) (n : Nat) : sg K n ≠ K.zero := fun e => by
  apply h10
  have := LibDisc.neg_one_sq' K n
  unfold sg at e; rw [e] at this; rw [← this]; lib_ring

theorem not_mem_pts (x : Nat → R) (n : Nat) (hx : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → x i ≠ x j) :
    ∀ y, y ∈ pts x n → y ≠ x 0 := by
  intro y hy e
  obtain ⟨i, hi, ey⟩ := mem_pts x n y hy
  exact hx 0 (i + 1) (Nat.zero_lt_succ n) (Nat.succ_lt_succ hi) (fun e' => Nat.noConfusion e') (by rw [← e, ey])

theorem vp_ne (hK : NoZD K) (h10 : K.one ≠ K.zero) : ∀ (n : Nat) (x : Nat → R),
    (∀ i j, i < n → j < n → i ≠ j → x i ≠ x j) → vp K x n ≠ K.zero
  | 0, _, _ => h10
  | n + 1, x, hx =>
    LibDisc.mul_ne K hK (LibDisc.mul_ne K hK (sg_ne K h10 n)
      (LibDisc.prodX_ne K hK h10 (x 0) (pts x n) (not_mem_pts x n hx)))
      (vp_ne hK h10 n (fun i => x (i + 1)) (fun i j hi hj hij => hx (i + 1) (j + 1) (Nat.succ_lt_succ hi)
        (Nat.succ_lt_succ hj) (fun e => hij (Nat.succ.inj e))))

/-- **The Vandermonde determinant of distinct points is nonzero.** -/
theorem vand_ne (hK : NoZD K) (h10 : K.one ≠ K.zero) (n : Nat) (x : Nat → R)
    (hx : ∀ i j, i < n → j < n → i ≠ j → x i ≠ x j) : det K n (vand K x) ≠ K.zero := by
  rw [vand_det K hK n x hx]; exact vp_ne K hK h10 n x hx

end LibVandDet

#print axioms LibVandDet.dist_pts
#print axioms LibVandDet.vand_det
#print axioms LibVandDet.vp_ne
#print axioms LibVandDet.vand_ne

#print axioms LibVandDet.len_pts
#print axioms LibVandDet.mem_pts
#print axioms LibVandDet.sg_ne
#print axioms LibVandDet.not_mem_pts
