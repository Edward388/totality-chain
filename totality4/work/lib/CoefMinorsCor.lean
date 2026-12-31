/-
  lib/CoefMinorsCor.lean — T46 shared library, cycle 704 (G571–G573): corollaries of the principal-minor form (any k).

    c_tp_all    c_k(Mᵀ) = c_k(M)
    det_sc      det_m(λA) = λ^m det_m A
    c_sc_all    c_k(λM) = λ^k c_k(M)
    SG_full     SG n n F = F (all true)
    c_top       c_n(M) = det M
  Lean 4 core only, no axioms.
-/
import lib.CoefMinors
import lib.ScaleTp

namespace LibCoefMinorsCor
open DetChain LibRing LibSum LibDet LibRowSubsets LibPrincMinor LibDegSubsets LibCoefMinors

variable {R : Type} (K : CRing R)

/-- **Any k: c_k(Mᵀ) = c_k(M).** -/
theorem c_tp_all (k n : Nat) (M : Nat → Nat → R) : LibCharPolyC.c K k n (LibScaleTp.tp M) = LibCharPolyC.c K k n M := by
  rw [c_minors, c_minors]
  apply SG_congr; intro f
  unfold PM
  exact LibUnitRow.det_tp K _ (fun i j => M (nthD (selL n f) i) (nthD (selL n f) j))

theorem det_sc (l : R) : ∀ (m : Nat) (A : Nat → Nat → R), det K m (LibScaleTp.sc K l A) = K.mul (pw K l m) (det K m A)
  | 0, _ => by show K.one = K.mul K.one K.one; lib_ring
  | m + 1, A => by
    show sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (K.mul l (A 0 j))) (det K m (LibScaleTp.sc K l (minor A j)))) (rng (m + 1))
      = K.mul (K.mul (pw K l m) l) (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (det K m (minor A j))) (rng (m + 1)))
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro j
    rw [det_sc l m (minor A j)]
    show _ = K.mul (K.mul (pw K l m) l) (K.mul (K.mul (sg K j) (A 0 j)) (det K m (minor A j)))
    generalize pw K l m = p; generalize sg K j = t; generalize A 0 j = a; generalize det K m (minor A j) = d; lib_ring

/-- **Any k: c_k(λM) = λ^k c_k(M).** -/
theorem c_sc_all (k n : Nat) (l : R) (M : Nat → Nat → R) :
    LibCharPolyC.c K k n (LibScaleTp.sc K l M) = K.mul (pw K l k) (LibCharPolyC.c K k n M) := by
  rw [c_minors, c_minors, ← SG_mul]
  apply SG_congr_cnt; intro f hf
  unfold PM; rw [hf]
  exact det_sc K l k _

theorem SG_over : ∀ (n k : Nat) (F : (Nat → Bool) → R), n < k → SG K n k F = K.zero
  | 0, 0, _, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _, _ => rfl
  | _ + 1, 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, F, h => by
    show K.add (SG K n (k + 1) _) (SG K n k _) = K.zero
    rw [SG_over n (k + 1) _ (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self k)), SG_over n k _ (Nat.lt_of_succ_lt_succ h)]
    lib_ring

theorem SG_full : ∀ (n : Nat) (F : (Nat → Bool) → R), (∀ f g, (∀ i, i < n → f i = g i) → F f = F g) → SG K n n F = F (fun _ => true)
  | 0, F, hF => hF _ _ (fun _ h => absurd h (Nat.not_lt_zero _))
  | n + 1, F, hF => by
    show K.add (SG K n (n + 1) _) (SG K n n _) = _
    rw [SG_over K n (n + 1) _ (Nat.lt_succ_self n)]
    rw [SG_full n (fun g => F (cons true g)) (fun f g h => hF _ _ (fun i hi => by
      cases i with
      | zero => rfl
      | succ i => exact h i (Nat.lt_of_succ_lt_succ hi)))]
    have : F (cons true (fun _ => true)) = F (fun _ => true) := hF _ _ (fun i _ => by cases i <;> rfl)
    rw [this]; lib_ring

/-- **c_n(M) = det M.** -/
theorem c_top (n : Nat) (M : Nat → Nat → R) : LibCharPolyC.c K n n M = det K n M := by
  rw [c_minors, SG_full K n _ (fun f g h => by unfold PM; rw [selL_congr n f g h])]
  obtain ⟨h1, h2⟩ := selL_all n (fun _ => true) (fun _ _ => rfl)
  unfold PM
  rw [h1]
  apply det_ext; intro i j hi hj
  show M (nthD _ i) (nthD _ j) = M i j
  rw [h2 i hi, h2 j hj]

end LibCoefMinorsCor

#print axioms LibCoefMinorsCor.c_tp_all
#print axioms LibCoefMinorsCor.c_sc_all
#print axioms LibCoefMinorsCor.c_top

#print axioms LibCoefMinorsCor.det_sc
#print axioms LibCoefMinorsCor.SG_over
#print axioms LibCoefMinorsCor.SG_full
