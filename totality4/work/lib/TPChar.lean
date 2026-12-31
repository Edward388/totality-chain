/-
  lib/TPChar.lean — T46 shared library, cycle 736 (G631b): reading off characteristic polynomial coefficients in the truncated polynomial ring.

    ι c = build (c, 0, …),  X = build (0, 1, 0, …)
    iota_add/mul/neg/zero/one   ι is a ring homomorphism
    coeff_iota_mul   coeff (ι c · A) k = c · coeff A k
    coeff_X_pow      coeff (X^j) k = [k = j]   (k ≤ N)
  Lean 4 core only, no axioms.
-/
import lib.DetHom

namespace LibTPChar
open DetChain LibRing LibNewton LibCvAlg LibTPoly

variable {R : Type} (K : CRing R) (N : Nat)

def iota (c : R) : TP R N := build N (dl K c)
def X : TP R N := build N (sh K (dl K K.one))

theorem dl_add (a b : R) (k : Nat) : dl K (K.add a b) k = K.add (dl K a k) (dl K b k) := by
  cases k with
  | zero => rfl
  | succ k => show K.zero = K.add K.zero K.zero; lib_ring

theorem iota_add (a b : R) : iota K N (K.add a b) = (tpR K N).add (iota K N a) (iota K N b) :=
  build_ext N _ _ (fun k hk => by
    show dl K (K.add a b) k = K.add (coeff K N (build N (dl K a)) k) (coeff K N (build N (dl K b)) k)
    rw [coeff_build K N _ k hk, coeff_build K N _ k hk, dl_add])

theorem iota_mul (a b : R) : iota K N (K.mul a b) = (tpR K N).mul (iota K N a) (iota K N b) :=
  build_ext N _ _ (fun k hk => by
    show dl K (K.mul a b) k = cv K (coeff K N (build N (dl K a))) (coeff K N (build N (dl K b))) k
    rw [cv_build_l K N _ _ k hk, cv_build_r K N _ _ k hk, cv_dl_r]
    cases k with
    | zero => rfl
    | succ k => show K.zero = K.mul K.zero b; lib_ring)

theorem iota_neg (a : R) : iota K N (K.neg a) = (tpR K N).neg (iota K N a) :=
  build_ext N _ _ (fun k hk => by
    show dl K (K.neg a) k = K.neg (coeff K N (build N (dl K a)) k)
    rw [coeff_build K N _ k hk]
    cases k with
    | zero => rfl
    | succ k => show K.zero = K.neg K.zero; lib_ring)

theorem iota_zero : iota K N K.zero = (tpR K N).zero :=
  build_ext N _ _ (fun k _ => by cases k <;> rfl)

theorem iota_one : iota K N K.one = (tpR K N).one := rfl

theorem coeff_iota_mul (c : R) (A : TP R N) (k : Nat) (hk : k ≤ N) :
    coeff K N ((tpR K N).mul (iota K N c) A) k = K.mul c (coeff K N A k) := by
  rw [coeff_mul K N _ _ k hk]
  show cv K (coeff K N (build N (dl K c))) (coeff K N A) k = _
  rw [cv_build_l K N _ _ k hk, cv_comm, cv_dl_r]; generalize coeff K N A k = a; lib_ring

/-- Coefficient sequence of δ_j. -/
def dj (j : Nat) : Nat → R := fun k => LibLegSum.indK (LibSum.toSemi K) (decide (k = j))

theorem coeff_X_pow : ∀ (j k : Nat), k ≤ N → coeff K N (pw (tpR K N) (X K N) j) k = dj K j k
  | 0, k, hk => by
    show coeff K N (build N (dl K K.one)) k = _
    rw [coeff_build K N _ k hk]
    cases k with
    | zero => rfl
    | succ k => show K.zero = LibLegSum.indK _ (decide (k + 1 = 0)); rw [decide_eq_false (fun h => Nat.noConfusion h)]; rfl
  | j + 1, k, hk => by
    show coeff K N ((tpR K N).mul (pw (tpR K N) (X K N) j) (X K N)) k = _
    rw [coeff_mul K N _ _ k hk]
    show cv K (coeff K N (pw (tpR K N) (X K N) j)) (coeff K N (build N (sh K (dl K K.one)))) k = _
    rw [cv_build_r K N _ _ k hk]
    cases k with
    | zero => rw [cv_sh_r0]; show K.zero = LibLegSum.indK _ (decide (0 = j + 1)); rw [decide_eq_false (fun h => Nat.noConfusion h)]; rfl
    | succ k =>
      rw [cv_sh_r, cv_dl_r, coeff_X_pow j k (Nat.le_of_succ_le hk)]
      show K.mul (LibLegSum.indK _ (decide (k = j))) K.one = LibLegSum.indK _ (decide (k + 1 = j + 1))
      cases Nat.decEq k j with
      | isTrue e => subst e; rw [decide_eq_true rfl, decide_eq_true rfl]; show K.mul K.one K.one = K.one; lib_ring
      | isFalse e => rw [decide_eq_false e, decide_eq_false (fun h => e (Nat.succ.inj h))]; show K.mul K.zero K.one = K.zero; lib_ring

theorem coeff_zero (k : Nat) (hk : k ≤ N) : coeff K N (tpR K N).zero k = K.zero := coeff_build K N _ k hk

theorem coeff_sum {A : Type} (F : A → TP R N) (k : Nat) (hk : k ≤ N) : ∀ l : List A,
    coeff K N (LibSum.sum (LibSum.toSemi (tpR K N)) F l) k = LibSum.sum (LibSum.toSemi K) (fun x => coeff K N (F x) k) l
  | [] => coeff_zero K N k hk
  | a :: l => by
    show coeff K N ((tpR K N).add (F a) (LibSum.sum (LibSum.toSemi (tpR K N)) F l)) k = K.add (coeff K N (F a) k) _
    rw [coeff_add K N _ _ k hk, coeff_sum F k hk l]

/-- **k-th coefficient of det(I − X·M) = (−1)^k c_k(M).** -/
theorem coeff_char (n k : Nat) (hk : k ≤ N) (hkn : k < n + 1) (M : Nat → Nat → R) :
    coeff K N (LibDet.det (tpR K N) n (LibEulerSum.imx (tpR K N) (fun i j => iota K N (M i j)) (X K N))) k
      = K.mul (LibDet.sg K k) (LibCharPolyC.c K k n M) := by
  rw [LibCharPolyC.char_std, coeff_sum K N _ k hk]
  have hφ := fun j => LibDetHom.c_map K (tpR K N) (iota K N) (iota_add K N) (iota_mul K N) (iota_neg K N) (iota_zero K N) (iota_one K N) j n M
  have hsg := fun j => LibDetHom.sg_map K (tpR K N) (iota K N) (iota_mul K N) (iota_neg K N) (iota_one K N) j
  rw [LibSum.sum_ext (LibSum.toSemi K) _ (fun j => K.mul (LibLegSum.indK (LibSum.toSemi K) (decide (k = j))) (K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)))
    (fun j => by
      rw [← hφ j, ← hsg j]
      have e : (tpR K N).mul ((tpR K N).mul (iota K N (LibDet.sg K j)) (pw (tpR K N) (X K N) j)) (iota K N (LibCharPolyC.c K j n M))
          = (tpR K N).mul (iota K N (K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M))) (pw (tpR K N) (X K N) j) := by
        rw [iota_mul]
        generalize iota K N (LibDet.sg K j) = a; generalize iota K N (LibCharPolyC.c K j n M) = b; generalize pw (tpR K N) (X K N) j = x
        generalize tpR K N = T; lib_ring
      rw [e, coeff_iota_mul K N _ _ k hk, coeff_X_pow K N j k hk]
      show K.mul _ (LibLegSum.indK _ (decide (k = j))) = _
      generalize LibLegSum.indK (LibSum.toSemi K) (decide (k = j)) = d; generalize K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M) = v; lib_ring) _]
  exact LibSymSplit.diag_pick K (fun _ j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) (n + 1) k hkn

end LibTPChar

#print axioms LibTPChar.iota_mul
#print axioms LibTPChar.coeff_X_pow
#print axioms LibTPChar.coeff_char

#print axioms LibTPChar.dl_add
#print axioms LibTPChar.iota_add
#print axioms LibTPChar.iota_neg
#print axioms LibTPChar.iota_zero
#print axioms LibTPChar.iota_one
#print axioms LibTPChar.coeff_iota_mul
#print axioms LibTPChar.coeff_zero
#print axioms LibTPChar.coeff_sum
