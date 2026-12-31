/-
  lib/TPEval.lean — T46 shared library (G926): evaluation on truncated rings ev_Y : R[X]/(X^{M+1}) → R[X]/(X^{M'+1}), a ring homomorphism when Y^{M+1} = 0.

    ev Y A          Σ_{d≤M} ι(a_d)·Yᵈ
    tp_decomp       A = Σ_{d≤M} ι(a_d)·Xᵈ   (in TP(M))
    ev_add, ev_iota_mul, ev_X_mul (uses Y^{M+1} = 0), ev_mul
    σ_m             if Y = Xᵐ (m(M+1) > M′) then the substitution X ↦ Xᵐ is a ring homomorphism — θ(Q⁴) etc. (agent3 G44d A_p, B_p).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QVander

namespace LibTPEval
open DetChain LibRing LibSum LibSemi LibNewton LibCvAlg LibTPoly LibTPChar LibQBinom LibQVander

variable {R : Type} (K : CRing R) (M M' : Nat)

/-- Evaluation. -/
def ev (Y : TP R M') (A : TP R M) : TP R M' :=
  sum (toSemi (tpR K M')) (fun d => (tpR K M').mul (iota K M' (coeff K M A d)) (pw (tpR K M') Y d)) (rng (M + 1))

/-- **Decomposition.** A = Σ_{d≤M} ι(a_d) Xᵈ. -/
theorem tp_decomp (A : TP R M) :
    A = sum (toSemi (tpR K M)) (fun d => (tpR K M).mul (iota K M (coeff K M A d)) (pw (tpR K M) (X K M) d)) (rng (M + 1)) := by
  apply tp_ext K M
  intro k hk
  rw [coeff_poly K M (fun d => coeff K M A d) (M + 1) k hk, S_eval K _ (M + 1) (fun i hi => coeff_above K M A i hi) k]

theorem ev_add (Y : TP R M') (A B : TP R M) : ev K M M' Y ((tpR K M).add A B) = (tpR K M').add (ev K M M' Y A) (ev K M M' Y B) := by
  unfold ev
  have e : ∀ d, d ∈ rng (M + 1) → (tpR K M').mul (iota K M' (coeff K M ((tpR K M).add A B) d)) (pw (tpR K M') Y d)
      = (tpR K M').add ((tpR K M').mul (iota K M' (coeff K M A d)) (pw (tpR K M') Y d)) ((tpR K M').mul (iota K M' (coeff K M B d)) (pw (tpR K M') Y d)) := by
    intro d hd
    rw [coeff_add K M _ _ d (Nat.le_of_lt_succ (LibBinom.mem_rng hd)), iota_add]; lib_ring
  rw [sum_ext_mem (toSemi (tpR K M')) _ _ _ e]
  exact sum_add (toSemi (tpR K M')) _ _ _

theorem ev_iota_mul (Y : TP R M') (c : R) (A : TP R M) :
    ev K M M' Y ((tpR K M).mul (iota K M c) A) = (tpR K M').mul (iota K M' c) (ev K M M' Y A) := by
  unfold ev
  refine Eq.trans ?_ (mul_sum (toSemi (tpR K M')) _ _ _).symm
  refine sum_ext_mem (toSemi (tpR K M')) _ _ _ (fun d hd => ?_)
  rw [coeff_iota_mul K M _ _ d (Nat.le_of_lt_succ (LibBinom.mem_rng hd)), iota_mul]
  show _ = (tpR K M').mul _ _
  lib_ring

theorem coeff_X_mul0 (A : TP R M) : coeff K M ((tpR K M).mul (X K M) A) 0 = K.zero := by
  rw [coeff_mul K M _ _ 0 (Nat.zero_le M)]
  show cv K (coeff K M (build M (sh K (dl K K.one)))) (coeff K M A) 0 = K.zero
  rw [cv_build_l K M _ _ 0 (Nat.zero_le M), cv_sh_l0]

theorem coeff_X_mulS (A : TP R M) (k : Nat) (hk : k + 1 ≤ M) : coeff K M ((tpR K M).mul (X K M) A) (k + 1) = coeff K M A k := by
  rw [coeff_mul K M _ _ (k + 1) hk]
  show cv K (coeff K M (build M (sh K (dl K K.one)))) (coeff K M A) (k + 1) = _
  rw [cv_build_l K M _ _ (k + 1) hk, cv_sh_l, cv_comm, cv_dl_r]
  generalize coeff K M A k = a; lib_ring

/-- **ev(X·A) = Y·ev(A)** (Y^{M+1} = 0). -/
theorem ev_X_mul (Y : TP R M') (hY : pw (tpR K M') Y (M + 1) = (tpR K M').zero) (A : TP R M) :
    ev K M M' Y ((tpR K M).mul (X K M) A) = (tpR K M').mul Y (ev K M M' Y A) := by
  unfold ev
  rw [sum_head (tpR K M') _ M]
  rw [coeff_X_mul0 K M A, iota_zero]
  -- tail: Σ_{j<M} ι(a_j) Y^{j+1} = Y·(Σ_{j<M+1} ι(a_j)Y^j − ι(a_M)Y^M)
  have e1 : sum (toSemi (tpR K M')) (fun j => (tpR K M').mul (iota K M' (coeff K M ((tpR K M).mul (X K M) A) (j + 1))) (pw (tpR K M') Y (j + 1))) (rng M)
      = (tpR K M').mul Y (sum (toSemi (tpR K M')) (fun j => (tpR K M').mul (iota K M' (coeff K M A j)) (pw (tpR K M') Y j)) (rng M)) := by
    refine Eq.trans ?_ (mul_sum (toSemi (tpR K M')) _ _ _).symm
    refine sum_ext_mem (toSemi (tpR K M')) _ _ _ (fun j hj => ?_)
    rw [coeff_X_mulS K M A j (LibBinom.mem_rng hj)]
    show (tpR K M').mul _ ((tpR K M').mul (pw (tpR K M') Y j) Y) = (tpR K M').mul Y _
    lib_ring
  rw [e1, sum_rng_succ (toSemi (tpR K M'))]
  have e2 : (tpR K M').mul Y ((tpR K M').mul (iota K M' (coeff K M A M)) (pw (tpR K M') Y M)) = (tpR K M').zero := by
    have : (tpR K M').mul Y ((tpR K M').mul (iota K M' (coeff K M A M)) (pw (tpR K M') Y M))
        = (tpR K M').mul (iota K M' (coeff K M A M)) (pw (tpR K M') Y (M + 1)) := by
      show _ = (tpR K M').mul _ ((tpR K M').mul (pw (tpR K M') Y M) Y); lib_ring
    rw [this, hY]; lib_ring
  show (tpR K M').add ((tpR K M').mul (tpR K M').zero (pw (tpR K M') Y 0)) _
    = (tpR K M').mul Y ((tpR K M').add _ ((tpR K M').mul (iota K M' (coeff K M A M)) (pw (tpR K M') Y M)))
  generalize sum (toSemi (tpR K M')) (fun j => (tpR K M').mul (iota K M' (coeff K M A j)) (pw (tpR K M') Y j)) (rng M) = S at *
  have e3 : (tpR K M').mul Y ((tpR K M').add S ((tpR K M').mul (iota K M' (coeff K M A M)) (pw (tpR K M') Y M)))
      = (tpR K M').add ((tpR K M').mul Y S) ((tpR K M').mul Y ((tpR K M').mul (iota K M' (coeff K M A M)) (pw (tpR K M') Y M))) := by lib_ring
  rw [e3, e2]; lib_ring

theorem ev_Xpow_mul (Y : TP R M') (hY : pw (tpR K M') Y (M + 1) = (tpR K M').zero) (A : TP R M) :
    ∀ d, ev K M M' Y ((tpR K M).mul (pw (tpR K M) (X K M) d) A) = (tpR K M').mul (pw (tpR K M') Y d) (ev K M M' Y A)
  | 0 => by
    show ev K M M' Y ((tpR K M).mul (tpR K M).one A) = (tpR K M').mul (tpR K M').one _
    rw [(tpR K M).one_mul, (tpR K M').one_mul]
  | d + 1 => by
    show ev K M M' Y ((tpR K M).mul ((tpR K M).mul (pw (tpR K M) (X K M) d) (X K M)) A)
      = (tpR K M').mul ((tpR K M').mul (pw (tpR K M') Y d) Y) _
    rw [(tpR K M).mul_comm (pw (tpR K M) (X K M) d) (X K M), (tpR K M).mul_assoc, ev_X_mul K M M' Y hY, ev_Xpow_mul Y hY A d]
    lib_ring

theorem ev_sum {A : Type} (Y : TP R M') (F : A → TP R M) : ∀ l : List A,
    ev K M M' Y (sum (toSemi (tpR K M)) F l) = sum (toSemi (tpR K M')) (fun a => ev K M M' Y (F a)) l
  | [] => by
    unfold ev
    rw [sum_ext (toSemi (tpR K M')) _ (fun _ => (tpR K M').zero) (fun d => by
      show (tpR K M').mul (iota K M' (coeff K M (tpR K M).zero d)) _ = _
      cases Nat.lt_or_ge M d with
      | inl h => rw [coeff_above K M _ d h, iota_zero]; lib_ring
      | inr h => rw [coeff_zero K M d h, iota_zero]; lib_ring)]
    exact sum_zero (toSemi (tpR K M')) _
  | a :: l => by
    show ev K M M' Y ((tpR K M).add (F a) (sum (toSemi (tpR K M)) F l)) = (tpR K M').add _ _
    rw [ev_add, ev_sum Y F l]

/-- **Evaluation preserves products.** -/
theorem ev_mul (Y : TP R M') (hY : pw (tpR K M') Y (M + 1) = (tpR K M').zero) (A B : TP R M) :
    ev K M M' Y ((tpR K M).mul A B) = (tpR K M').mul (ev K M M' Y A) (ev K M M' Y B) := by
  have h1 : (tpR K M).mul A B = sum (toSemi (tpR K M)) (fun d => (tpR K M).mul A ((tpR K M).mul (iota K M (coeff K M B d)) (pw (tpR K M) (X K M) d))) (rng (M + 1)) :=
    (congrArg ((tpR K M).mul A) (tp_decomp K M B)).trans (mul_sum (toSemi (tpR K M)) A _ _)
  rw [h1]
  rw [ev_sum]
  have e : ∀ d, ev K M M' Y ((tpR K M).mul A ((tpR K M).mul (iota K M (coeff K M B d)) (pw (tpR K M) (X K M) d)))
      = (tpR K M').mul (ev K M M' Y A) ((tpR K M').mul (iota K M' (coeff K M B d)) (pw (tpR K M') Y d)) := by
    intro d
    rw [show (tpR K M).mul A ((tpR K M).mul (iota K M (coeff K M B d)) (pw (tpR K M) (X K M) d))
        = (tpR K M).mul (iota K M (coeff K M B d)) ((tpR K M).mul (pw (tpR K M) (X K M) d) A) by lib_ring,
      ev_iota_mul, ev_Xpow_mul K M M' Y hY]
    lib_ring
  rw [sum_ext (toSemi (tpR K M')) _ _ e]
  exact (mul_sum (toSemi (tpR K M')) _ _ _).symm

end LibTPEval

#print axioms LibTPEval.tp_decomp
#print axioms LibTPEval.ev_add
#print axioms LibTPEval.ev_X_mul
#print axioms LibTPEval.ev_mul

#print axioms LibTPEval.ev_iota_mul
#print axioms LibTPEval.coeff_X_mul0
#print axioms LibTPEval.coeff_X_mulS
#print axioms LibTPEval.ev_Xpow_mul
#print axioms LibTPEval.ev_sum
