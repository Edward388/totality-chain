/-
  lib/TPNil.lean — T46 shared library (G951–G954): nilpotency of elements with zero constant term, geometric series, composition and inverses of evaluation.

    shift_decomp    coeff A 0 = 0 ⇒ A = X·B (B shifts the coefficients down by one)
    nil_of_const0   coeff A 0 = 0 ⇒ A^{N+1} = 0
    geom_inv        (1 − a)·Σ_{k<n} aᵏ = 1 − aⁿ (any ring);  with zero constant term, (1 − A)·Σ_{k≤N} Aᵏ = 1
    CN_geom         CN A, zero constant term ⇒ coefficients of 1/(1 − A) = Σ Aᵏ are nonnegative
    ev_ev           ev_Y (ev_Z A) = ev_{ev_Y Z} A
    ev_inv'         uv = 1 ⇒ ev(u)·ev(v) = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPPos
import lib.ThetaSubst

namespace LibTPNil
open DetChain LibRing LibSum LibSemi LibNewton LibCvAlg LibTPoly LibTPChar LibQBinom LibQPoch LibQVander LibTPEval LibTPPos LibThetaSubst

variable {R : Type} (K : CRing R) (N : Nat)

def shl (A : TP R N) : TP R N := build N (fun d => coeff K N A (d + 1))

theorem shift_decomp (A : TP R N) (h0 : coeff K N A 0 = K.zero) : A = (tpR K N).mul (X K N) (shl K N A) := by
  apply tp_ext K N
  intro k hk
  cases k with
  | zero => rw [h0, LibTPEval.coeff_X_mul0]
  | succ k =>
    rw [LibTPEval.coeff_X_mulS K N _ k hk]
    exact (coeff_build K N (fun d => coeff K N A (d + 1)) k (Nat.le_of_succ_le hk)).symm

theorem nil_of_const0 (A : TP R N) (h0 : coeff K N A 0 = K.zero) : pw (tpR K N) A (N + 1) = (tpR K N).zero := by
  rw [shift_decomp K N A h0, LibQBinom.pw_mul', X_pow_high K N (N + 1) (Nat.lt_succ_self N)]
  lib_ring

theorem geom_inv {S : Type} (T : CRing S) (a : S) : ∀ n,
    T.mul (sub T T.one a) (sum (toSemi T) (fun k => pw T a k) (rng n)) = sub T T.one (pw T a n)
  | 0 => by show T.mul _ T.zero = sub T T.one T.one; unfold sub; lib_ring
  | n + 1 => by
    rw [sum_rng_succ]
    show T.mul (sub T T.one a) (T.add (sum (toSemi T) (fun k => pw T a k) (rng n)) (pw T a n)) = sub T T.one (T.mul (pw T a n) a)
    have ih := geom_inv T a n
    generalize sum (toSemi T) (fun k => pw T a k) (rng n) = s at ih ⊢
    have e : T.mul (sub T T.one a) (T.add s (pw T a n)) = T.add (T.mul (sub T T.one a) s) (T.mul (sub T T.one a) (pw T a n)) := by lib_ring
    rw [e, ih]; unfold sub; lib_ring

theorem geom_tp (A : TP R N) (h0 : coeff K N A 0 = K.zero) :
    (tpR K N).mul (sub (tpR K N) (tpR K N).one A) (sum (toSemi (tpR K N)) (fun k => pw (tpR K N) A k) (rng (N + 1))) = (tpR K N).one := by
  rw [geom_inv, nil_of_const0 K N A h0]; unfold sub; lib_ring

theorem CN_geom (Q : Pos K) (A : TP R N) (hA : CN K Q N A) :
    CN K Q N (sum (toSemi (tpR K N)) (fun k => pw (tpR K N) A k) (rng (N + 1))) :=
  CN_sum K Q N _ _ (fun k _ => CN_pw K Q N A hA k)

theorem ev_ev (M M' M'' : Nat) (Z : TP R M') (Y : TP R M'') (hZ : pw (tpR K M') Z (M + 1) = (tpR K M').zero)
    (hY : pw (tpR K M'') Y (M' + 1) = (tpR K M'').zero) (A : TP R M) :
    ev K M' M'' Y (ev K M M' Z A) = ev K M M'' (ev K M' M'' Y Z) A := by
  show ev K M' M'' Y (sum (toSemi (tpR K M')) (fun d => (tpR K M').mul (iota K M' (coeff K M A d)) (pw (tpR K M') Z d)) (rng (M + 1)))
    = sum (toSemi (tpR K M'')) (fun d => (tpR K M'').mul (iota K M'' (coeff K M A d)) (pw (tpR K M'') (ev K M' M'' Y Z) d)) (rng (M + 1))
  rw [LibTPEval.ev_sum]
  refine sum_ext (toSemi (tpR K M'')) _ _ (fun d => ?_) _
  rw [ev_iota_mul, ev_pw K M' M'' Y hY]

theorem ev_inv' (M M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (M + 1) = (tpR K M').zero) (u v : TP R M)
    (h : (tpR K M).mul u v = (tpR K M).one) : (tpR K M').mul (ev K M M' Y u) (ev K M M' Y v) = (tpR K M').one := by
  rw [← ev_mul K M M' Y hY, h, ev_one]

end LibTPNil

#print axioms LibTPNil.shift_decomp
#print axioms LibTPNil.nil_of_const0
#print axioms LibTPNil.geom_tp
#print axioms LibTPNil.CN_geom
#print axioms LibTPNil.ev_ev
#print axioms LibTPNil.ev_inv'

#print axioms LibTPNil.geom_inv
