/-
  lib/KronPowFlat.lean — T46 shared library, cycle 483 (G143): matrix powers of the flattened Kronecker product.

  Any commutative ring, n = n'+1, m = m'+1, N = m·n, fl = KronDetGen.fl:
    fl_id        fl(I⊗I) = I                           (p, q < N)
    fl_pow       fl(X)^k = fl(X^k)  (Matrix.mpow vs Kron.ppow, entries p, q < N)
    tr_fl        tr fl(X) = ptr X
    tr_fl_pow    tr (fl(A⊗B))^k = tr A^k · tr B^k        (Rankin–Selberg trace of a genuine matrix power)
  Lean 4 core only, no axioms.
-/
import lib.DiagEuler

namespace LibKronPowFlat
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron LibDivModOwn LibKronDetGen

variable {R : Type} (K : CRing R) (n' m' : Nat)

theorem fl_id (p q : Nat) (_hp : p < (m' + 1) * (n' + 1)) (_hq : q < (m' + 1) * (n' + 1)) :
    fl (m' + 1) (kron K (ident (toSemi K)) (ident (toSemi K))) p q = ident (toSemi K) p q := by
  show K.mul (indK (toSemi K) (decide ((dm (m' + 1) p).1 = (dm (m' + 1) q).1)))
      (indK (toSemi K) (decide ((dm (m' + 1) p).2 = (dm (m' + 1) q).2))) = indK (toSemi K) (decide (p = q))
  have hp' := dm_inv m' p
  have hq' := dm_inv m' q
  cases Nat.decEq (dm (m' + 1) p).1 (dm (m' + 1) q).1 with
  | isTrue e1 =>
    cases Nat.decEq (dm (m' + 1) p).2 (dm (m' + 1) q).2 with
    | isTrue e2 =>
      have : p = q := by rw [← hp'.1, ← hq'.1, e1, e2]
      rw [decide_eq_true e1, decide_eq_true e2, decide_eq_true this]; show K.mul K.one K.one = K.one; lib_ring
    | isFalse e2 =>
      rw [decide_eq_false e2, decide_eq_false (fun (h : p = q) => e2 (by rw [h]))]
      show K.mul _ K.zero = K.zero; lib_ring
  | isFalse e1 =>
    rw [decide_eq_false e1, decide_eq_false (fun (h : p = q) => e1 (by rw [h]))]
    show K.mul K.zero _ = K.zero; lib_ring

theorem fl_pow (X : Nat → Nat → Nat → Nat → R) : ∀ k p q, p < (m' + 1) * (n' + 1) → q < (m' + 1) * (n' + 1) →
    mpow (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) X) k p q = fl (m' + 1) (ppow K (n' + 1) (m' + 1) X k) p q
  | 0, p, q, hp, hq => (fl_id K n' m' p q hp hq).symm
  | k + 1, p, q, hp, hq => by
    show mmul (toSemi K) ((m' + 1) * (n' + 1)) (mpow (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) X) k) (fl (m' + 1) X) p q
      = fl (m' + 1) (pmul K (n' + 1) (m' + 1) (ppow K (n' + 1) (m' + 1) X k) X) p q
    refine Eq.trans (LibAdj.mmul_congr_l K _ _ (fl (m' + 1) (ppow K (n' + 1) (m' + 1) X k)) _ p q
      (fun l hl => fl_pow X k p l hp hl)) ?_
    exact fl_mul K n' m' _ X p q

theorem tr_fl (X : Nat → Nat → Nat → Nat → R) :
    trace (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) X) = ptr K (n' + 1) (m' + 1) X := by
  show sum (toSemi K) (fun p => fl (m' + 1) X p p) (rng ((m' + 1) * (n' + 1))) = _
  rw [flat_sum]
  exact sum_ext (toSemi K) _ _ (fun a => sum_ext_mem (toSemi K) _ _ (rng (m' + 1)) (fun b hb => by
    show X (dm (m' + 1) (a * (m' + 1) + b)).1 (dm (m' + 1) (a * (m' + 1) + b)).2
        (dm (m' + 1) (a * (m' + 1) + b)).1 (dm (m' + 1) (a * (m' + 1) + b)).2 = X a b a b
    rw [dm_spec m' a b (LibBinom.mem_rng hb)])) _

/-- **tr (fl(A⊗B))^k = tr A^k · tr B^k.** -/
theorem tr_fl_pow (A B : Nat → Nat → R) (k : Nat) :
    trace (toSemi K) ((m' + 1) * (n' + 1)) (mpow (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) k)
      = K.mul (trace (toSemi K) (n' + 1) (mpow (toSemi K) (n' + 1) A k)) (trace (toSemi K) (m' + 1) (mpow (toSemi K) (m' + 1) B k)) := by
  have e : trace (toSemi K) ((m' + 1) * (n' + 1)) (mpow (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) k)
      = trace (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (ppow K (n' + 1) (m' + 1) (kron K A B) k)) :=
    sum_ext_mem (toSemi K) _ _ _ (fun p hp => fl_pow K n' m' _ k p p (LibBinom.mem_rng hp) (LibBinom.mem_rng hp))
  rw [e, tr_fl, ptr_kron_pow]

end LibKronPowFlat

#print axioms LibKronPowFlat.fl_id
#print axioms LibKronPowFlat.fl_pow
#print axioms LibKronPowFlat.tr_fl
#print axioms LibKronPowFlat.tr_fl_pow
