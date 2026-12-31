/-
  lib/NewtonGen.lean — T46 shared library, cycle 413 (G76c4): Newton's identities for the companion matrix (general k ≤ n+1).

  C = LibCompanion.comp c n, n = d + e, p_k = tr C^k (PowSumRec.ptr, trace of Matrix.mpow via PowTrace):
    split_rng     Σ_{i<d+e+1} f i = Σ_{i<d} f i + Σ_{t<e+1} f (d+t)
    sum_const     Σ_{i<d} x = d·x
    T_lo / T_hi   (C^{e+1} + Σ_{r≤e} c_{d+r} C^r)_{ii} = c_d (i < d),  0 (d ≤ i ≤ n)
    newton_A      p_{e+1} + Σ_{r≤e} c_{d+r} p_r = d·c_d
    newton        p_{e+1} + Σ_{r=1}^{e} c_{d+r} p_r + (e+1)·c_d = 0      (k = e+1, c_{n+1−k} = c_d)
  (i < d: unit vector, so only the r = 0 term; i = d + t: in entry i of CompanionCH2.ch_all (m = t), the terms with k < d vanish.)
  Lean 4 core only, no axioms.
-/
import lib.Newton3

namespace LibNewtonGen
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion LibCompanionCH LibCompanionCH2

variable {R : Type} (K : CRing R)

theorem split_rng (d e : Nat) (f : Nat → R) :
    sum (toSemi K) f (rng (d + e + 1)) = K.add (sum (toSemi K) f (rng d)) (sum (toSemi K) (fun t => f (d + t)) (rng (e + 1))) := by
  show sum (toSemi K) f (rng (d + (e + 1))) = _
  rw [rng_add, sum_append, sum_map]; rfl

theorem sum_const (x : R) : ∀ d, sum (toSemi K) (fun _ => x) (rng d) = K.mul (castN K d) x
  | 0 => by show K.zero = K.mul K.zero x; lib_ring
  | d + 1 => by
    rw [LibDetRankOne.sum_snoc, sum_const x d]
    show K.add (K.mul (castN K d) x) x = K.mul (K.add K.one (castN K d)) x; lib_ring

variable (c : Nat → R) (d e : Nat)

theorem u_e (m l : Nat) (hm : m ≤ d + e) : itv K c (d + e) (ev K 0) m l = ev K m l := by
  rw [← it_itv, it_e K c (d + e) m hm]

/-- Diagonal entry T_i. -/
def T (i : Nat) : R :=
  K.add (itv K c (d + e) (ev K i) (e + 1) i)
    (sum (toSemi K) (fun r => K.mul (c (d + r)) (itv K c (d + e) (ev K i) r i)) (rng (e + 1)))

theorem T_lo (i : Nat) (hi : i < d) : T K c d e i = c d := by
  have hin : i ≤ d + e := Nat.le_trans (Nat.le_of_lt hi) (Nat.le_add_right d e)
  unfold T
  rw [LibPowSumRec.col_shift K c (d + e) i hin, u_e K c d e _ _ (by
    show i + (e + 1) ≤ d + e
    rw [show i + (e + 1) = (i + 1) + e by lib_nat]; exact Nat.add_le_add_right (Nat.succ_le_of_lt hi) e)]
  rw [sum_ext_mem (toSemi K) _ (fun r => K.mul (indK (toSemi K) (decide (r = 0))) (c (d + r))) (rng (e + 1)) (fun r hr => by
    rw [LibPowSumRec.col_shift K c (d + e) i hin, u_e K c d e _ _ (by
      show i + r ≤ d + e
      exact Nat.add_le_add (Nat.le_of_lt hi) (Nat.le_of_lt_succ (LibBinom.mem_rng hr)))]
    show K.mul (c (d + r)) (indK (toSemi K) (decide (i = i + r))) = _
    rw [LibGS.decide_congr (p := i = i + r) (q := r = 0)
      (fun h => by
        cases r with
        | zero => rfl
        | succ r' => exact absurd h (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_add_right i r'))))
      (fun h => by rw [h]; rfl)]
    exact K.mul_comm _ _)]
  rw [LibDetKernel.pick_rng K (e + 1) 0 (Nat.zero_lt_succ e)]
  show K.add (indK (toSemi K) (decide (i = i + (e + 1)))) (c (d + 0)) = c d
  rw [decide_eq_false (show i ≠ i + (e + 1) from
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.succ_le_succ (Nat.le_add_right i e))))]
  show K.add K.zero (c d) = c d; lib_ring

theorem T_hi (t : Nat) (ht : t < e + 1) : T K c d e (d + t) = K.zero := by
  have hin : d + t ≤ d + e := Nat.add_le_add_left (Nat.le_of_lt_succ ht) d
  have hR := ch_all K c (d + e) t (d + t) (Nat.lt_succ_of_le hin)
  unfold Rm at hR
  rw [split_rng K d e (fun k => K.mul (c k) (itv K c (d + e) (ev K 0) (k + t) (d + t)))] at hR
  have hz : sum (toSemi K) (fun k => K.mul (c k) (itv K c (d + e) (ev K 0) (k + t) (d + t))) (rng d) = K.zero := by
    rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng d) (fun k hk => by
      have hk' := LibBinom.mem_rng hk
      rw [u_e K c d e _ _ (Nat.add_le_add (Nat.le_of_lt hk') (Nat.le_of_lt_succ ht))]
      show K.mul (c k) (indK (toSemi K) (decide (d + t = k + t))) = K.zero
      rw [decide_eq_false (fun h => Nat.lt_irrefl (k + t) (by
        have : k + t < d + t := Nat.add_lt_add_right hk' t
        rw [h] at this; exact this))]
      show K.mul (c k) K.zero = K.zero; lib_ring)]
    exact sum_zero (toSemi K) _
  rw [hz] at hR
  unfold T
  rw [LibPowSumRec.col_shift K c (d + e) (d + t) hin,
    sum_ext (toSemi K) _ (fun r => K.mul (c (d + r)) (itv K c (d + e) (ev K 0) ((d + r) + t) (d + t))) (fun r => by
      rw [LibPowSumRec.col_shift K c (d + e) (d + t) hin, show d + t + r = d + r + t by lib_nat])]
  rw [show d + t + (e + 1) = (d + e + 1) + t by lib_nat]
  rw [← hR]; lib_ring

/-- **p_{e+1} + Σ_{r≤e} c_{d+r} p_r = d·c_d** (n = d + e). -/
theorem newton_A :
    K.add (LibPowSumRec.ptr K c (d + e) (e + 1))
      (sum (toSemi K) (fun r => K.mul (c (d + r)) (LibPowSumRec.ptr K c (d + e) r)) (rng (e + 1)))
      = K.mul (castN K d) (c d) := by
  unfold LibPowSumRec.ptr
  have hs : sum (toSemi K) (fun r => K.mul (c (d + r)) (sum (toSemi K) (fun i => itv K c (d + e) (ev K i) r i) (rng (d + e + 1)))) (rng (e + 1))
      = sum (toSemi K) (fun i => sum (toSemi K) (fun r => K.mul (c (d + r)) (itv K c (d + e) (ev K i) r i)) (rng (e + 1))) (rng (d + e + 1)) := by
    refine Eq.trans (sum_ext (toSemi K) _ (fun r => sum (toSemi K) (fun i => K.mul (c (d + r)) (itv K c (d + e) (ev K i) r i)) (rng (d + e + 1)))
      (fun r => mul_sum (toSemi K) _ _ _) _) ?_
    exact sum_swap (toSemi K) _ _ _
  rw [hs]
  refine Eq.trans (sum_add (toSemi K) _ _ _).symm ?_
  show sum (toSemi K) (fun i => T K c d e i) (rng (d + e + 1)) = _
  rw [split_rng]
  rw [sum_ext_mem (toSemi K) _ (fun _ => c d) (rng d) (fun i hi => T_lo K c d e i (LibBinom.mem_rng hi)),
    sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng (e + 1)) (fun t ht => T_hi K c d e t (LibBinom.mem_rng ht)),
    sum_const, show sum (toSemi K) (fun _ => K.zero) (rng (e + 1)) = K.zero from sum_zero (toSemi K) _]
  lib_ring

theorem ptr_zero (n : Nat) : LibPowSumRec.ptr K c n 0 = castN K (n + 1) := by
  unfold LibPowSumRec.ptr
  rw [sum_ext_mem (toSemi K) _ (fun _ => K.one) (rng (n + 1)) (fun i _ => by
    show indK (toSemi K) (decide (i = i)) = K.one
    rw [decide_eq_true rfl]; rfl), sum_const]
  lib_ring

/-- **Newton's identities: p_{e+1} + Σ_{r=1}^{e} c_{d+r} p_r + (e+1)c_d = 0** (n = d + e). -/
theorem newton :
    K.add (K.add (LibPowSumRec.ptr K c (d + e) (e + 1))
      (sum (toSemi K) (fun r => K.mul (c (d + (r + 1))) (LibPowSumRec.ptr K c (d + e) (r + 1))) (rng e)))
      (K.mul (castN K (e + 1)) (c d)) = K.zero := by
  have hA := newton_A K c d e
  rw [LibDetKernel.sum_split0 K e, ptr_zero] at hA
  have hc : castN K (d + e + 1) = K.add (castN K d) (castN K (e + 1)) := LibFibCont.castN_add K d (e + 1)
  rw [hc] at hA
  generalize LibPowSumRec.ptr K c (d + e) (e + 1) = P at hA ⊢
  generalize sum (toSemi K) (fun r => K.mul (c (d + (r + 1))) (LibPowSumRec.ptr K c (d + e) (r + 1))) (rng e) = S at hA ⊢
  have hA' : K.add P (K.add (K.mul (c (d + 0)) (K.add (castN K d) (castN K (e + 1)))) S) = K.mul (castN K d) (c d) := hA
  rw [show K.add (K.add P S) (K.mul (castN K (e + 1)) (c d))
      = K.add (K.add P (K.add (K.mul (c (d + 0)) (K.add (castN K d) (castN K (e + 1)))) S)) (K.neg (K.mul (castN K d) (c d))) by
    show _ = K.add (K.add P (K.add (K.mul (c d) (K.add (castN K d) (castN K (e + 1)))) S)) (K.neg (K.mul (castN K d) (c d)))
    lib_ring, hA']
  lib_ring

end LibNewtonGen

#print axioms LibNewtonGen.T_lo
#print axioms LibNewtonGen.T_hi
#print axioms LibNewtonGen.newton_A
#print axioms LibNewtonGen.newton

#print axioms LibNewtonGen.split_rng
#print axioms LibNewtonGen.sum_const
#print axioms LibNewtonGen.u_e
#print axioms LibNewtonGen.ptr_zero
