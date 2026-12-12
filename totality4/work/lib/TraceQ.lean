/-
  lib/TraceQ.lean — T46 shared library (G1630): the trace of R[x]/(G) (deg G = N + 1, N ≥ 1),
  Tr(A) = Σ_{i≤N} (M_A)_{ii}.

    MA_add      M_{A+B} = M_A + M_B
    MA_cmul     M_{cA} = c·M_A
    tr_add      Tr(A + B) = Tr(A) + Tr(B)
    tr_cmul     Tr(c·A) = c·Tr(A)
    tr_c        Tr(c) = (N + 1)·c
    tr_t        Tr(t) = −g_N
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormChar

namespace LibTraceQ
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot LibQMono LibSum LibSemi LibMat LibDet
  LibLegSum LibQNorm LibNormChar

variable {R : Type} (K : CRing R) (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1))

/-- the trace Tr(A) = Σ_{i≤N} (M_A)_{ii} -/
def trQ (A : TP R N) : R := sum (toSemi K) (fun i => MA K N g hg A i i) (rng (N + 1))

theorem MA_add (A B : TP R N) (i k : Nat) (hi : i ≤ N) :
    MA K N g hg ((qR K N g hg).add A B) i k = K.add (MA K N g hg A i k) (MA K N g hg B i k) := by
  show coeff K N ((qR K N g hg).mul ((qR K N g hg).add A B) (pw (qR K N g hg) (tt K N) k)) i = _
  rw [show (qR K N g hg).mul ((qR K N g hg).add A B) (pw (qR K N g hg) (tt K N) k)
      = (qR K N g hg).add ((qR K N g hg).mul A (pw (qR K N g hg) (tt K N) k)) ((qR K N g hg).mul B (pw (qR K N g hg) (tt K N) k)) by
        generalize pw (qR K N g hg) (tt K N) k = c; generalize A = a; generalize B = b; lib_ring,
    coeff_qadd K N g hg _ _ i hi]
  rfl

theorem MA_cmul (c : R) (A : TP R N) (i k : Nat) :
    MA K N g hg ((qR K N g hg).mul (mono K N 0 c) A) i k = K.mul c (MA K N g hg A i k) := by
  show coeff K N ((qR K N g hg).mul ((qR K N g hg).mul (mono K N 0 c) A) (pw (qR K N g hg) (tt K N) k)) i = _
  rw [(qR K N g hg).mul_assoc, coeff_cmul]
  rfl

/-- **The trace is additive.** -/
theorem tr_add (A B : TP R N) : trQ K N g hg ((qR K N g hg).add A B) = K.add (trQ K N g hg A) (trQ K N g hg B) := by
  unfold trQ
  rw [sum_ext_mem (toSemi K) _ (fun i => K.add (MA K N g hg A i i) (MA K N g hg B i i)) (rng (N + 1))
    (fun i hi => MA_add K N g hg A B i i (Nat.le_of_lt_succ (LibBinom.mem_rng hi)))]
  exact sum_add (toSemi K) _ _ _

/-- **Tr(c·A) = c·Tr(A).** -/
theorem tr_cmul (c : R) (A : TP R N) : trQ K N g hg ((qR K N g hg).mul (mono K N 0 c) A) = K.mul c (trQ K N g hg A) := by
  unfold trQ
  rw [sum_ext (toSemi K) _ (fun i => K.mul c (MA K N g hg A i i)) (fun i => MA_cmul K N g hg c A i i)]
  exact (mul_sum (toSemi K) c _ _).symm

theorem sum_c (c : R) : ∀ m : Nat, sum (toSemi K) (fun _ => c) (rng m) = K.mul (castN K m) c
  | 0 => by show K.zero = K.mul K.zero c; lib_ring
  | m + 1 => by
    rw [sum_rng_succ (toSemi K), sum_c c m]
    show K.add (K.mul (castN K m) c) c = K.mul (K.add K.one (castN K m)) c
    generalize castN K m = u; lib_ring

/-- **Tr(c) = (N + 1)·c.** -/
theorem tr_c (hN : 1 ≤ N) (c : R) : trQ K N g hg (mono K N 0 c) = K.mul (castN K (N + 1)) c := by
  unfold trQ
  rw [sum_ext_mem (toSemi K) _ (fun _ => c) (rng (N + 1)) (fun i hi => by
      rw [mat_c K N g hg hN c i i (Nat.le_of_lt_succ (LibBinom.mem_rng hi)), idM_eq K i]; lib_ring),
    sum_c K c]

/-- **Tr(t) = −g_N.** -/
theorem tr_t (hN : 1 ≤ N) : trQ K N g hg (tt K N) = K.neg (g N) := by
  unfold trQ
  rw [sum_rng_succ (toSemi K)]
  have h0 : sum (toSemi K) (fun i => MA K N g hg (tt K N) i i) (rng N) = K.zero := by
    rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng N) (fun i hi => by
        show coeff K N ((qR K N g hg).mul (tt K N) (pw (qR K N g hg) (tt K N) i)) i = K.zero
        rw [show (qR K N g hg).mul (tt K N) (pw (qR K N g hg) (tt K N) i) = pw (qR K N g hg) (tt K N) (i + 1) by
            show _ = (qR K N g hg).mul (pw (qR K N g hg) (tt K N) i) (tt K N)
            exact (qR K N g hg).mul_comm _ _,
          coeff_tpow_lt K N g hg hN i i (LibBinom.mem_rng hi), idM_ne K (Nat.ne_of_lt (Nat.lt_succ_self i))]),
      ]
    exact sum_zero (toSemi K) _
  rw [h0]
  show K.add K.zero (coeff K N ((qR K N g hg).mul (tt K N) (pw (qR K N g hg) (tt K N) N)) N) = _
  rw [show (qR K N g hg).mul (tt K N) (pw (qR K N g hg) (tt K N) N) = pw (qR K N g hg) (tt K N) (N + 1) by
      show _ = (qR K N g hg).mul (pw (qR K N g hg) (tt K N) N) (tt K N)
      exact (qR K N g hg).mul_comm _ _,
    coeff_tpow_top K N g hg hN N (Nat.le_refl N)]
  lib_ring

end LibTraceQ

#print axioms LibTraceQ.MA_add
#print axioms LibTraceQ.MA_cmul
#print axioms LibTraceQ.tr_add
#print axioms LibTraceQ.tr_cmul
#print axioms LibTraceQ.sum_c
#print axioms LibTraceQ.tr_c
#print axioms LibTraceQ.tr_t
