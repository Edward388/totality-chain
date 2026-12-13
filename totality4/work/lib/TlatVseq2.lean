/-
  lib/TlatVseq2.lean — T46 shared library: more identities of the trace sequence v (v_0 = 2, v_1 = a,
  v_{k+2} = a v_{k+1} − d v_k, lib/TlatVseq) with t (lib/TlatUpClosed), and special values.
    vseq_add2      2 v_{m+n} = v_m v_n + (a² − 4d) t_m t_n
    vseq_double    v_{k+k} = v_k² − 2 d^k
    tseq_d0        t_{k+1}(a, 0) = a^k
    vseq_d0        v_{k+1}(a, 0) = a^{k+1}
    vseq_geo       v_k(1 + d, d) = 1 + d^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatVseq

namespace LibTlatVseq2
open DetChain LibRing LibTlatUpClosed LibTlatUpOldComb LibTlatVseq

section
variable {V : Type} (K : CRing V)

/-- **Addition for v:** 2 v_{m+n} = v_m v_n + (a² − 4d) t_m t_n. -/
theorem vseq_add2 (a d : V) (m n : Nat) :
    K.mul (K.add K.one K.one) (vseq K a d (m + n))
      = K.add (K.mul (vseq K a d m) (vseq K a d n))
          (K.mul (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d)))
            (K.mul (tseq K a d m) (tseq K a d n))) := by
  refine rec_eq K a d (fun n => K.mul (K.add K.one K.one) (vseq K a d (m + n)))
    (fun n => K.add (K.mul (vseq K a d m) (vseq K a d n))
          (K.mul (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d)))
            (K.mul (tseq K a d m) (tseq K a d n))))
    (fun k => ?_) (fun k => ?_) ?_ ?_ n
  · show K.mul (K.add K.one K.one) (K.add (K.mul a (vseq K a d (m + k + 1))) (K.neg (K.mul d (vseq K a d (m + k)))))
      = K.add (K.mul a (K.mul (K.add K.one K.one) (vseq K a d (m + k + 1)))) (K.neg (K.mul d (K.mul (K.add K.one K.one) (vseq K a d (m + k)))))
    lib_ring
  · show K.add (K.mul (vseq K a d m) (K.add (K.mul a (vseq K a d (k + 1))) (K.neg (K.mul d (vseq K a d k)))))
          (K.mul (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d)))
            (K.mul (tseq K a d m) (K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k))))))
      = K.add (K.mul a (K.add (K.mul (vseq K a d m) (vseq K a d (k + 1)))
            (K.mul (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d)))
              (K.mul (tseq K a d m) (tseq K a d (k + 1))))))
          (K.neg (K.mul d (K.add (K.mul (vseq K a d m) (vseq K a d k))
            (K.mul (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d)))
              (K.mul (tseq K a d m) (tseq K a d k))))))
    lib_ring
  · show K.mul (K.add K.one K.one) (vseq K a d m)
      = K.add (K.mul (vseq K a d m) (K.add K.one K.one))
          (K.mul (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d)))
            (K.mul (tseq K a d m) K.zero))
    lib_ring
  · show K.mul (K.add K.one K.one) (vseq K a d (m + 1))
      = K.add (K.mul (vseq K a d m) a)
          (K.mul (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d)))
            (K.mul (tseq K a d m) K.one))
    rw [vseq_t K a d (m + 1), vseq_t K a d m]
    show K.mul (K.add K.one K.one) (K.add (K.mul (K.add K.one K.one) (K.add (K.mul a (tseq K a d (m + 1))) (K.neg (K.mul d (tseq K a d m)))))
        (K.neg (K.mul a (tseq K a d (m + 1))))) = _
    lib_ring

/-- **Doubling for v:** v_{2k} = v_k² − 2 d^k. -/
theorem vseq_double (a d : V) (k : Nat) :
    vseq K a d (k + k) = K.add (K.mul (vseq K a d k) (vseq K a d k))
      (K.neg (K.mul (K.add K.one K.one) (LibTlatUpPow.pw K d k))) := by
  rw [vseq_t K a d (k + k), ← tseq_cassini K a d k]
  show K.add (K.mul (K.add K.one K.one) (tseq K a d (k + k + 1))) (K.neg (K.mul a (tseq K a d (k + k)))) = _
  rw [LibTlatTseqId.tseq_double_odd K a d k, tseq_double_v K a d k, vseq_t K a d k]
  show _ = K.add _ (K.neg (K.mul (K.add K.one K.one)
      (K.add (K.mul (tseq K a d (k + 1)) (tseq K a d (k + 1)))
        (K.neg (K.mul (K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k)))) (tseq K a d k))))))
  lib_ring

/-- **d = 0:** t_{k+1}(a, 0) = a^k. -/
theorem tseq_d0 (a : V) : ∀ k, tseq K a K.zero (k + 1) = LibTlatUpPow.pw K a k
  | 0 => rfl
  | k + 1 => by
    show K.add (K.mul a (tseq K a K.zero (k + 1))) (K.neg (K.mul K.zero (tseq K a K.zero k))) = K.mul (LibTlatUpPow.pw K a k) a
    rw [tseq_d0 a k]; lib_ring

/-- **d = 0:** v_{k+1}(a, 0) = a^{k+1}. -/
theorem vseq_d0 (a : V) (k : Nat) : vseq K a K.zero (k + 1) = LibTlatUpPow.pw K a (k + 1) := by
  rw [vseq_t' K a K.zero k, tseq_d0 K a (k + 1)]
  show K.add (LibTlatUpPow.pw K a (k + 1)) (K.neg (K.mul K.zero (tseq K a K.zero k))) = LibTlatUpPow.pw K a (k + 1)
  lib_ring

/-- **a = 1 + d:** v_k = 1 + d^k. -/
theorem vseq_geo (d : V) (k : Nat) : vseq K (K.add K.one d) d k = K.add K.one (LibTlatUpPow.pw K d k) := by
  refine rec_eq K (K.add K.one d) d (vseq K (K.add K.one d) d) (fun k => K.add K.one (LibTlatUpPow.pw K d k))
    (fun k => rfl) (fun k => ?_) ?_ ?_ k
  · show K.add K.one (K.mul (K.mul (LibTlatUpPow.pw K d k) d) d)
      = K.add (K.mul (K.add K.one d) (K.add K.one (K.mul (LibTlatUpPow.pw K d k) d))) (K.neg (K.mul d (K.add K.one (LibTlatUpPow.pw K d k))))
    lib_ring
  · show K.add K.one K.one = K.add K.one K.one; rfl
  · show K.add K.one d = K.add K.one (K.mul K.one d)
    lib_ring
end

end LibTlatVseq2

#print axioms LibTlatVseq2.vseq_add2
#print axioms LibTlatVseq2.vseq_double
#print axioms LibTlatVseq2.tseq_d0
#print axioms LibTlatVseq2.vseq_d0
#print axioms LibTlatVseq2.vseq_geo
