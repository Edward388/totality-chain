/-
  lib/TlatVcomp.lean — T46 shared library: steps of length n and the composition law for t and its trace sequence v
  (t_0 = 0, t_1 = 1, v_0 = 2, v_1 = a, both with x_{k+2} = a x_{k+1} − d x_k; lib/TlatUpClosed, lib/TlatVseq), and the
  closed Clebsch–Gordan sum for general d (lib/ChebComp, lib/ChebCG treat d = 1).
    tseq_step    t_{n+n+j} = v_n t_{n+j} − d^n t_j
    vseq_step    v_{n+n+j} = v_n v_{n+j} − d^n v_j
    tseq_comp    t_{n m}(a, d) = t_m(v_n, d^n) · t_n(a, d)
    vseq_comp    v_{n m}(a, d) = v_m(v_n, d^n)
    tseq_cg      t_{n+r+1} t_{n+1} = Σ_{j ≤ n} d^j t_{r+1+2(n−j)}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatVseq2
import lib.TlatTseqFus

namespace LibTlatVcomp
open DetChain LibRing LibTlatUpClosed LibTlatUpOldComb LibTlatVseq

section
variable {V : Type} (K : CRing V)

/-- **Steps of length n for t:** t_{2n+j} = v_n t_{n+j} − d^n t_j. -/
theorem tseq_step (a d : V) (n j : Nat) :
    tseq K a d (n + n + j) = K.add (K.mul (vseq K a d n) (tseq K a d (n + j)))
      (K.neg (K.mul (LibTlatUpPow.pw K d n) (tseq K a d j))) := by
  refine rec_eq K a d (fun j => tseq K a d (n + n + j))
    (fun j => K.add (K.mul (vseq K a d n) (tseq K a d (n + j))) (K.neg (K.mul (LibTlatUpPow.pw K d n) (tseq K a d j))))
    (fun k => rfl) (fun k => ?_) ?_ ?_ j
  · show K.add (K.mul (vseq K a d n) (K.add (K.mul a (tseq K a d (n + k + 1))) (K.neg (K.mul d (tseq K a d (n + k))))))
        (K.neg (K.mul (LibTlatUpPow.pw K d n) (K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k))))))
      = K.add (K.mul a (K.add (K.mul (vseq K a d n) (tseq K a d (n + k + 1))) (K.neg (K.mul (LibTlatUpPow.pw K d n) (tseq K a d (k + 1))))))
        (K.neg (K.mul d (K.add (K.mul (vseq K a d n) (tseq K a d (n + k))) (K.neg (K.mul (LibTlatUpPow.pw K d n) (tseq K a d k))))))
    lib_ring
  · show tseq K a d (n + n) = K.add (K.mul (vseq K a d n) (tseq K a d n)) (K.neg (K.mul (LibTlatUpPow.pw K d n) K.zero))
    rw [tseq_double_v K a d n]; lib_ring
  · show tseq K a d (n + n + 1) = K.add (K.mul (vseq K a d n) (tseq K a d (n + 1))) (K.neg (K.mul (LibTlatUpPow.pw K d n) K.one))
    rw [LibTlatTseqId.tseq_double_odd K a d n, ← tseq_cassini K a d n, vseq_t K a d n]
    show _ = K.add _ (K.neg (K.mul (K.add (K.mul (tseq K a d (n + 1)) (tseq K a d (n + 1)))
        (K.neg (K.mul (K.add (K.mul a (tseq K a d (n + 1))) (K.neg (K.mul d (tseq K a d n)))) (tseq K a d n)))) K.one))
    lib_ring

/-- **Steps of length n for v:** v_{2n+j} = v_n v_{n+j} − d^n v_j. -/
theorem vseq_step (a d : V) (n j : Nat) :
    vseq K a d (n + n + j) = K.add (K.mul (vseq K a d n) (vseq K a d (n + j)))
      (K.neg (K.mul (LibTlatUpPow.pw K d n) (vseq K a d j))) := by
  have h0 := tseq_step K a d n j
  have h1 : tseq K a d (n + n + j + 1) = K.add (K.mul (vseq K a d n) (tseq K a d (n + j + 1)))
      (K.neg (K.mul (LibTlatUpPow.pw K d n) (tseq K a d (j + 1)))) := tseq_step K a d n (j + 1)
  rw [vseq_t K a d (n + n + j), vseq_t K a d (n + j), vseq_t K a d j, h0, h1]
  lib_ring

/-- **Composition law for t:** t_{n m}(a, d) = t_m(v_n, d^n) t_n(a, d). -/
theorem tseq_comp (a d : V) (n m : Nat) :
    tseq K a d (n * m) = K.mul (tseq K (vseq K a d n) (LibTlatUpPow.pw K d n) m) (tseq K a d n) := by
  refine rec_eq K (vseq K a d n) (LibTlatUpPow.pw K d n) (fun m => tseq K a d (n * m))
    (fun m => K.mul (tseq K (vseq K a d n) (LibTlatUpPow.pw K d n) m) (tseq K a d n)) (fun k => ?_) (fun k => ?_) ?_ ?_ m
  · show tseq K a d (n * k + n + n) = K.add (K.mul (vseq K a d n) (tseq K a d (n * k + n)))
      (K.neg (K.mul (LibTlatUpPow.pw K d n) (tseq K a d (n * k))))
    have e1 : n * k + n + n = n + n + n * k := by lib_nat
    have e2 : n * k + n = n + n * k := by lib_nat
    rw [e1, e2]; exact tseq_step K a d n (n * k)
  · show K.mul (K.add (K.mul (vseq K a d n) (tseq K (vseq K a d n) (LibTlatUpPow.pw K d n) (k + 1)))
        (K.neg (K.mul (LibTlatUpPow.pw K d n) (tseq K (vseq K a d n) (LibTlatUpPow.pw K d n) k)))) (tseq K a d n) = _
    lib_ring
  · show K.zero = K.mul K.zero (tseq K a d n)
    lib_ring
  · show tseq K a d (0 + n) = K.mul K.one (tseq K a d n)
    rw [Nat.zero_add]; lib_ring

/-- **Composition law for v:** v_{n m}(a, d) = v_m(v_n, d^n). -/
theorem vseq_comp (a d : V) (n m : Nat) :
    vseq K a d (n * m) = vseq K (vseq K a d n) (LibTlatUpPow.pw K d n) m := by
  refine rec_eq K (vseq K a d n) (LibTlatUpPow.pw K d n) (fun m => vseq K a d (n * m))
    (fun m => vseq K (vseq K a d n) (LibTlatUpPow.pw K d n) m) (fun k => ?_) (fun k => rfl) rfl ?_ m
  · show vseq K a d (n * k + n + n) = K.add (K.mul (vseq K a d n) (vseq K a d (n * k + n)))
      (K.neg (K.mul (LibTlatUpPow.pw K d n) (vseq K a d (n * k))))
    have e1 : n * k + n + n = n + n + n * k := by lib_nat
    have e2 : n * k + n = n + n * k := by lib_nat
    rw [e1, e2]; exact vseq_step K a d n (n * k)
  · show vseq K a d (0 + n) = vseq K a d n
    rw [Nat.zero_add]

/-- Σ_{j ≤ n} g j. -/
def ssum (g : Nat → V) : Nat → V
  | 0 => g 0
  | n + 1 => K.add (g 0) (ssum (fun j => g (j + 1)) n)

theorem ssum_mul (c : V) : ∀ (n : Nat) (g h : Nat → V), (∀ j, h j = K.mul c (g j)) → ssum K h n = K.mul c (ssum K g n)
  | 0, _, _, e => e 0
  | n + 1, g, h, e => by
    show K.add (h 0) (ssum K (fun j => h (j + 1)) n) = K.mul c (K.add (g 0) (ssum K (fun j => g (j + 1)) n))
    rw [ssum_mul c n (fun j => g (j + 1)) (fun j => h (j + 1)) (fun j => e (j + 1)), e 0]; lib_ring

/-- **Clebsch–Gordan sum for general d:** t_{n+r+1} t_{n+1} = Σ_{j ≤ n} d^j t_{r+1+2(n−j)}. -/
theorem tseq_cg (a d : V) (r : Nat) : ∀ n, K.mul (tseq K a d (n + r + 1)) (tseq K a d (n + 1))
    = ssum K (fun j => K.mul (LibTlatUpPow.pw K d j) (tseq K a d (r + 1 + 2 * (n - j)))) n
  | 0 => by
    show K.mul (tseq K a d (0 + r + 1)) K.one = K.mul K.one (tseq K a d (r + 1))
    rw [Nat.zero_add]; lib_ring
  | n + 1 => by
    have hs := ssum_mul K d n (fun j => K.mul (LibTlatUpPow.pw K d j) (tseq K a d (r + 1 + 2 * (n - j))))
      (fun j => K.mul (LibTlatUpPow.pw K d (j + 1)) (tseq K a d (r + 1 + 2 * (n + 1 - (j + 1)))))
      (fun j => by
        show K.mul (K.mul (LibTlatUpPow.pw K d j) d) (tseq K a d (r + 1 + 2 * (n + 1 - (j + 1)))) = _
        rw [Nat.succ_sub_succ_eq_sub n j]; lib_ring)
    show _ = K.add (K.mul K.one (tseq K a d (r + 1 + 2 * (n + 1))))
      (ssum K (fun j => K.mul (LibTlatUpPow.pw K d (j + 1)) (tseq K a d (r + 1 + 2 * (n + 1 - (j + 1))))) n)
    rw [hs, ← tseq_cg a d r n]
    have e1 : n + 1 + r + 1 = n + r + 1 + 1 := by lib_nat
    have e2 : r + 1 + 2 * (n + 1) = n + r + 1 + (n + 1) + 1 := by lib_nat
    rw [e1, e2, tseq_add K a d (n + r + 1) (n + 1)]
    lib_ring
end

end LibTlatVcomp

#print axioms LibTlatVcomp.tseq_step
#print axioms LibTlatVcomp.vseq_step
#print axioms LibTlatVcomp.tseq_comp
#print axioms LibTlatVcomp.vseq_comp
#print axioms LibTlatVcomp.ssum_mul
#print axioms LibTlatVcomp.tseq_cg
