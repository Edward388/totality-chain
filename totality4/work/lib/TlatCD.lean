/-
  lib/TlatCD.lean — T46 shared library: the Christoffel–Darboux identity for t (t_0 = 0, t_1 = 1, t_{k+2} = a t_{k+1} − d t_k,
  lib/TlatUpClosed) in the variable a, for general d, with its difference quotient and confluent case.
    cds           S_0 = 1, S_{n+1} = d S_n + t_{n+2}(a) t_{n+2}(b), that is S_n = Σ_{k ≤ n} d^{n−k} t_{k+1}(a) t_{k+1}(b)
    cd            (a − b) S_n(a, b) = t_{n+2}(a) t_{n+1}(b) − t_{n+1}(a) t_{n+2}(b)
    cd_zero       if t_{n+2}(a) = t_{n+2}(b) = 0 then (a − b) S_n(a, b) = 0   (orthogonality at two zeros)
    tseq_diff     t_k(a) − t_k(b) = (a − b) q_k(a, b), q by its own recursion
    cd_conf       S_n(a, a) = t'_{n+2} t_{n+1} − t'_{n+1} t_{n+2}, t'_k = q_k(a, a) the derivative in a
    cds_comm      S_n(a, b) = S_n(b, a)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpClosed

namespace LibTlatCD
open DetChain LibRing LibTlatUpClosed

section
variable {V : Type} (K : CRing V)

/-- The weighted sum Σ_{k ≤ n} d^{n−k} t_{k+1}(a) t_{k+1}(b), by its recursion. -/
def cds (a b d : V) : Nat → V
  | 0 => K.one
  | n + 1 => K.add (K.mul d (cds a b d n)) (K.mul (tseq K a d (n + 2)) (tseq K b d (n + 2)))

/-- **Christoffel–Darboux identity for general d.** -/
theorem cd (a b d : V) : ∀ n, K.mul (K.add a (K.neg b)) (cds K a b d n)
    = K.add (K.mul (tseq K a d (n + 2)) (tseq K b d (n + 1))) (K.neg (K.mul (tseq K a d (n + 1)) (tseq K b d (n + 2))))
  | 0 => by
    show K.mul (K.add a (K.neg b)) K.one
      = K.add (K.mul (K.add (K.mul a K.one) (K.neg (K.mul d K.zero))) K.one)
          (K.neg (K.mul K.one (K.add (K.mul b K.one) (K.neg (K.mul d K.zero)))))
    lib_ring
  | n + 1 => by
    have ih := cd a b d n
    show K.mul (K.add a (K.neg b)) (K.add (K.mul d (cds K a b d n)) (K.mul (tseq K a d (n + 2)) (tseq K b d (n + 2))))
      = K.add (K.mul (K.add (K.mul a (tseq K a d (n + 2))) (K.neg (K.mul d (tseq K a d (n + 1))))) (tseq K b d (n + 2)))
          (K.neg (K.mul (tseq K a d (n + 2)) (K.add (K.mul b (tseq K b d (n + 2))) (K.neg (K.mul d (tseq K b d (n + 1)))))))
    have e : K.mul (K.add a (K.neg b)) (K.add (K.mul d (cds K a b d n)) (K.mul (tseq K a d (n + 2)) (tseq K b d (n + 2))))
        = K.add (K.mul d (K.mul (K.add a (K.neg b)) (cds K a b d n)))
            (K.mul (K.add a (K.neg b)) (K.mul (tseq K a d (n + 2)) (tseq K b d (n + 2)))) := by lib_ring
    rw [e, ih]; lib_ring

/-- **Orthogonality at two zeros of t_{n+2}.** -/
theorem cd_zero (a b d : V) (n : Nat) (ha : tseq K a d (n + 2) = K.zero) (hb : tseq K b d (n + 2) = K.zero) :
    K.mul (K.add a (K.neg b)) (cds K a b d n) = K.zero := by
  rw [cd K a b d n, ha, hb]; lib_ring

/-- **Symmetry of the sum.** -/
theorem cds_comm (a b d : V) : ∀ n, cds K a b d n = cds K b a d n
  | 0 => rfl
  | n + 1 => by
    show K.add (K.mul d (cds K a b d n)) (K.mul (tseq K a d (n + 2)) (tseq K b d (n + 2)))
      = K.add (K.mul d (cds K b a d n)) (K.mul (tseq K b d (n + 2)) (tseq K a d (n + 2)))
    rw [cds_comm a b d n]; lib_ring

/-- The difference quotient of t_k in a. -/
def dq (a b d : V) : Nat → V
  | 0 => K.zero
  | 1 => K.zero
  | k + 2 => K.add (tseq K a d (k + 1)) (K.add (K.mul b (dq a b d (k + 1))) (K.neg (K.mul d (dq a b d k))))

theorem tseq_diff_pair (a b d : V) : ∀ k,
    tseq K a d k = K.add (tseq K b d k) (K.mul (K.add a (K.neg b)) (dq K a b d k))
      ∧ tseq K a d (k + 1) = K.add (tseq K b d (k + 1)) (K.mul (K.add a (K.neg b)) (dq K a b d (k + 1)))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.zero = K.add K.zero (K.mul (K.add a (K.neg b)) K.zero)
      lib_ring
    · show K.one = K.add K.one (K.mul (K.add a (K.neg b)) K.zero)
      lib_ring
  | k + 1 => by
    obtain ⟨h0, h1⟩ := tseq_diff_pair a b d k
    refine ⟨h1, ?_⟩
    show K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k)))
      = K.add (K.add (K.mul b (tseq K b d (k + 1))) (K.neg (K.mul d (tseq K b d k))))
          (K.mul (K.add a (K.neg b)) (K.add (tseq K a d (k + 1))
            (K.add (K.mul b (dq K a b d (k + 1))) (K.neg (K.mul d (dq K a b d k))))))
    rw [h0, h1]; lib_ring

/-- **Difference quotient:** a − b divides t_k(a) − t_k(b). -/
theorem tseq_diff (a b d : V) (k : Nat) :
    K.add (tseq K a d k) (K.neg (tseq K b d k)) = K.mul (K.add a (K.neg b)) (dq K a b d k) := by
  rw [(tseq_diff_pair K a b d k).1]; lib_ring

/-- **Confluent Christoffel–Darboux identity.** -/
theorem cd_conf (a d : V) : ∀ n, cds K a a d n
    = K.add (K.mul (dq K a a d (n + 2)) (tseq K a d (n + 1))) (K.neg (K.mul (dq K a a d (n + 1)) (tseq K a d (n + 2))))
  | 0 => by
    show K.one = K.add (K.mul (K.add K.one (K.add (K.mul a K.zero) (K.neg (K.mul d K.zero)))) K.one)
      (K.neg (K.mul K.zero (K.add (K.mul a K.one) (K.neg (K.mul d K.zero)))))
    lib_ring
  | n + 1 => by
    show K.add (K.mul d (cds K a a d n)) (K.mul (tseq K a d (n + 2)) (tseq K a d (n + 2)))
      = K.add (K.mul (K.add (tseq K a d (n + 2)) (K.add (K.mul a (dq K a a d (n + 2))) (K.neg (K.mul d (dq K a a d (n + 1))))))
            (tseq K a d (n + 2)))
          (K.neg (K.mul (dq K a a d (n + 2)) (K.add (K.mul a (tseq K a d (n + 2))) (K.neg (K.mul d (tseq K a d (n + 1)))))))
    rw [cd_conf a d n]; lib_ring
end

end LibTlatCD

#print axioms LibTlatCD.cd
#print axioms LibTlatCD.cd_zero
#print axioms LibTlatCD.cds_comm
#print axioms LibTlatCD.tseq_diff_pair
#print axioms LibTlatCD.tseq_diff
#print axioms LibTlatCD.cd_conf
