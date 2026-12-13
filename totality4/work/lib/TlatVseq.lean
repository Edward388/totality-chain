/-
  lib/TlatVseq.lean — T46 shared library: the companion (trace) sequence v of t (t_0 = 0, t_1 = 1, t_{k+2} = a t_{k+1} − d t_k,
  lib/TlatUpClosed): v_0 = 2, v_1 = a, v_{k+2} = a v_{k+1} − d v_k, so v_k = α^k + β^k when α + β = a, αβ = d
  (the trace of diag(α, β)^k; t_{k+1} = χ_k is the SU(2)/GL_2 character).
    rec_eq           two sequences with the recursion that agree at 0 and 1 agree everywhere
    vseq_t           v_k = 2 t_{k+1} − a t_k
    vseq_t'          v_{k+1} = t_{k+2} − d t_k
    tseq_double_v    t_{k+k} = t_k v_k
    tseq_add_v       2 t_{m+n} = t_m v_n + v_m t_n
    vseq_pell        v_k² − (a² − 4d) t_k² = 4 d^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTseqId

namespace LibTlatVseq
open DetChain LibRing LibTlatUpClosed LibTlatUpOldComb

section
variable {V : Type} (K : CRing V)

def vseq (a d : V) : Nat → V
  | 0 => K.add K.one K.one
  | 1 => a
  | k + 2 => K.add (K.mul a (vseq a d (k + 1))) (K.neg (K.mul d (vseq a d k)))

theorem rec_eq_pair (a d : V) (f g : Nat → V)
    (hf : ∀ k, f (k + 2) = K.add (K.mul a (f (k + 1))) (K.neg (K.mul d (f k))))
    (hg : ∀ k, g (k + 2) = K.add (K.mul a (g (k + 1))) (K.neg (K.mul d (g k))))
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : ∀ k, f k = g k ∧ f (k + 1) = g (k + 1)
  | 0 => ⟨h0, h1⟩
  | k + 1 => by
    obtain ⟨e0, e1⟩ := rec_eq_pair a d f g hf hg h0 h1 k
    refine ⟨e1, ?_⟩
    show f (k + 2) = g (k + 2)
    rw [hf k, hg k, e0, e1]

/-- **Uniqueness for the recursion.** -/
theorem rec_eq (a d : V) (f g : Nat → V)
    (hf : ∀ k, f (k + 2) = K.add (K.mul a (f (k + 1))) (K.neg (K.mul d (f k))))
    (hg : ∀ k, g (k + 2) = K.add (K.mul a (g (k + 1))) (K.neg (K.mul d (g k))))
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (k : Nat) : f k = g k :=
  (rec_eq_pair K a d f g hf hg h0 h1 k).1

/-- **v_k = 2 t_{k+1} − a t_k.** -/
theorem vseq_t (a d : V) (k : Nat) :
    vseq K a d k = K.add (K.mul (K.add K.one K.one) (tseq K a d (k + 1))) (K.neg (K.mul a (tseq K a d k))) := by
  refine rec_eq K a d (vseq K a d)
    (fun k => K.add (K.mul (K.add K.one K.one) (tseq K a d (k + 1))) (K.neg (K.mul a (tseq K a d k))))
    (fun k => rfl) (fun k => ?_) ?_ ?_ k
  · show K.add (K.mul (K.add K.one K.one) (K.add (K.mul a (tseq K a d (k + 1 + 1))) (K.neg (K.mul d (tseq K a d (k + 1))))))
        (K.neg (K.mul a (tseq K a d (k + 1 + 1))))
      = K.add (K.mul a (K.add (K.mul (K.add K.one K.one) (tseq K a d (k + 1 + 1))) (K.neg (K.mul a (tseq K a d (k + 1))))))
        (K.neg (K.mul d (K.add (K.mul (K.add K.one K.one) (tseq K a d (k + 1))) (K.neg (K.mul a (tseq K a d k))))))
    show K.add (K.mul (K.add K.one K.one) (K.add (K.mul a (K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k))))) (K.neg (K.mul d (tseq K a d (k + 1))))))
        (K.neg (K.mul a (K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k))))))
      = K.add (K.mul a (K.add (K.mul (K.add K.one K.one) (K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k))))) (K.neg (K.mul a (tseq K a d (k + 1))))))
        (K.neg (K.mul d (K.add (K.mul (K.add K.one K.one) (tseq K a d (k + 1))) (K.neg (K.mul a (tseq K a d k))))))
    lib_ring
  · show K.add K.one K.one = K.add (K.mul (K.add K.one K.one) K.one) (K.neg (K.mul a K.zero))
    lib_ring
  · show a = K.add (K.mul (K.add K.one K.one) (K.add (K.mul a K.one) (K.neg (K.mul d K.zero)))) (K.neg (K.mul a K.one))
    lib_ring

/-- **v_{k+1} = t_{k+2} − d t_k.** -/
theorem vseq_t' (a d : V) (k : Nat) :
    vseq K a d (k + 1) = K.add (tseq K a d (k + 2)) (K.neg (K.mul d (tseq K a d k))) := by
  rw [vseq_t K a d (k + 1)]
  show K.add (K.mul (K.add K.one K.one) (K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k)))))
      (K.neg (K.mul a (tseq K a d (k + 1))))
    = K.add (K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k)))) (K.neg (K.mul d (tseq K a d k)))
  lib_ring

/-- **Doubling through v:** t_{k+k} = t_k v_k. -/
theorem tseq_double_v (a d : V) : ∀ k, tseq K a d (k + k) = K.mul (tseq K a d k) (vseq K a d k)
  | 0 => by show K.zero = K.mul K.zero (K.add K.one K.one); lib_ring
  | k + 1 => by
    have e : k + 1 + (k + 1) = k + 1 + k + 1 := rfl
    rw [e, LibTlatTseqId.tseq_double_even K a d k, vseq_t' K a d k]

/-- **Addition through v:** 2 t_{m+n} = t_m v_n + v_m t_n. -/
theorem tseq_add_v (a d : V) (m n : Nat) :
    K.mul (K.add K.one K.one) (tseq K a d (m + n))
      = K.add (K.mul (tseq K a d m) (vseq K a d n)) (K.mul (vseq K a d m) (tseq K a d n)) := by
  refine rec_eq K a d (fun n => K.mul (K.add K.one K.one) (tseq K a d (m + n)))
    (fun n => K.add (K.mul (tseq K a d m) (vseq K a d n)) (K.mul (vseq K a d m) (tseq K a d n)))
    (fun k => ?_) (fun k => ?_) ?_ ?_ n
  · show K.mul (K.add K.one K.one) (K.add (K.mul a (tseq K a d (m + k + 1))) (K.neg (K.mul d (tseq K a d (m + k)))))
      = K.add (K.mul a (K.mul (K.add K.one K.one) (tseq K a d (m + k + 1)))) (K.neg (K.mul d (K.mul (K.add K.one K.one) (tseq K a d (m + k)))))
    lib_ring
  · show K.add (K.mul (tseq K a d m) (K.add (K.mul a (vseq K a d (k + 1))) (K.neg (K.mul d (vseq K a d k)))))
        (K.mul (vseq K a d m) (K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k)))))
      = K.add (K.mul a (K.add (K.mul (tseq K a d m) (vseq K a d (k + 1))) (K.mul (vseq K a d m) (tseq K a d (k + 1)))))
        (K.neg (K.mul d (K.add (K.mul (tseq K a d m) (vseq K a d k)) (K.mul (vseq K a d m) (tseq K a d k)))))
    lib_ring
  · show K.mul (K.add K.one K.one) (tseq K a d m) = K.add (K.mul (tseq K a d m) (K.add K.one K.one)) (K.mul (vseq K a d m) K.zero)
    lib_ring
  · show K.mul (K.add K.one K.one) (tseq K a d (m + 1)) = K.add (K.mul (tseq K a d m) a) (K.mul (vseq K a d m) K.one)
    rw [vseq_t K a d m]; lib_ring

/-- **Pell form:** v_k² − (a² − 4d) t_k² = 4 d^k. -/
theorem vseq_pell (a d : V) (k : Nat) :
    K.add (K.mul (vseq K a d k) (vseq K a d k))
      (K.neg (K.mul (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d)))
        (K.mul (tseq K a d k) (tseq K a d k))))
      = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (LibTlatUpPow.pw K d k) := by
  rw [← tseq_cassini K a d k, vseq_t K a d k]
  show _ = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one))
    (K.add (K.mul (tseq K a d (k + 1)) (tseq K a d (k + 1)))
      (K.neg (K.mul (K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k)))) (tseq K a d k))))
  lib_ring
end

end LibTlatVseq

#print axioms LibTlatVseq.rec_eq_pair
#print axioms LibTlatVseq.rec_eq
#print axioms LibTlatVseq.vseq_t
#print axioms LibTlatVseq.vseq_t'
#print axioms LibTlatVseq.tseq_double_v
#print axioms LibTlatVseq.tseq_add_v
#print axioms LibTlatVseq.vseq_pell
