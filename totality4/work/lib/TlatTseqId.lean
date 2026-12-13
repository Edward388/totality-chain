/-
  lib/TlatTseqId.lean — T46 shared library: further identities of t (t_0 = 0, t_1 = 1, t_{k+2} = a t_{k+1} − d t_k,
  lib/TlatUpClosed; t_{k+1} = χ_k, the SU(2)/GL_2 character, lib/TlatUpSatake).
    tseq_double_odd   t_{2k+1} = t_{k+1}² − d t_k²
    tseq_double_even  t_{2k+2} = t_{k+1} (t_{k+2} − d t_k)
    tseq_dvd          t_{(k+1) m} = r · t_{k+1} for an explicit r (tseq_quot)
    tseq_scale        t_{k+1}(λ a, λ² d) = λ^k t_{k+1}(a, d)
    tseq_neg          t_{k+1}(−a, d) = (−1)^k t_{k+1}(a, d)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpOldComb

namespace LibTlatTseqId
open DetChain LibRing LibTlatUpClosed LibTlatUpOldComb

section
variable {V : Type} (K : CRing V)

theorem tseq_double_odd (a d : V) (k : Nat) :
    tseq K a d (k + k + 1) = K.add (K.mul (tseq K a d (k + 1)) (tseq K a d (k + 1)))
      (K.neg (K.mul d (K.mul (tseq K a d k) (tseq K a d k)))) :=
  tseq_add K a d k k

theorem tseq_double_even (a d : V) (k : Nat) :
    tseq K a d (k + 1 + k + 1) = K.mul (tseq K a d (k + 1))
      (K.add (tseq K a d (k + 1 + 1)) (K.neg (K.mul d (tseq K a d k)))) := by
  rw [tseq_add K a d (k + 1) k]; lib_ring

/-- The explicit quotient t_{(k+1) m} / t_{k+1}. -/
def tseq_quot (a d : V) (k : Nat) : Nat → V
  | 0 => K.zero
  | m + 1 => K.add (tseq K a d ((k + 1) * m + 1)) (K.neg (K.mul d (K.mul (tseq_quot a d k m) (tseq K a d k))))

/-- **Divisibility t_{k+1} ∣ t_{(k+1) m}.** -/
theorem tseq_dvd (a d : V) (k : Nat) : ∀ m, tseq K a d ((k + 1) * m) = K.mul (tseq_quot K a d k m) (tseq K a d (k + 1))
  | 0 => by show K.zero = K.mul K.zero (tseq K a d (k + 1)); lib_ring
  | m + 1 => by
    show tseq K a d ((k + 1) * m + k + 1) = _
    rw [tseq_add K a d ((k + 1) * m) k, tseq_dvd a d k m]
    show _ = K.mul (K.add (tseq K a d ((k + 1) * m + 1)) (K.neg (K.mul d (K.mul (tseq_quot K a d k m) (tseq K a d k)))))
      (tseq K a d (k + 1))
    lib_ring

/-- **Scaling (twisting) of t.** -/
theorem tseq_scale (a d l : V) : ∀ k,
    tseq K (K.mul l a) (K.mul (K.mul l l) d) (k + 1) = K.mul (LibTlatUpPow.pw K l k) (tseq K a d (k + 1))
      ∧ K.mul l (tseq K (K.mul l a) (K.mul (K.mul l l) d) k) = K.mul (LibTlatUpPow.pw K l k) (tseq K a d k)
  | 0 => ⟨by show K.one = K.mul K.one K.one; lib_ring, by show K.mul l K.zero = K.mul K.one K.zero; lib_ring⟩
  | k + 1 => by
    obtain ⟨h1, h0⟩ := tseq_scale a d l k
    refine ⟨?_, ?_⟩
    · show K.add (K.mul (K.mul l a) (tseq K (K.mul l a) (K.mul (K.mul l l) d) (k + 1)))
          (K.neg (K.mul (K.mul (K.mul l l) d) (tseq K (K.mul l a) (K.mul (K.mul l l) d) k)))
        = K.mul (K.mul (LibTlatUpPow.pw K l k) l) (K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k))))
      have e : K.mul (K.mul (K.mul l l) d) (tseq K (K.mul l a) (K.mul (K.mul l l) d) k)
          = K.mul (K.mul l d) (K.mul l (tseq K (K.mul l a) (K.mul (K.mul l l) d) k)) := by lib_ring
      rw [e, h0, h1]; lib_ring
    · show K.mul l (tseq K (K.mul l a) (K.mul (K.mul l l) d) (k + 1)) = K.mul (K.mul (LibTlatUpPow.pw K l k) l) (tseq K a d (k + 1))
      rw [h1]; lib_ring

/-- **Sign change a ↦ −a.** -/
theorem tseq_neg (a d : V) (k : Nat) :
    tseq K (K.neg a) d (k + 1) = K.mul (LibTlatUpPow.pw K (K.neg K.one) k) (tseq K a d (k + 1)) := by
  have ea : K.neg a = K.mul (K.neg K.one) a := by lib_ring
  have ed : d = K.mul (K.mul (K.neg K.one) (K.neg K.one)) d := by lib_ring
  have h := (tseq_scale K a d (K.neg K.one) k).1
  rw [← ed, ← ea] at h
  exact h
end

end LibTlatTseqId

#print axioms LibTlatTseqId.tseq_double_odd
#print axioms LibTlatTseqId.tseq_double_even
#print axioms LibTlatTseqId.tseq_dvd
#print axioms LibTlatTseqId.tseq_scale
#print axioms LibTlatTseqId.tseq_neg
