/-
  lib/TlatVDvd.lean — T46 shared library: divisibility and substitutions for the trace sequence v
  (v_0 = 2, v_1 = a, v_{k+2} = a v_{k+1} − d v_k; lib/TlatVseq), the companion of lib/TlatTseqId for t.
    vseq_step2     v_{j+4} = v_2 v_{j+2} − d² v_j        (the step of length 2)
    vseq_odd       v_{2j+1} = v_1 · gseq j = a · gseq j   (gseq by its own recursion)
    vseq_odd_dvd   v_{m(2j+1)} = v_m · gseq j (v_m, d^m)  (v_m divides v at odd multiples of m)
    vseq_neg       v_k(−a, d) = (−1)^k v_k(a, d)
    vseq_scale     v_k(l a, l² d) = l^k v_k(a, d)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatVcomp

namespace LibTlatVDvd
open DetChain LibRing LibTlatUpClosed LibTlatVseq

section
variable {V : Type} (K : CRing V)

/-- **Step of length 2 for v.** -/
theorem vseq_step2 (a d : V) (j : Nat) :
    vseq K a d (j + 4) = K.add (K.mul (vseq K a d 2) (vseq K a d (j + 2)))
      (K.neg (K.mul (K.mul d d) (vseq K a d j))) := by
  have h := LibTlatVcomp.vseq_step K a d 2 j
  have e1 : 2 + 2 + j = j + 4 := by lib_nat
  have e2 : 2 + j = j + 2 := by lib_nat
  rw [e1, e2] at h
  refine h.trans ?_
  show K.add (K.mul (vseq K a d 2) (vseq K a d (j + 2)))
      (K.neg (K.mul (K.mul (K.mul K.one d) d) (vseq K a d j))) = _
  lib_ring

/-- The quotient v_{2j+1} / v_1, by its own recursion. -/
def gseq (a d : V) : Nat → V
  | 0 => K.one
  | 1 => K.add (K.mul a a) (K.neg (K.add (K.add d d) d))
  | j + 2 => K.add (K.mul (vseq K a d 2) (gseq a d (j + 1))) (K.neg (K.mul (K.mul d d) (gseq a d j)))

theorem vseq_odd_pair (a d : V) : ∀ j,
    vseq K a d (2 * j + 1) = K.mul a (gseq K a d j)
      ∧ vseq K a d (2 * (j + 1) + 1) = K.mul a (gseq K a d (j + 1))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show a = K.mul a K.one
      lib_ring
    · show K.add (K.mul a (vseq K a d 2)) (K.neg (K.mul d (vseq K a d 1)))
        = K.mul a (K.add (K.mul a a) (K.neg (K.add (K.add d d) d)))
      show K.add (K.mul a (K.add (K.mul a a) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d a)) = _
      lib_ring
  | j + 1 => by
    obtain ⟨h0, h1⟩ := vseq_odd_pair a d j
    refine ⟨h1, ?_⟩
    have e : 2 * (j + 2) + 1 = 2 * j + 1 + 4 := by lib_nat
    have e2 : 2 * j + 1 + 2 = 2 * (j + 1) + 1 := by lib_nat
    rw [e, vseq_step2 K a d (2 * j + 1), e2, h0, h1]
    show _ = K.mul a (K.add (K.mul (vseq K a d 2) (gseq K a d (j + 1))) (K.neg (K.mul (K.mul d d) (gseq K a d j))))
    lib_ring

/-- **v_1 divides v at odd indices.** -/
theorem vseq_odd (a d : V) (j : Nat) : vseq K a d (2 * j + 1) = K.mul a (gseq K a d j) :=
  (vseq_odd_pair K a d j).1

/-- **v_m divides v at odd multiples of m.** -/
theorem vseq_odd_dvd (a d : V) (m j : Nat) :
    vseq K a d (m * (2 * j + 1)) = K.mul (vseq K a d m) (gseq K (vseq K a d m) (LibTlatUpPow.pw K d m) j) := by
  rw [LibTlatVcomp.vseq_comp K a d m (2 * j + 1)]
  exact vseq_odd K (vseq K a d m) (LibTlatUpPow.pw K d m) j

/-- **Sign change a ↦ −a.** -/
theorem vseq_neg (a d : V) : ∀ k,
    vseq K (K.neg a) d k = K.mul (LibTlatUpPow.pw K (K.neg K.one) k) (vseq K a d k)
      ∧ vseq K (K.neg a) d (k + 1) = K.mul (LibTlatUpPow.pw K (K.neg K.one) (k + 1)) (vseq K a d (k + 1))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.add K.one K.one = K.mul K.one (K.add K.one K.one)
      lib_ring
    · show K.neg a = K.mul (K.mul K.one (K.neg K.one)) a
      lib_ring
  | k + 1 => by
    obtain ⟨h0, h1⟩ := vseq_neg a d k
    refine ⟨h1, ?_⟩
    show K.add (K.mul (K.neg a) (vseq K (K.neg a) d (k + 1))) (K.neg (K.mul d (vseq K (K.neg a) d k)))
      = K.mul (K.mul (K.mul (LibTlatUpPow.pw K (K.neg K.one) k) (K.neg K.one)) (K.neg K.one))
          (K.add (K.mul a (vseq K a d (k + 1))) (K.neg (K.mul d (vseq K a d k))))
    rw [h0, h1]
    show K.add (K.mul (K.neg a) (K.mul (K.mul (LibTlatUpPow.pw K (K.neg K.one) k) (K.neg K.one)) (vseq K a d (k + 1))))
        (K.neg (K.mul d (K.mul (LibTlatUpPow.pw K (K.neg K.one) k) (vseq K a d k)))) = _
    lib_ring

/-- **Scaling (twisting) of v.** -/
theorem vseq_scale (a d l : V) : ∀ k,
    vseq K (K.mul l a) (K.mul (K.mul l l) d) k = K.mul (LibTlatUpPow.pw K l k) (vseq K a d k)
      ∧ vseq K (K.mul l a) (K.mul (K.mul l l) d) (k + 1) = K.mul (LibTlatUpPow.pw K l (k + 1)) (vseq K a d (k + 1))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.add K.one K.one = K.mul K.one (K.add K.one K.one)
      lib_ring
    · show K.mul l a = K.mul (K.mul K.one l) a
      lib_ring
  | k + 1 => by
    obtain ⟨h0, h1⟩ := vseq_scale a d l k
    refine ⟨h1, ?_⟩
    show K.add (K.mul (K.mul l a) (vseq K (K.mul l a) (K.mul (K.mul l l) d) (k + 1)))
        (K.neg (K.mul (K.mul (K.mul l l) d) (vseq K (K.mul l a) (K.mul (K.mul l l) d) k)))
      = K.mul (K.mul (K.mul (LibTlatUpPow.pw K l k) l) l)
          (K.add (K.mul a (vseq K a d (k + 1))) (K.neg (K.mul d (vseq K a d k))))
    rw [h0, h1]
    show K.add (K.mul (K.mul l a) (K.mul (K.mul (LibTlatUpPow.pw K l k) l) (vseq K a d (k + 1))))
        (K.neg (K.mul (K.mul (K.mul l l) d) (K.mul (LibTlatUpPow.pw K l k) (vseq K a d k)))) = _
    lib_ring
end

end LibTlatVDvd

#print axioms LibTlatVDvd.vseq_step2
#print axioms LibTlatVDvd.vseq_odd_pair
#print axioms LibTlatVDvd.vseq_odd
#print axioms LibTlatVDvd.vseq_odd_dvd
#print axioms LibTlatVDvd.vseq_neg
#print axioms LibTlatVDvd.vseq_scale
