/-
  lib/TlatTseqFus.lean — T46 shared library: the SU(2) fusion rule for t (t_0 = 0, t_1 = 1, t_{k+2} = a t_{k+1} − d t_k,
  lib/TlatUpClosed; t_{k+1} = χ_k, the SU(2)/GL_2 character, lib/TlatUpSatake), d'Ocagne's identity and the value at
  a = 1 + d.
    tseq_docagne   t_{m+n} t_{n+1} − t_{m+n+1} t_n = d^n t_m
    fus            fus m 0 = t_{m+1}, fus 0 (n+1) = t_{n+2}, fus (m+1) (n+1) = t_{m+n+3} + d · fus m n
                   (for n ≤ m: Σ_{j ≤ n} d^j t_{m+n+1−2j}, the Clebsch–Gordan series χ_m χ_n = Σ_j d^j χ_{m+n−2j})
    tseq_mul_fus   t_{m+1} t_{n+1} = fus m n    (fusion rule)
    fus_comm       fus m n = fus n m
    tseq_geo       t_{k+1}(1 + d, d) = 1 + d + … + d^k  (geo d k)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpOldComb

namespace LibTlatTseqFus
open DetChain LibRing LibTlatUpClosed LibTlatUpOldComb

section
variable {V : Type} (K : CRing V)

/-- **d'Ocagne's identity.** -/
theorem tseq_docagne (a d : V) (m : Nat) : ∀ n,
    K.add (K.mul (tseq K a d (m + n)) (tseq K a d (n + 1))) (K.neg (K.mul (tseq K a d (m + n + 1)) (tseq K a d n)))
      = K.mul (LibTlatUpPow.pw K d n) (tseq K a d m)
  | 0 => by
    show K.add (K.mul (tseq K a d m) K.one) (K.neg (K.mul (tseq K a d (m + 1)) K.zero)) = K.mul K.one (tseq K a d m)
    lib_ring
  | n + 1 => by
    have ih := tseq_docagne a d m n
    show K.add (K.mul (tseq K a d (m + n + 1)) (K.add (K.mul a (tseq K a d (n + 1))) (K.neg (K.mul d (tseq K a d n)))))
        (K.neg (K.mul (K.add (K.mul a (tseq K a d (m + n + 1))) (K.neg (K.mul d (tseq K a d (m + n))))) (tseq K a d (n + 1))))
      = K.mul (K.mul (LibTlatUpPow.pw K d n) d) (tseq K a d m)
    have e : K.add (K.mul (tseq K a d (m + n + 1)) (K.add (K.mul a (tseq K a d (n + 1))) (K.neg (K.mul d (tseq K a d n)))))
        (K.neg (K.mul (K.add (K.mul a (tseq K a d (m + n + 1))) (K.neg (K.mul d (tseq K a d (m + n))))) (tseq K a d (n + 1))))
      = K.mul d (K.add (K.mul (tseq K a d (m + n)) (tseq K a d (n + 1))) (K.neg (K.mul (tseq K a d (m + n + 1)) (tseq K a d n)))) := by
      lib_ring
    rw [e, ih]; lib_ring

/-- The fusion (Clebsch–Gordan) recursion. -/
def fusN (a d : V) : Nat → Nat → V
  | 0, m => tseq K a d (m + 1)
  | n + 1, 0 => tseq K a d (n + 1 + 1)
  | n + 1, m' + 1 => K.add (tseq K a d (m' + 1 + (n + 1) + 1)) (K.mul d (fusN a d n m'))

/-- fus m n = fusN n m. -/
def fus (a d : V) (m n : Nat) : V := fusN K a d n m

/-- **Fusion rule** t_{m+1} t_{n+1} = fus m n. -/
theorem tseq_mul_fus (a d : V) : ∀ n m, K.mul (tseq K a d (m + 1)) (tseq K a d (n + 1)) = fus K a d m n
  | 0, m => by
    show K.mul (tseq K a d (m + 1)) K.one = tseq K a d (m + 1)
    lib_ring
  | n + 1, 0 => by
    show K.mul K.one (tseq K a d (n + 1 + 1)) = tseq K a d (n + 1 + 1)
    lib_ring
  | n + 1, m' + 1 => by
    show K.mul (tseq K a d (m' + 1 + 1)) (tseq K a d (n + 1 + 1))
      = K.add (tseq K a d (m' + 1 + (n + 1) + 1)) (K.mul d (fus K a d m' n))
    rw [← tseq_mul_fus a d n m', tseq_add K a d (m' + 1) (n + 1)]
    lib_ring

/-- **Symmetry of the fusion recursion.** -/
theorem fus_comm (a d : V) (m n : Nat) : fus K a d m n = fus K a d n m := by
  rw [← tseq_mul_fus K a d n m, ← tseq_mul_fus K a d m n]
  lib_ring

/-- 1 + d + … + d^k. -/
def geo (d : V) : Nat → V
  | 0 => K.one
  | k + 1 => K.add K.one (K.mul d (geo d k))

theorem tseq_geo_pair (d : V) : ∀ k,
    tseq K (K.add K.one d) d (k + 1) = geo K d k ∧ tseq K (K.add K.one d) d (k + 1 + 1) = geo K d (k + 1)
  | 0 => ⟨rfl, by
      show K.add (K.mul (K.add K.one d) K.one) (K.neg (K.mul d K.zero)) = K.add K.one (K.mul d K.one)
      lib_ring⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := tseq_geo_pair d k
    refine ⟨h2, ?_⟩
    show K.add (K.mul (K.add K.one d) (tseq K (K.add K.one d) d (k + 1 + 1))) (K.neg (K.mul d (tseq K (K.add K.one d) d (k + 1))))
      = K.add K.one (K.mul d (geo K d (k + 1)))
    rw [h2, h1]
    show K.add (K.mul (K.add K.one d) (K.add K.one (K.mul d (geo K d k)))) (K.neg (K.mul d (geo K d k)))
      = K.add K.one (K.mul d (K.add K.one (K.mul d (geo K d k))))
    lib_ring

/-- **The value at a = 1 + d** (roots 1 and d): t_{k+1} = 1 + d + … + d^k. -/
theorem tseq_geo (d : V) (k : Nat) : tseq K (K.add K.one d) d (k + 1) = geo K d k :=
  (tseq_geo_pair K d k).1
end

end LibTlatTseqFus

#print axioms LibTlatTseqFus.tseq_docagne
#print axioms LibTlatTseqFus.tseq_mul_fus
#print axioms LibTlatTseqFus.fus_comm
#print axioms LibTlatTseqFus.tseq_geo_pair
#print axioms LibTlatTseqFus.tseq_geo
