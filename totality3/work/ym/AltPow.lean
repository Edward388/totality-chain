/-
  ym/AltPow — T45, G56e-4b5 [T1]: closed forms of the symmetric alternating power sums in AltSplit.Sm
  (S_L(f) = f 0 + 2 Σ_{d<L} (−1)^{d+1} f(d+1) = Σ_{|d|≤L} (−1)^d f(|d|)):
      sm_one    S_L(1)  = (−1)^L
      sm_sq     S_L(d²) = (−1)^L · L(L+1)
      sm_c      S_L(c − d²) = (−1)^L (c − L(L+1))
      pl_one    (−1)^L · S_L((L+1)² − d²) = L + 1        (P_L(1) = S: the q → 1 value of the [T1] polynomial)
  Lean 4 core only, no axioms.
-/
import ym.AltSplit

namespace AltPow

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R)

theorem sm_one : ∀ L, AltSplit.Sm K (fun _ => K.one) L = AltSplit.sgn K L
  | 0 => by
    show K.add K.one (K.mul (K.add K.one K.one) K.zero) = K.one
    lib_ring
  | L + 1 => by
    have ih : K.add K.one (K.mul (K.add K.one K.one) (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) K.one) L))
        = AltSplit.sgn K L := sm_one L
    show K.add K.one (K.mul (K.add K.one K.one)
        (K.add (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) K.one) L) (K.mul (AltSplit.sgn K (L + 1)) K.one)))
      = AltSplit.sgn K (L + 1)
    have e : K.add K.one (K.mul (K.add K.one K.one)
        (K.add (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) K.one) L) (K.mul (AltSplit.sgn K (L + 1)) K.one)))
        = K.add (K.add K.one (K.mul (K.add K.one K.one) (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) K.one) L)))
          (K.mul (K.add K.one K.one) (AltSplit.sgn K (L + 1))) := by lib_ring
    rw [e, ih, AltSplit.sgn_succ]
    lib_ring

theorem sm_sq : ∀ L, AltSplit.Sm K (fun d => K.mul (cN K d) (cN K d)) L
    = K.mul (AltSplit.sgn K L) (K.mul (cN K L) (cN K (L + 1)))
  | 0 => by
    show K.add (K.mul K.zero K.zero) (K.mul (K.add K.one K.one) K.zero) = K.mul K.one (K.mul K.zero (cN K 1))
    lib_ring
  | L + 1 => by
    have ih : K.add (K.mul (cN K 0) (cN K 0)) (K.mul (K.add K.one K.one)
        (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (K.mul (cN K (d + 1)) (cN K (d + 1)))) L))
        = K.mul (AltSplit.sgn K L) (K.mul (cN K L) (cN K (L + 1))) := sm_sq L
    show K.add (K.mul (cN K 0) (cN K 0)) (K.mul (K.add K.one K.one)
        (K.add (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (K.mul (cN K (d + 1)) (cN K (d + 1)))) L)
          (K.mul (AltSplit.sgn K (L + 1)) (K.mul (cN K (L + 1)) (cN K (L + 1))))))
      = K.mul (AltSplit.sgn K (L + 1)) (K.mul (cN K (L + 1)) (cN K (L + 1 + 1)))
    have e : K.add (K.mul (cN K 0) (cN K 0)) (K.mul (K.add K.one K.one)
        (K.add (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (K.mul (cN K (d + 1)) (cN K (d + 1)))) L)
          (K.mul (AltSplit.sgn K (L + 1)) (K.mul (cN K (L + 1)) (cN K (L + 1))))))
        = K.add (K.add (K.mul (cN K 0) (cN K 0)) (K.mul (K.add K.one K.one)
            (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (K.mul (cN K (d + 1)) (cN K (d + 1)))) L)))
          (K.mul (K.add K.one K.one) (K.mul (AltSplit.sgn K (L + 1)) (K.mul (cN K (L + 1)) (cN K (L + 1))))) := by
      lib_ring
    rw [e, ih, AltSplit.sgn_succ, show cN K (L + 1 + 1) = K.add K.one (cN K (L + 1)) from rfl,
      show cN K (L + 1) = K.add K.one (cN K L) from rfl]
    generalize AltSplit.sgn K L = t
    generalize cN K L = l
    lib_ring

theorem sm_c (c : R) : ∀ L, AltSplit.Sm K (fun d => K.add c (K.neg (K.mul (cN K d) (cN K d)))) L
    = K.mul (AltSplit.sgn K L) (K.add c (K.neg (K.mul (cN K L) (cN K (L + 1)))))
  | 0 => by
    show K.add (K.add c (K.neg (K.mul K.zero K.zero))) (K.mul (K.add K.one K.one) K.zero)
      = K.mul K.one (K.add c (K.neg (K.mul K.zero (cN K 1))))
    lib_ring
  | L + 1 => by
    have ih : K.add (K.add c (K.neg (K.mul (cN K 0) (cN K 0)))) (K.mul (K.add K.one K.one)
        (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (K.add c (K.neg (K.mul (cN K (d + 1)) (cN K (d + 1)))))) L))
        = K.mul (AltSplit.sgn K L) (K.add c (K.neg (K.mul (cN K L) (cN K (L + 1))))) := sm_c c L
    show K.add (K.add c (K.neg (K.mul (cN K 0) (cN K 0)))) (K.mul (K.add K.one K.one)
        (K.add (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (K.add c (K.neg (K.mul (cN K (d + 1)) (cN K (d + 1)))))) L)
          (K.mul (AltSplit.sgn K (L + 1)) (K.add c (K.neg (K.mul (cN K (L + 1)) (cN K (L + 1))))))))
      = K.mul (AltSplit.sgn K (L + 1)) (K.add c (K.neg (K.mul (cN K (L + 1)) (cN K (L + 1 + 1)))))
    have e : K.add (K.add c (K.neg (K.mul (cN K 0) (cN K 0)))) (K.mul (K.add K.one K.one)
        (K.add (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (K.add c (K.neg (K.mul (cN K (d + 1)) (cN K (d + 1)))))) L)
          (K.mul (AltSplit.sgn K (L + 1)) (K.add c (K.neg (K.mul (cN K (L + 1)) (cN K (L + 1))))))))
        = K.add (K.add (K.add c (K.neg (K.mul (cN K 0) (cN K 0)))) (K.mul (K.add K.one K.one)
            (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (K.add c (K.neg (K.mul (cN K (d + 1)) (cN K (d + 1)))))) L)))
          (K.mul (K.add K.one K.one) (K.mul (AltSplit.sgn K (L + 1)) (K.add c (K.neg (K.mul (cN K (L + 1)) (cN K (L + 1))))))) := by
      lib_ring
    rw [e, ih, AltSplit.sgn_succ, show cN K (L + 1 + 1) = K.add K.one (cN K (L + 1)) from rfl,
      show cN K (L + 1) = K.add K.one (cN K L) from rfl]
    generalize AltSplit.sgn K L = t
    generalize cN K L = l
    lib_ring

theorem pl_one (L : Nat) :
    K.mul (AltSplit.sgn K L)
      (AltSplit.Sm K (fun d => K.add (K.mul (cN K (L + 1)) (cN K (L + 1))) (K.neg (K.mul (cN K d) (cN K d)))) L)
      = cN K (L + 1) := by
  rw [sm_c]
  have s2 := AltSplit.sgn_sq K L
  rw [show cN K (L + 1) = K.add K.one (cN K L) from rfl]
  generalize AltSplit.sgn K L = t at s2 ⊢
  generalize cN K L = l
  have e : K.mul t (K.mul t (K.add (K.mul (K.add K.one l) (K.add K.one l)) (K.neg (K.mul l (K.add K.one l)))))
      = K.mul (K.mul t t) (K.add K.one l) := by lib_ring
  rw [e, s2]
  lib_ring

end AltPow

#print axioms AltPow.sm_one
#print axioms AltPow.sm_sq
#print axioms AltPow.sm_c
#print axioms AltPow.pl_one
