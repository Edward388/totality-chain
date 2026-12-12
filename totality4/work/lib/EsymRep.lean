/-
  lib/EsymRep.lean — T46 shared library: elementary symmetric sums of a constant list.

    esym_rep    e_k(c, …, c  (n times)) = C(n, k)·c^k
    newton_eq   for a constant list Newton's inequality is an equality: (j+1)(j+2)(m+1)e_je_{j+2} = (j+1)²m e_{j+1}²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonBinom

namespace LibEsymRep
open DetChain LibRing LibNewton LibBinom LibEsymRev

variable {R : Type} (K : CRing R)

theorem esym_rep (c : R) : ∀ (n k : Nat), esym K (List.replicate n c) k = K.mul (castN K (C n k)) (pw K c k)
  | 0, 0 => by show K.one = K.mul (castN K 1) K.one; show K.one = K.mul (K.add K.one K.zero) K.one; lib_ring
  | 0, k + 1 => by show K.zero = K.mul (castN K 0) _; show K.zero = K.mul K.zero _; lib_ring
  | n + 1, 0 => by
    show esym K (c :: List.replicate n c) 0 = K.mul (castN K (C (n + 1) 0)) K.one
    rw [esym_zero, LibBinom.C_zero_right]; show K.one = K.mul (K.add K.one K.zero) K.one; lib_ring
  | n + 1, k + 1 => by
    show K.add (esym K (List.replicate n c) (k + 1)) (K.mul c (esym K (List.replicate n c) k)) = K.mul (castN K (C (n + 1) (k + 1))) (pw K c (k + 1))
    rw [esym_rep c n (k + 1), esym_rep c n k, LibBinom.pascal, LibRingZ.castN_add']
    show _ = K.mul (K.add (castN K (C n k)) (castN K (C n (k + 1)))) (K.mul (pw K c k) c)
    show K.add (K.mul (castN K (C n (k + 1))) (K.mul (pw K c k) c)) (K.mul c (K.mul (castN K (C n k)) (pw K c k))) = _
    lib_ring

/-- **Equality case**: for a constant list, (j+1)(j+2)(m+1) e_j e_{j+2} = (j+1)² m e_{j+1}²  (n = j + 1 + m). -/
theorem newton_eq (c : R) (j m : Nat) :
    K.mul (K.mul (K.mul (castN K (j + 1)) (castN K (j + 2))) (castN K (m + 1)))
        (K.mul (esym K (List.replicate (j + 1 + m) c) j) (esym K (List.replicate (j + 1 + m) c) (j + 2)))
      = K.mul (K.mul (K.mul (castN K (j + 1)) (castN K (j + 1))) (castN K m))
        (K.mul (esym K (List.replicate (j + 1 + m) c) (j + 1)) (esym K (List.replicate (j + 1 + m) c) (j + 1))) := by
  rw [esym_rep, esym_rep, esym_rep]
  cases m with
  | zero =>
    rw [show C (j + 1 + 0) (j + 2) = 0 from LibBinom.C_gt (j + 1) 0]
    show K.mul _ (K.mul _ (K.mul K.zero _)) = K.mul (K.mul _ K.zero) _
    lib_ring
  | succ m' =>
    have ia := LibNewtonBinom.absorb_ring K j (m' + 1)
    have ic := LibNewtonBinom.absorb_ring K (j + 1) m'
    rw [show j + 1 + 1 + m' = j + 1 + (m' + 1) from Nat.succ_add (j + 1) m'] at ic
    change K.mul (castN K (C (j + 1 + (m' + 1)) (j + 1))) (castN K (j + 1))
      = K.mul (K.add K.one (castN K (m' + 1))) (castN K (C (j + 1 + (m' + 1)) j)) at ia
    change K.mul (castN K (C (j + 1 + (m' + 1)) (j + 2))) (K.add K.one (castN K (j + 1)))
      = K.mul (castN K (m' + 1)) (castN K (C (j + 1 + (m' + 1)) (j + 1))) at ic
    change K.mul (K.mul (K.mul (castN K (j + 1)) (K.add K.one (castN K (j + 1)))) (K.add K.one (castN K (m' + 1))))
        (K.mul (K.mul (castN K (C (j + 1 + (m' + 1)) j)) (pw K c j)) (K.mul (castN K (C (j + 1 + (m' + 1)) (j + 2))) (K.mul (K.mul (pw K c j) c) c)))
      = K.mul (K.mul (K.mul (castN K (j + 1)) (castN K (j + 1))) (castN K (m' + 1)))
        (K.mul (K.mul (castN K (C (j + 1 + (m' + 1)) (j + 1))) (K.mul (pw K c j) c)) (K.mul (castN K (C (j + 1 + (m' + 1)) (j + 1))) (K.mul (pw K c j) c)))
    generalize castN K (C (j + 1 + (m' + 1)) j) = a at ia ic ⊢
    generalize castN K (C (j + 1 + (m' + 1)) (j + 1)) = b at ia ic ⊢
    generalize castN K (C (j + 1 + (m' + 1)) (j + 2)) = cc at ia ic ⊢
    generalize castN K (j + 1) = A at ia ic ⊢
    generalize castN K (m' + 1) = M at ia ic ⊢
    generalize pw K c j = P
    lib_lc K [ia, ic] [K.neg (K.mul (K.mul A (K.mul (K.mul P P) (K.mul c c))) (K.mul M b)),
      K.mul (K.mul A (K.mul (K.mul P P) (K.mul c c))) (K.mul (K.add K.one M) a)]

end LibEsymRep

#print axioms LibEsymRep.esym_rep
#print axioms LibEsymRep.newton_eq
