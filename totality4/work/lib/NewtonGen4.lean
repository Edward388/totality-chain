/-
  lib/NewtonGen4.lean — T46 shared library, cycle 646 (G410c = G397): Newton k = 4 for general n.

  Any commutative ring, M any n×n, p_k = tr M^k (P = MM):
    newton4     tr(P·P) = c₁·tr(P·M) − e₂·tr P + e₃·c₁ − 4e₄    (e₂, e₃, e₄ = CharQuad/E3Rec/E4Rec recursions)
    newton4_c   p₄ = c₁p₃ − c₂p₂ + c₃p₁ − 4c₄                  (CharPolyC.c names)
  Lean 4 core only, no axioms.
-/
import lib.Q3Form

namespace LibNewtonGen4
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad LibE3Rec LibE4Rec LibNewtonGen3 LibTr4 LibQ3Form

variable {R : Type} (K : CRing R)

def four : R := K.add (K.add (K.add K.one K.one) K.one) K.one

theorem newton4 : ∀ (n : Nat) (M : Nat → Nat → R),
    trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n M M) (mmul (toSemi K) n M M))
      = K.add (K.add (K.add (K.mul (trace (toSemi K) n M) (trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n M M) M)))
          (K.neg (K.mul (e2 K n M) (trace (toSemi K) n (mmul (toSemi K) n M M)))))
          (K.mul (e3 K n M) (trace (toSemi K) n M)))
          (K.neg (K.mul (four K) (e4 K n M)))
  | 0, _ => by
    show K.zero = K.add (K.add (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero))) (K.mul K.zero K.zero)) (K.neg (K.mul (four K) K.zero))
    lib_ring
  | n + 1, M => by
    have h4 := tr4_succ K n M
    have h3 := tr3_succ K n M
    have h2 := LibNewtonGen2.trmm_succ K n M
    have hN := newton4 n (sh M)
    have hN3 := newton3 K n (sh M)
    have hN2 := LibNewtonGen2.newton2 K n (sh M)
    have etr : trace (toSemi K) (n + 1) M = K.add (M 0 0) (trace (toSemi K) n (sh M)) := LibDetKernel.sum_split0 K n _
    have ee2 : e2 K (n + 1) M = K.add (K.add (e2 K n (sh M)) (K.mul (M 0 0) (trace (toSemi K) n (sh M)))) (K.neg (sbc K n M)) := rfl
    have ee3 : e3 K (n + 1) M = K.add (K.add (e3 K n (sh M)) (K.mul (M 0 0) (e2 K n (sh M))))
        (K.neg (K.add (K.mul (sbc K n M) (trace (toSemi K) n (sh M))) (K.neg (bNc K n M)))) := by
      show K.add (K.add (e3 K n (sh M)) (K.mul (M 0 0) (e2 K n (sh M))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
          (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M))) (K.neg (Nc K n M t)))) (rng n))) = _
      rw [ey]
    have ee4 : e4 K (n + 1) M = K.add (K.add (e4 K n (sh M)) (K.mul (M 0 0) (e3 K n (sh M))))
        (K.neg (K.add (K.mul (sbc K n M) (e2 K n (sh M))) (K.neg (K.add (K.mul (bNc K n M) (trace (toSemi K) n (sh M))) (K.neg (w2 K n M)))))) := by
      show K.add (K.add (e4 K n (sh M)) (K.mul (M 0 0) (e3 K n (sh M)))) (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n))) = _
      rw [sumQ3]
    show trace (toSemi K) (n + 1) (mmul (toSemi K) (n + 1) (P K n M) (P K n M)) = _
    rw [h4, h3, h2, hN, hN3, hN2, etr, ee2, ee3, ee4]
    unfold four
    rw [show sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n) = sbc K n M from rfl]
    generalize e4 K n (sh M) = E4; generalize e3 K n (sh M) = E3; generalize e2 K n (sh M) = E2
    generalize trace (toSemi K) n (sh M) = T; generalize sbc K n M = s; generalize bNc K n M = w1
    generalize w2 K n M = w2v; generalize M 0 0 = a
    lib_ring

/-- **p₄ = c₁p₃ − c₂p₂ + c₃p₁ − 4c₄** (any n). -/
theorem newton4_c (n : Nat) (M : Nat → Nat → R) :
    trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n M M) (mmul (toSemi K) n M M))
      = K.add (K.add (K.add (K.mul (LibCharPolyC.c K 1 n M) (trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n M M) M)))
          (K.neg (K.mul (LibCharPolyC.c K 2 n M) (trace (toSemi K) n (mmul (toSemi K) n M M)))))
          (K.mul (LibCharPolyC.c K 3 n M) (LibCharPolyC.c K 1 n M)))
          (K.neg (K.mul (four K) (LibCharPolyC.c K 4 n M))) := by
  rw [LibCharPolyC.c1, LibCharPolyC.c2, c3_e3, c4_e4]; exact newton4 K n M

end LibNewtonGen4

#print axioms LibNewtonGen4.newton4
#print axioms LibNewtonGen4.newton4_c
