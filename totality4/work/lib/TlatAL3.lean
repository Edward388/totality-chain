/-
  lib/TlatAL3.lean — T46 shared library: Atkin–Lehner matrices are well defined modulo Gamma_0(N) and multiply.
  W = WQ Q M x y z w = [[Q x, y], [Q M z, Q w]] with Q x w − y M z = 1 (lib/TlatAL).
    gW, gW_mul, gW_det, gW_G0   two choices W, W' for the same Q: g = W' adj(W)/Q is in Gamma_0(QM) and g W = W'
    al_unique                   W' = g W with g ∈ Gamma_0(N)
    al_prod, al_prod_det        N = Q Q' L: W_Q W_{Q'} = WQ (Q Q') L x'' y'' z'' w'' with the Atkin–Lehner condition
    al_mul                      W_Q W_{Q'} = g W_{QQ'} with g ∈ Gamma_0(N) for any Atkin–Lehner W_{QQ'}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatAL

namespace LibTlatAL3
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibGamma0 LibTlatAL

/-- g = W' adj(W) / Q. -/
def gW (Q M x y z w x' y' z' w' : Int) : M2 Int :=
  ⟨sub Z (Z.mul (Z.mul Q x') w) (Z.mul (Z.mul y' M) z), sub Z (Z.mul x y') (Z.mul x' y),
   Z.mul (Z.mul Q M) (sub Z (Z.mul z' w) (Z.mul w' z)), sub Z (Z.mul (Z.mul Q x) w') (Z.mul (Z.mul y M) z')⟩

theorem gW_mul (Q M x y z w x' y' z' w' : Int) (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z) = Z.one) :
    mmul Z (gW Q M x y z w x' y' z' w') (WQ Q M x y z w) = WQ Q M x' y' z' w' := by
  apply m2_ext
  · show _ = Z.mul Q x'
    calc _ = Z.mul (Z.mul Q x') (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z)) := by
            simp only [mmul, gW, WQ]; unfold sub; lib_ring
      _ = _ := by rw [h]; lib_ring
  · show _ = y'
    calc _ = Z.mul y' (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z)) := by
            simp only [mmul, gW, WQ]; unfold sub; lib_ring
      _ = _ := by rw [h]; lib_ring
  · show _ = Z.mul (Z.mul Q M) z'
    calc _ = Z.mul (Z.mul (Z.mul Q M) z') (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z)) := by
            simp only [mmul, gW, WQ]; unfold sub; lib_ring
      _ = _ := by rw [h]; lib_ring
  · show _ = Z.mul Q w'
    calc _ = Z.mul (Z.mul Q w') (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z)) := by
            simp only [mmul, gW, WQ]; unfold sub; lib_ring
      _ = _ := by rw [h]; lib_ring

theorem gW_det (Q M x y z w x' y' z' w' : Int) (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z) = Z.one)
    (h' : sub Z (Z.mul (Z.mul Q x') w') (Z.mul (Z.mul y' M) z') = Z.one) :
    det2 Z (gW Q M x y z w x' y' z' w') = Z.one := by
  calc det2 Z (gW Q M x y z w x' y' z' w')
      = Z.mul (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z)) (sub Z (Z.mul (Z.mul Q x') w') (Z.mul (Z.mul y' M) z')) := by
        simp only [LibHamSplit.det2, gW]; unfold sub; lib_ring
    _ = _ := by rw [h, h']; lib_ring

theorem gW_G0 (Q M x y z w x' y' z' w' : Int) (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z) = Z.one)
    (h' : sub Z (Z.mul (Z.mul Q x') w') (Z.mul (Z.mul y' M) z') = Z.one) :
    G0 Z (Z.mul Q M) (gW Q M x y z w x' y' z' w') :=
  ⟨gW_det Q M x y z w x' y' z' w' h h', ⟨sub Z (Z.mul z' w) (Z.mul w' z), rfl⟩⟩

/-- **Atkin–Lehner matrices for the same Q agree modulo Gamma_0(N).** -/
theorem al_unique (Q M x y z w x' y' z' w' : Int) (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z) = Z.one)
    (h' : sub Z (Z.mul (Z.mul Q x') w') (Z.mul (Z.mul y' M) z') = Z.one) :
    ∃ g : M2 Int, G0 Z (Z.mul Q M) g ∧ WQ Q M x' y' z' w' = mmul Z g (WQ Q M x y z w) :=
  ⟨gW Q M x y z w x' y' z' w', gW_G0 Q M x y z w x' y' z' w' h h', (gW_mul Q M x y z w x' y' z' w' h).symm⟩

/-- **Product of Atkin–Lehner matrices** for N = Q Q' L. -/
theorem al_prod (Q Q' L a b c d a' b' c' d' : Int) :
    mmul Z (WQ Q (Z.mul Q' L) a b c d) (WQ Q' (Z.mul Q L) a' b' c' d')
      = WQ (Z.mul Q Q') L (Z.add (Z.mul a a') (Z.mul (Z.mul b L) c')) (Z.add (Z.mul (Z.mul Q a) b') (Z.mul (Z.mul Q' b) d'))
          (Z.add (Z.mul (Z.mul c Q') a') (Z.mul (Z.mul d Q) c')) (Z.add (Z.mul (Z.mul L c) b') (Z.mul d d')) := by
  apply m2_ext <;> (simp only [mmul, WQ]; lib_ring)

theorem al_prod_det (Q Q' L a b c d a' b' c' d' : Int)
    (h : sub Z (Z.mul (Z.mul Q a) d) (Z.mul (Z.mul b (Z.mul Q' L)) c) = Z.one)
    (h' : sub Z (Z.mul (Z.mul Q' a') d') (Z.mul (Z.mul b' (Z.mul Q L)) c') = Z.one) :
    sub Z (Z.mul (Z.mul (Z.mul Q Q') (Z.add (Z.mul a a') (Z.mul (Z.mul b L) c'))) (Z.add (Z.mul (Z.mul L c) b') (Z.mul d d')))
      (Z.mul (Z.mul (Z.add (Z.mul (Z.mul Q a) b') (Z.mul (Z.mul Q' b) d')) L) (Z.add (Z.mul (Z.mul c Q') a') (Z.mul (Z.mul d Q) c')))
      = Z.one := by
  calc _ = Z.mul (sub Z (Z.mul (Z.mul Q a) d) (Z.mul (Z.mul b (Z.mul Q' L)) c))
          (sub Z (Z.mul (Z.mul Q' a') d') (Z.mul (Z.mul b' (Z.mul Q L)) c')) := by unfold sub; lib_ring
    _ = _ := by rw [h, h']; lib_ring

/-- **W_Q W_{Q'} = g W_{QQ'}** with g ∈ Gamma_0(Q Q' L), for any Atkin–Lehner matrix W_{QQ'}. -/
theorem al_mul (Q Q' L a b c d a' b' c' d' x y z w : Int)
    (h : sub Z (Z.mul (Z.mul Q a) d) (Z.mul (Z.mul b (Z.mul Q' L)) c) = Z.one)
    (h' : sub Z (Z.mul (Z.mul Q' a') d') (Z.mul (Z.mul b' (Z.mul Q L)) c') = Z.one)
    (h'' : sub Z (Z.mul (Z.mul (Z.mul Q Q') x) w) (Z.mul (Z.mul y L) z) = Z.one) :
    ∃ g : M2 Int, G0 Z (Z.mul (Z.mul Q Q') L) g ∧
      mmul Z (WQ Q (Z.mul Q' L) a b c d) (WQ Q' (Z.mul Q L) a' b' c' d') = mmul Z g (WQ (Z.mul Q Q') L x y z w) := by
  rw [al_prod]
  exact al_unique (Z.mul Q Q') L x y z w _ _ _ _ h'' (al_prod_det Q Q' L a b c d a' b' c' d' h h')

end LibTlatAL3

#print axioms LibTlatAL3.gW_mul
#print axioms LibTlatAL3.gW_det
#print axioms LibTlatAL3.gW_G0
#print axioms LibTlatAL3.al_unique
#print axioms LibTlatAL3.al_prod
#print axioms LibTlatAL3.al_prod_det
#print axioms LibTlatAL3.al_mul
