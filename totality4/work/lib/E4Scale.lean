/-
  lib/E4Scale.lean — T46 shared library, cycle 632 (G412): scalar multiples of the x⁴ coefficient.

  Any commutative ring:
    q_sc, Q3_sc   q(λM) = λ³ q(M), Q3(λM) = λ³ Q3(M)
    e4_sc         e4(λM) = λ⁴ e4(M)                (character twist)
  Lean 4 core only, no axioms.
-/
import lib.E4Dsum

namespace LibE4Scale
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad LibE3Rec LibE4Rec LibPermRows LibScaleTp

variable {R : Type} (K : CRing R) (l : R)

theorem q_sc (M : Nat → Nat → R) (t r s : Nat) : q K (sc K l M) t r s = K.mul (K.mul (K.mul l l) l) (q K M t r s) := by
  unfold q d3 sc; dsimp only; lib_ring

theorem Q3_sc (M : Nat → Nat → R) (n t : Nat) : Q3 K (sc K l M) n t = K.mul (K.mul (K.mul l l) l) (Q3 K M n t) := by
  unfold Q3
  refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
  apply sum_ext (toSemi K); intro r
  refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
  apply sum_ext (toSemi K); intro s
  rw [q_sc]; show _ = K.mul _ (K.mul _ _)
  generalize q K M t r s = a; generalize indK (toSemi K) (decide (r < s)) = d; lib_ring

theorem e4_sc : ∀ (n : Nat) (M : Nat → Nat → R), e4 K n (sc K l M) = K.mul (K.mul (K.mul (K.mul l l) l) l) (e4 K n M)
  | 0, _ => by show K.zero = K.mul _ K.zero; lib_ring
  | n + 1, M => by
    show K.add (K.add (e4 K n (sc K l (sh M))) (K.mul (K.mul l (M 0 0)) (e3 K n (sc K l (sh M)))))
        (K.neg (sum (toSemi K) (fun t => K.mul (K.mul l (M 0 (t + 1))) (Q3 K (sc K l M) n t)) (rng n)))
      = K.mul (K.mul (K.mul (K.mul l l) l) l) (K.add (K.add (e4 K n (sh M)) (K.mul (M 0 0) (e3 K n (sh M))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n))))
    rw [e4_sc n (sh M), e3_sc K l n (sh M)]
    have hs : sum (toSemi K) (fun t => K.mul (K.mul l (M 0 (t + 1))) (Q3 K (sc K l M) n t)) (rng n)
        = K.mul (K.mul (K.mul (K.mul l l) l) l) (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n)) := by
      refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
      apply sum_ext (toSemi K); intro t
      rw [Q3_sc]; show _ = K.mul _ (K.mul _ _)
      generalize Q3 K M n t = a; generalize M 0 (t + 1) = b; lib_ring
    rw [hs]
    generalize e4 K n (sh M) = E4; generalize e3 K n (sh M) = E3; generalize M 0 0 = a
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n) = Y
    lib_ring

end LibE4Scale

#print axioms LibE4Scale.e4_sc

#print axioms LibE4Scale.q_sc
#print axioms LibE4Scale.Q3_sc
