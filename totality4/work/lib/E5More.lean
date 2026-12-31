/-
  lib/E5More.lean — T46 shared library, cycle 652 (G449, G452): corollaries for e5.

    e5_five    5×5: e5 = det                    (c5_e5 + CharPolyC.cn)
    e5_small   n < 5 ⇒ e5 = 0                   (CoefMult.c_vanish)
    q4_sc, Q4_sc, e5_sc   e5(λM) = λ⁵ e5(M)      (character twist)
    c_sc5      c₅(λM) = λ⁵ c₅(M)
  Lean 4 core only, no axioms.
-/
import lib.E5Rec

namespace LibE5More
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad LibE4Rec LibE5Rec LibPermRows LibPermRows4 LibD3Rows LibScaleTp

variable {R : Type} (K : CRing R)

theorem e5_five (M : Nat → Nat → R) : e5 K 5 M = LibDet.det K 5 M :=
  (c5_e5 K 5 M).symm.trans (LibCharPolyC.cn K 5 M)

theorem e5_small (n : Nat) (M : Nat → Nat → R) (h : n < 5) : e5 K n M = K.zero :=
  (c5_e5 K n M).symm.trans (LibCoefMult.c_vanish K n M 5 h)

variable (l : R)

theorem q4_sc (M : Nat → Nat → R) (t r s u : Nat) : q4 K (sc K l M) t r s u = K.mul (K.mul (K.mul (K.mul l l) l) l) (q4 K M t r s u) := by
  unfold q4 d4 d3 sc; dsimp only; lib_ring

theorem Q4_sc (M : Nat → Nat → R) (n t : Nat) : Q4 K (sc K l M) n t = K.mul (K.mul (K.mul (K.mul l l) l) l) (Q4 K M n t) := by
  unfold Q4
  refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
  apply sum_ext (toSemi K); intro r
  refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
  apply sum_ext (toSemi K); intro s
  refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
  apply sum_ext (toSemi K); intro u
  rw [q4_sc]; show _ = K.mul _ (K.mul _ (K.mul _ _))
  generalize q4 K M t r s u = a; generalize I K r s = d1; generalize I K s u = d2; lib_ring

theorem e5_sc : ∀ (n : Nat) (M : Nat → Nat → R), e5 K n (sc K l M) = K.mul (K.mul (K.mul (K.mul (K.mul l l) l) l) l) (e5 K n M)
  | 0, _ => by show K.zero = K.mul _ K.zero; lib_ring
  | n + 1, M => by
    show K.add (K.add (e5 K n (sc K l (sh M))) (K.mul (K.mul l (M 0 0)) (e4 K n (sc K l (sh M)))))
        (K.neg (sum (toSemi K) (fun t => K.mul (K.mul l (M 0 (t + 1))) (Q4 K (sc K l M) n t)) (rng n)))
      = K.mul (K.mul (K.mul (K.mul (K.mul l l) l) l) l) (K.add (K.add (e5 K n (sh M)) (K.mul (M 0 0) (e4 K n (sh M))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q4 K M n t)) (rng n))))
    rw [e5_sc n (sh M), LibE4Scale.e4_sc K l n (sh M)]
    have hs : sum (toSemi K) (fun t => K.mul (K.mul l (M 0 (t + 1))) (Q4 K (sc K l M) n t)) (rng n)
        = K.mul (K.mul (K.mul (K.mul (K.mul l l) l) l) l) (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q4 K M n t)) (rng n)) := by
      refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
      apply sum_ext (toSemi K); intro t
      rw [Q4_sc]; show _ = K.mul _ (K.mul _ _)
      generalize Q4 K M n t = a; generalize M 0 (t + 1) = b; lib_ring
    rw [hs]
    generalize e5 K n (sh M) = E5; generalize e4 K n (sh M) = E4; generalize M 0 0 = a
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q4 K M n t)) (rng n) = Y
    lib_ring

theorem c_sc5 (n : Nat) (M : Nat → Nat → R) :
    LibCharPolyC.c K 5 n (sc K l M) = K.mul (K.mul (K.mul (K.mul (K.mul l l) l) l) l) (LibCharPolyC.c K 5 n M) := by
  rw [c5_e5, c5_e5, e5_sc]

end LibE5More

#print axioms LibE5More.e5_five
#print axioms LibE5More.e5_sc
#print axioms LibE5More.c_sc5

#print axioms LibE5More.e5_small
#print axioms LibE5More.q4_sc
#print axioms LibE5More.Q4_sc
