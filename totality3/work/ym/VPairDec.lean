/-
  ym/VPairDec — T45, G56e-4b5f (a): the paired decrease as a quadratic in t = M − S with (Z, W) coefficients.
  For A = VCond.A a b (even member), A′ = VCond.A a′ b′ (odd partner), U = Z·W² (W = Z^M):
      E(M) = A(M) + U·[A′(M+1) − A(M+1)] − U²·A′(M+2)            (U² = Z²W⁴; caller supplies Z^{2M+1}, Z^{4M+4})
           = E0 + E1·t + E2·t²,   M = S + t                                         (expand)
  and 0 ≤ E0, E1, E2 ⇒ 0 ≤ E(M)                                                    (pair_nn)
  Lean 4 core only, no axioms.
-/
import ym.VCond

namespace VPairDec

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def E (a b a' b' U V : R) (M : Nat) : R :=
  K.add (K.add (VCond.A K a b M) (K.mul U (K.add (VCond.A K a' b' (M + 1)) (K.neg (VCond.A K a b (M + 1))))))
    (K.neg (K.mul V (VCond.A K a' b' (M + 2))))

def E0 (a b a' b' U V : R) (S : Nat) : R := E K a b a' b' U V S

def E1 (a b a' b' U V : R) (S : Nat) : R :=
  K.add (K.add (K.mul (cN K (2 * S)) a) (K.mul U (K.add (K.mul (cN K (2 * (S + 1))) a') (K.neg (K.mul (cN K (2 * (S + 1))) a)))))
    (K.neg (K.mul V (K.mul (cN K (2 * (S + 2))) a')))

def E2 (a b a' b' U V : R) : R :=
  K.add (K.add a (K.mul U (K.add a' (K.neg a)))) (K.neg (K.mul V a'))

theorem expand (a b a' b' U V : R) (S t : Nat) :
    E K a b a' b' U V (S + t) = K.add (K.add (E0 K a b a' b' U V S) (K.mul (E1 K a b a' b' U V S) (cN K t)))
      (K.mul (E2 K a b a' b' U V) (K.mul (cN K t) (cN K t))) := by
  unfold E0 E1 E2 E VCond.A
  rw [show S + t + 1 = (S + 1) + t by lib_nat, show S + t + 2 = (S + 2) + t by lib_nat,
    show 2 * S = S + S by lib_nat, show 2 * (S + 1) = (S + 1) + (S + 1) by lib_nat,
    show 2 * (S + 2) = (S + 2) + (S + 2) by lib_nat,
    SU2Char.cN_add K S t, SU2Char.cN_add K (S + 1) t, SU2Char.cN_add K (S + 2) t,
    SU2Char.cN_add K S S, SU2Char.cN_add K (S + 1) (S + 1), SU2Char.cN_add K (S + 2) (S + 2)]
  generalize cN K S = s; generalize cN K (S + 1) = s1; generalize cN K (S + 2) = s2
  generalize cN K t = τ
  lib_ring

theorem pair_nn (a b a' b' U V : R) (S t : Nat) (h1 : O.le K.zero K.one)
    (h0 : O.le K.zero (E0 K a b a' b' U V S)) (hE1 : O.le K.zero (E1 K a b a' b' U V S))
    (hE2 : O.le K.zero (E2 K a b a' b' U V)) :
    O.le K.zero (E K a b a' b' U V (S + t)) := by
  rw [expand]
  have ct := BDom.cnn K O h1 t
  have p1 := O.mul_nonneg _ _ hE1 ct
  have p2 := O.mul_nonneg _ _ hE2 (O.mul_nonneg _ _ ct ct)
  have s1 := O.add_le_add _ _ _ _ h0 p1
  rw [K.zero_add] at s1
  have s2 := O.add_le_add _ _ _ _ s1 p2
  rw [K.zero_add] at s2
  exact s2

end VPairDec

#print axioms VPairDec.expand
#print axioms VPairDec.pair_nn
