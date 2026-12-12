/-
  ym/T1a — T45, G56e-4b5 (T1a): for h(d) = q^{d²} (0 ≤ q ≤ 1) and G_e = −φ_S(S+e) = ((S+e)² − S²)q^{(S+e)²}
  (TailJ0.Gj, S = σ+1), the Boole K = 3 head is at least G_1/4:
      t1a   0 ≤ 9G_1 − 5G_2 + G_3
  (G_2 = (4S+4)Pw, G_3 = (6S+9)Pw²q², P = q^{(S+1)²}, w = q^{2S+3} ≤ q²; T1aCore.core2 for S ≥ 2, core1 for S = 1.)
  Lean 4 core only, no axioms.
-/
import ym.T1aCore
import ym.TailJ0
import ym.DiagFullDec

namespace T1a

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- h(d) = q^{d²} -/
def hq (q : R) (d : Nat) : R := pwR K q (d * d)

theorem t1a (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one)
    (σ : Nat) :
    O.le K.zero (K.add (K.add (K.mul (cN K 9) (TailJ0.Gj K (hq K q) σ 1))
      (K.neg (K.mul (cN K 5) (TailJ0.Gj K (hq K q) σ 2)))) (TailJ0.Gj K (hq K q) σ 3)) := by
  have x2 : (σ + 1 + 2) * (σ + 1 + 2) = (σ + 1 + 1) * (σ + 1 + 1) + (2 * (σ + 1) + 3) := by lib_nat
  have x3 : (σ + 1 + 3) * (σ + 1 + 3) = (σ + 1 + 1) * (σ + 1 + 1) + ((2 * (σ + 1) + 3) + ((2 * (σ + 1) + 3) + 2)) := by
    lib_nat
  have g1 : TailJ0.Gj K (hq K q) σ 1 = K.neg (K.mul (K.add (K.mul (cN K (σ + 1)) (cN K (σ + 1)))
      (K.neg (K.mul (K.add (cN K (σ + 1)) (cN K 1)) (K.add (cN K (σ + 1)) (cN K 1)))))
      (pwR K q ((σ + 1 + 1) * (σ + 1 + 1)))) := by
    unfold TailJ0.Gj TailLin.phi hq
    rw [cN_add K (σ + 1) 1]
  have g2 : TailJ0.Gj K (hq K q) σ 2 = K.neg (K.mul (K.add (K.mul (cN K (σ + 1)) (cN K (σ + 1)))
      (K.neg (K.mul (K.add (cN K (σ + 1)) (cN K 2)) (K.add (cN K (σ + 1)) (cN K 2)))))
      (K.mul (pwR K q ((σ + 1 + 1) * (σ + 1 + 1))) (pwR K q (2 * (σ + 1) + 3)))) := by
    unfold TailJ0.Gj TailLin.phi hq
    rw [cN_add K (σ + 1) 2, x2, GKS.pwR_add K q ((σ + 1 + 1) * (σ + 1 + 1)) (2 * (σ + 1) + 3)]
  have g3 : TailJ0.Gj K (hq K q) σ 3 = K.neg (K.mul (K.add (K.mul (cN K (σ + 1)) (cN K (σ + 1)))
      (K.neg (K.mul (K.add (cN K (σ + 1)) (cN K 3)) (K.add (cN K (σ + 1)) (cN K 3)))))
      (K.mul (pwR K q ((σ + 1 + 1) * (σ + 1 + 1)))
        (K.mul (pwR K q (2 * (σ + 1) + 3)) (K.mul (pwR K q (2 * (σ + 1) + 3)) (pwR K q 2))))) := by
    unfold TailJ0.Gj TailLin.phi hq
    rw [cN_add K (σ + 1) 3, x3, GKS.pwR_add K q ((σ + 1 + 1) * (σ + 1 + 1)) ((2 * (σ + 1) + 3) + ((2 * (σ + 1) + 3) + 2)),
      GKS.pwR_add K q (2 * (σ + 1) + 3) ((2 * (σ + 1) + 3) + 2), GKS.pwR_add K q (2 * (σ + 1) + 3) 2]
  have hP := BDom.pwN K O h1 q hq0 ((σ + 1 + 1) * (σ + 1 + 1))
  have hw0 := BDom.pwN K O h1 q hq0 (2 * (σ + 1) + 3)
  have hw1 := BDom.pwL K O q hq0 hq1 (2 * (σ + 1) + 3)
  -- w = q^{2S+3} ≤ q² = pwR q 2
  have hwq : O.le (pwR K q (2 * (σ + 1) + 3)) (pwR K q 2) := by
    have e : 2 * (σ + 1) + 3 = 2 + (2 * (σ + 1) + 1) := by lib_nat
    rw [e, GKS.pwR_add K q 2 (2 * (σ + 1) + 1)]
    have m := O.mul_le_mul_right _ _ (pwR K q 2) (BDom.pwL K O q hq0 hq1 (2 * (σ + 1) + 1)) (BDom.pwN K O h1 q hq0 2)
    rw [K.one_mul, K.mul_comm] at m
    exact m
  rw [g1, g2, g3]
  generalize pwR K q ((σ + 1 + 1) * (σ + 1 + 1)) = P at hP ⊢
  generalize pwR K q (2 * (σ + 1) + 3) = w at hw0 hw1 hwq ⊢
  generalize pwR K q 2 = q2 at hwq ⊢
  cases σ with
  | zero =>
    have c := T1aCore.core1 K O h1 h10 w q2 hw0 hw1 hwq
    refine O.le_trans _ _ _ (O.mul_nonneg _ _ hP c) (N0Close.le_eq K O _ _ ?_)
    generalize hs1 : cN K (0 + 1) = s1
    have e1 : s1 = K.one := by rw [← hs1]; show K.add K.one K.zero = K.one; lib_ring
    rw [e1]
    unfold SU2Char.cN; ring_z
  | succ k =>
    have hs : O.le (cN K 2) (cN K (k + 1 + 1)) := by
      rw [show k + 1 + 1 = 2 + k by lib_nat, cN_add K 2 k]
      exact BTail3.le_add_nn K O _ _ _ rfl (BDom.cnn K O h1 k)
    have c := T1aCore.core2 K O h1 (cN K (k + 1 + 1)) w q2 hs hw0 hw1 hwq
    refine O.le_trans _ _ _ (O.mul_nonneg _ _ hP c) (N0Close.le_eq K O _ _ ?_)
    generalize cN K (k + 1 + 1) = s
    unfold SU2Char.cN; ring_z

end T1a

#print axioms T1a.t1a
