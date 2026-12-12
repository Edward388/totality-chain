/-
  ym/PHead — T45, G56e-4b5 [T1] route (P): the j = 0 tail sequence in the cell variables w = q^{2S}, q (S = σ + 1):
      gj_split   G_e = q^{S²} · p_e · w^e · q^{e²}            (p_e = e(2S + e) = S·2e + e²,  pe_split)
      s_split    0 ≤ A, 0 ≤ A + B  ⇒  0 ≤ S·A + B             (S ≥ 1)
      pw_pwR     LibRing.pw = pwR                             (to read RingD evaluations)
  Lean 4 core only, no axioms.
-/
import ym.PChain

namespace PHead

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_mul (z : R) (a : Nat) : ∀ k, pwR K z (a * k) = pwR K (pwR K z a) k
  | 0 => rfl
  | k + 1 => by
    show pwR K z (a * k + a) = K.mul (pwR K (pwR K z a) k) (pwR K z a)
    rw [GKS.pwR_add, pw_mul z a k]

theorem pw_pwR (x : R) : ∀ n, LibRing.pw K x n = pwR K x n
  | 0 => rfl
  | n + 1 => by
    show K.mul (LibRing.pw K x n) x = K.mul (pwR K x n) x
    rw [pw_pwR x n]

theorem gj_split (q : R) (σ e : Nat) :
    TailJ0.Gj K (T1a.hq K q) σ e
      = K.mul (pwR K q ((σ + 1) * (σ + 1)))
          (K.mul (GConv.pe K σ e) (K.mul (pwR K (pwR K q (2 * (σ + 1))) e) (pwR K q (e * e)))) := by
  rw [TailRatioQ.gj_form]
  have ex : (σ + 1 + e) * (σ + 1 + e) = (σ + 1) * (σ + 1) + ((2 * (σ + 1)) * e + e * e) := by lib_nat
  rw [ex, GKS.pwR_add K q ((σ + 1) * (σ + 1)) ((2 * (σ + 1)) * e + e * e),
    GKS.pwR_add K q ((2 * (σ + 1)) * e) (e * e), pw_mul K q (2 * (σ + 1)) e]
  unfold GConv.pe
  generalize pwR K q ((σ + 1) * (σ + 1)) = P
  generalize pwR K (pwR K q (2 * (σ + 1))) e = W
  generalize pwR K q (e * e) = Z
  lib_ring

theorem pe_split (σ e : Nat) :
    GConv.pe K σ e = K.add (K.mul (cN K (σ + 1)) (K.mul (cN K 2) (cN K e))) (K.mul (cN K e) (cN K e)) := by
  unfold GConv.pe
  lib_ring

theorem s_split (h1 : O.le K.zero K.one) (σ : Nat) (A B : R) (hA : O.le K.zero A) (hAB : O.le K.zero (K.add A B)) :
    O.le K.zero (K.add (K.mul (cN K (σ + 1)) A) B) := by
  rw [show cN K (σ + 1) = K.add K.one (cN K σ) from rfl]
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 σ) hA) hAB) (N0Close.le_eq K O _ _ ?_)
  generalize cN K σ = s
  lib_ring

end PHead

#print axioms PHead.pw_mul
#print axioms PHead.pw_pwR
#print axioms PHead.gj_split
#print axioms PHead.pe_split
#print axioms PHead.s_split
