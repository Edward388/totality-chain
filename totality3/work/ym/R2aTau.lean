/-
  ym/R2aTau — T45, G56e-4b5 [T1] (R2a-5): the quadratic τ-Bernstein step on τ ∈ [3, 3 + 2u].
  With Φ(τ) = Φ₀ + Φ₁τ + Φ₂τ² and
      b₀ = Φ(3),  b₁ = b₀ + u(Φ₁ + 6Φ₂),  b₂ = b₀ + 2u(Φ₁ + 6Φ₂) + 4u²Φ₂,
  s = τ − 3, t = 3 + 2u − τ:
      tau_id   4u²·Φ(τ) = b₀t² + 2b₁st + b₂s²
      tau_nn   u > 0, 3 ≤ τ ≤ 3 + 2u, b₀, b₁, b₂ ≥ 0  ⇒  Φ(τ) ≥ 0
  Lean 4 core only, no axioms.
-/
import ym.R2aPos
import ym.RingZ
import ym.BDom
import ym.HeatGoodL

namespace R2aTau

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def phi (P0 P1 P2 τ : R) : R := K.add (K.add P0 (K.mul P1 τ)) (K.mul P2 (K.mul τ τ))

def b0 (P0 P1 P2 : R) : R := phi K P0 P1 P2 (cN K 3)

def b1 (P0 P1 P2 u : R) : R := K.add (b0 K P0 P1 P2) (K.mul u (K.add P1 (K.mul (cN K 6) P2)))

def b2 (P0 P1 P2 u : R) : R :=
  K.add (K.add (b0 K P0 P1 P2) (K.mul (K.mul (cN K 2) u) (K.add P1 (K.mul (cN K 6) P2))))
    (K.mul (K.mul (cN K 4) (K.mul u u)) P2)

theorem tau_id (P0 P1 P2 u τ : R) :
    K.mul (K.mul (cN K 4) (K.mul u u)) (phi K P0 P1 P2 τ)
      = K.add (K.add (K.mul (b0 K P0 P1 P2) (K.mul (K.add (K.add (cN K 3) (K.mul (cN K 2) u)) (K.neg τ))
            (K.add (K.add (cN K 3) (K.mul (cN K 2) u)) (K.neg τ))))
          (K.mul (K.mul (cN K 2) (b1 K P0 P1 P2 u)) (K.mul (K.add τ (K.neg (cN K 3)))
            (K.add (K.add (cN K 3) (K.mul (cN K 2) u)) (K.neg τ)))))
        (K.mul (b2 K P0 P1 P2 u) (K.mul (K.add τ (K.neg (cN K 3))) (K.add τ (K.neg (cN K 3))))) := by
  unfold b2 b1 b0 phi
  unfold SU2Char.cN
  ring_z

theorem tau_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P0 P1 P2 u τ : R) (hu : YMChain.Pos K O u)
    (hs : O.le (cN K 3) τ) (ht : O.le τ (K.add (cN K 3) (K.mul (cN K 2) u)))
    (h0 : O.le K.zero (b0 K P0 P1 P2)) (hb1 : O.le K.zero (b1 K P0 P1 P2 u)) (hb2 : O.le K.zero (b2 K P0 P1 P2 u)) :
    O.le K.zero (phi K P0 P1 P2 τ) := by
  have s0 : O.le K.zero (K.add τ (K.neg (cN K 3))) := BDom.subNN K O _ _ hs
  have t0 : O.le K.zero (K.add (K.add (cN K 3) (K.mul (cN K 2) u)) (K.neg τ)) := BDom.subNN K O _ _ ht
  have c2 := B2Box.cN_nn K O h1 2
  have e1 := O.mul_nonneg _ _ h0 (O.mul_nonneg _ _ t0 t0)
  have e2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ c2 hb1) (O.mul_nonneg _ _ s0 t0)
  have e3 := O.mul_nonneg _ _ hb2 (O.mul_nonneg _ _ s0 s0)
  have sum := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ e1 e2) e3
  rw [← tau_id K P0 P1 P2 u τ] at sum
  exact B2Box.nn_cancel K O _ _ (B2Box.pos_mul K O _ _ (R2aPos.cpos K O h1 h10 3) (B2Box.pos_mul K O _ _ hu hu)) sum

end R2aTau

#print axioms R2aTau.tau_id
#print axioms R2aTau.tau_nn
