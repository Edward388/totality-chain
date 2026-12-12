/-
  ym/R2a7EndB — T45, G56e-4b5 [T1] (R2a-7e): the end part of the Boole-7 head for G_e = (c·e + e²)·w^e·q^{e²}
  (c = 2S), from R2aEnd.endE and the end-sum bounds of R2a7End.  With ρ = w·q^{2m}, z = w^m·q^{m²},
  P_m = c·m + m², a_m = c + 2m and X₀ = 138 − 192ρ + 64ρ² − 10q (= 64v + 64v² + 10x):
      e1000    1000·E = 1000·P_m·(H0 − X₀) + 1000·a_m·(H1 + 64ρ²) + (H2 − 1)
      elow     0 ≤ c, 0 ≤ ρ ≤ 1, 99 ≤ 100q ≤ 100  ⇒  1000·P_m·(64ρ²·… ) form:
               1000·(−P_m·X₀ + 64·a_m·ρ²) − 1 ≤ 1000·E
      endlow   Σ_{e ≤ 7} CH_e·G_{m+e} = z·E,  so  z·(1000·(64·a_m·ρ² − P_m·X₀) − 1) ≤ 1000·Σ_{e ≤ 7} CH_e·G_{m+e}
  Lean 4 core only, no axioms.
-/
import ym.R2aEnd
import ym.R2a7End
import ym.BDom
import ym.HeatGoodL
import ym.PolyMono
import ym.N0Close

namespace R2a7EndB

open YMChain LibRing LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- P(e) = c·e + e² -/
def Pc (c : R) (e : Nat) : R := K.add (K.mul c (cN K e)) (K.mul (cN K e) (cN K e))

/-- X₀ = 138 − 192ρ + 64ρ² − 10q -/
def X0 (ρ q : R) : R :=
  K.add (K.add (K.add (cN K 138) (K.neg (K.mul (cN K 192) ρ))) (K.mul (cN K 64) (K.mul ρ ρ))) (K.neg (K.mul (cN K 10) q))

def Pm (c : R) (m : Nat) : R := K.add (K.mul c (cN K m)) (K.mul (cN K m) (cN K m))
def am (c : R) (m : Nat) : R := K.add c (K.mul (cN K 2) (cN K m))

set_option maxHeartbeats 0 in
theorem e1000 (c w q : R) (m : Nat) :
    K.mul (cN K 1000) (R2aEnd.E K (Pc K c) w q m)
      = K.add (K.add (K.mul (K.mul (cN K 1000) (Pm K c m))
            (K.add (R2a7End.H0 K (K.mul w (pwR K q (2 * m))) q) (K.neg (X0 K (K.mul w (pwR K q (2 * m))) q))))
          (K.mul (K.mul (cN K 1000) (am K c m))
            (K.add (R2a7End.H1 K (K.mul w (pwR K q (2 * m))) q) (K.mul (cN K 64) (K.mul (K.mul w (pwR K q (2 * m))) (K.mul w (pwR K q (2 * m))))))))
        (K.add (R2a7End.H2 K (K.mul w (pwR K q (2 * m))) q) (K.neg (cN K 1))) := by
  unfold R2aEnd.E Pc Pm am X0 R2a7End.H0 R2a7End.H1 R2a7End.H2
  rw [SU2Char.cN_add K m 0, SU2Char.cN_add K m 1, SU2Char.cN_add K m 2, SU2Char.cN_add K m 3,
    SU2Char.cN_add K m 4, SU2Char.cN_add K m 5, SU2Char.cN_add K m 6, SU2Char.cN_add K m 7]
  generalize K.mul w (pwR K q (2 * m)) = ρ
  rw [show pwR K ρ 1 = ρ from by show K.mul K.one ρ = ρ; lib_ring,
    show pwR K ρ 2 = K.mul ρ ρ from by show K.mul (K.mul K.one ρ) ρ = K.mul ρ ρ; lib_ring,
    show pwR K q 1 = q from by show K.mul K.one q = q; lib_ring]
  generalize cN K m = M
  unfold SU2Char.cN
  ring_z

theorem elow (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (c w q : R) (m : Nat) (hc : O.le K.zero c)
    (a0 : O.le (K.mul (cN K 0) K.one) (K.mul (cN K 1) (K.mul w (pwR K q (2 * m)))))
    (a1 : O.le (K.mul (cN K 1) (K.mul w (pwR K q (2 * m)))) (K.mul (cN K (0 + (0 + 1))) K.one))
    (b0 : O.le (K.mul (cN K 99) K.one) (K.mul (cN K 100) q)) (b1 : O.le (K.mul (cN K 100) q) (K.mul (cN K (99 + (0 + 1))) K.one)) :
    O.le (K.add (K.mul (cN K 1000) (K.add (K.mul (K.mul (cN K 64) (am K c m)) (K.mul (K.mul w (pwR K q (2 * m))) (K.mul w (pwR K q (2 * m)))))
        (K.neg (K.mul (Pm K c m) (X0 K (K.mul w (pwR K q (2 * m))) q))))) (K.neg (cN K 1)))
      (K.mul (cN K 1000) (R2aEnd.E K (Pc K c) w q m)) := by
  have g0 := R2a7End.h0 K O h1 h10 _ q a0 a1 b0 b1
  have g1 := R2a7End.h1 K O h1 h10 _ q a0 a1 b0 b1
  have g2 := R2a7End.h2 K O h1 h10 _ q a0 a1 b0 b1
  rw [e1000 K c w q m]
  have hM := BDom.cnn K O h1 m
  have hP : O.le K.zero (Pm K c m) :=
    HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hc hM) (O.mul_nonneg _ _ hM hM)
  have hA : O.le K.zero (am K c m) := HeatGoodL.add_nn K O _ _ hc (O.mul_nonneg _ _ (BDom.cnn K O h1 2) hM)
  have t0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 1000) hP) g0
  have t1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 1000) hA) g1
  have s := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ t0 t1) g2
  generalize R2a7End.H0 K (K.mul w (pwR K q (2 * m))) q = H0 at s ⊢
  generalize R2a7End.H1 K (K.mul w (pwR K q (2 * m))) q = H1 at s ⊢
  generalize R2a7End.H2 K (K.mul w (pwR K q (2 * m))) q = H2 at s ⊢
  generalize X0 K (K.mul w (pwR K q (2 * m))) q = X at s ⊢
  generalize Pm K c m = P at s ⊢
  generalize am K c m = A at s ⊢
  generalize K.mul w (pwR K q (2 * m)) = ρ at s ⊢
  have l := O.add_le_add _ _ _ _ s (O.le_refl (K.add (K.mul (cN K 1000) (K.add (K.mul (K.mul (cN K 64) A) (K.mul ρ ρ))
    (K.neg (K.mul P X)))) (K.neg (cN K 1))))
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ l (N0Close.le_eq K O _ _ (by lib_ring)))

set_option maxHeartbeats 0 in
theorem endlow (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (c w q : R) (m : Nat) (hc : O.le K.zero c)
    (hz : O.le K.zero (K.mul (pwR K w m) (pwR K q (m * m))))
    (a0 : O.le (K.mul (cN K 0) K.one) (K.mul (cN K 1) (K.mul w (pwR K q (2 * m)))))
    (a1 : O.le (K.mul (cN K 1) (K.mul w (pwR K q (2 * m)))) (K.mul (cN K (0 + (0 + 1))) K.one))
    (b0 : O.le (K.mul (cN K 99) K.one) (K.mul (cN K 100) q)) (b1 : O.le (K.mul (cN K 100) q) (K.mul (cN K (99 + (0 + 1))) K.one)) :
    O.le (K.mul (K.mul (pwR K w m) (pwR K q (m * m)))
        (K.add (K.mul (cN K 1000) (K.add (K.mul (K.mul (cN K 64) (am K c m)) (K.mul (K.mul w (pwR K q (2 * m))) (K.mul w (pwR K q (2 * m)))))
          (K.neg (K.mul (Pm K c m) (X0 K (K.mul w (pwR K q (2 * m))) q))))) (K.neg (cN K 1))))
      (K.mul (cN K 1000)
        (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.neg (cN K 127)) ((R2aDiff.gq K (Pc K c) w q) m))
          (K.mul (cN K 247) ((R2aDiff.gq K (Pc K c) w q) (m + 1)))) (K.mul (K.neg (cN K 219)) ((R2aDiff.gq K (Pc K c) w q) (m + 1 + 1))))
          (K.mul (cN K 163) ((R2aDiff.gq K (Pc K c) w q) (m + 1 + 1 + 1)))) (K.mul (K.neg (cN K 93)) ((R2aDiff.gq K (Pc K c) w q) (m + 1 + 1 + 1 + 1))))
          (K.mul (cN K 37) ((R2aDiff.gq K (Pc K c) w q) (m + 1 + 1 + 1 + 1 + 1)))) (K.mul (K.neg (cN K 9)) ((R2aDiff.gq K (Pc K c) w q) (m + 1 + 1 + 1 + 1 + 1 + 1))))
          (K.mul (cN K 1) ((R2aDiff.gq K (Pc K c) w q) (m + 1 + 1 + 1 + 1 + 1 + 1 + 1))))) := by
  rw [R2aEnd.endE K (Pc K c) w q m]
  have e := elow K O h1 h10 c w q m hc a0 a1 b0 b1
  have t := PolyMono.mul_le_left K O _ _ _ hz e
  refine O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_)
  generalize R2aEnd.E K (Pc K c) w q m = E
  generalize K.mul (pwR K w m) (pwR K q (m * m)) = z
  lib_ring

end R2a7EndB

#print axioms R2a7EndB.e1000
#print axioms R2a7EndB.elow
#print axioms R2a7EndB.endlow
