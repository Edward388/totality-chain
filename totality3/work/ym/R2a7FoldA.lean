/-
  ym/R2a7FoldA — T45, G56e-4b5 [T1] (R2a-7h, step h3): the folded lower bounds of α and P = u·α + 2x·β, with all
  ingredients abstract (E = 10⁶·σ^{N+1}, M = (tl·u)·c²·PH, F = (tl·u)²·c²·(th·u)):
      alpha_f   WQ ≤ σ·wq, E·R1 ≤ R1H, 0 ≤ z·PH ≤ Zf (z_f), (tl·u)c²·Qs ≤ QsH, 0 ≤ QsH  ⇒
                M·(64000·10⁶σ^N·WQ − 2000·R1H) − E·(Zf·QsH) ≤ E·M·α,   α = 64000·wq − 2000·R1 − z·Qs
      alpha0_f  same with QsH ≤ 0  ⇒  (tl·u)c²·(64000·10⁶σ^N·WQ − 2000·R1H) ≤ E·((tl·u)c²)·α
      p_f       64256x ≤ 64000u, F·Q0 ≤ Q0H, QPH = u(tl·u)(th·u)·QsH + 2x·Q0H ≥ 0  ⇒
                F·PH·((64000u − 64256x)·10⁶σ^N·WQ − 2000(u·R1H + x·R2H)) − E·(Zf·QPH) ≤ E·(F·PH)·(u·α + 2x·β)
      p0_f      QPH ≤ 0  ⇒  F·((64000u − 64256x)·10⁶σ^N·WQ − 2000(u·R1H + x·R2H)) ≤ E·F·(u·α + 2x·β)
      selim     0 < x, u ≤ 2x·S, 0 ≤ α, 0 ≤ u·α + 2x·β  ⇒  0 ≤ S·α + β
  (β = −32128·wq − 1000·R2 − z·Q0).  Lean 4 core only, no axioms.
-/
import ym.R2a7FoldQ
import ym.R2aPos
import ym.SU2CharExp

namespace R2a7FoldA

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def alR (wq R1 z Qs : R) : R :=
  K.add (K.add (K.mul (cN K 64000) wq) (K.neg (K.mul (cN K 2000) R1))) (K.neg (K.mul z Qs))
def beR (wq R2 z Q0 : R) : R :=
  K.add (K.add (K.neg (K.mul (cN K 32128) wq)) (K.neg (K.mul (cN K 1000) R2))) (K.neg (K.mul z Q0))
def A0 (σ WQ R1H : R) (N : Nat) : R :=
  K.add (K.mul (cN K 64000) (K.mul (cN K 1000000) (K.mul (pwR K σ N) WQ))) (K.neg (K.mul (cN K 2000) R1H))
def P0 (σ u x WQ R1H R2H : R) (N : Nat) : R :=
  K.add (K.mul (K.add (K.mul (cN K 64000) u) (K.neg (K.mul (cN K 64256) x))) (K.mul (cN K 1000000) (K.mul (pwR K σ N) WQ)))
    (K.neg (K.mul (cN K 2000) (K.add (K.mul u R1H) (K.mul x R2H))))

set_option maxHeartbeats 0 in
theorem alpha_f (h1 : O.le K.zero K.one) (σ wq WQ R1 R1H z Qs QsH PH T Zf : R) (N : Nat) (hσ0 : O.le K.zero σ)
    (hT : O.le K.zero T) (hPH : O.le K.zero PH) (hwq : O.le WQ (K.mul σ wq))
    (hR1 : O.le (K.mul (K.mul (cN K 1000000) (pwR K σ (N + 1))) R1) R1H)
    (hzP0 : O.le K.zero (K.mul z PH)) (hzP : O.le (K.mul z PH) Zf)
    (hQs : O.le (K.mul T Qs) QsH) (hQ0 : O.le K.zero QsH) :
    O.le (K.add (K.mul (K.mul T PH) (A0 K σ WQ R1H N)) (K.neg (K.mul (K.mul (cN K 1000000) (pwR K σ (N + 1))) (K.mul Zf QsH))))
      (K.mul (K.mul (K.mul (cN K 1000000) (pwR K σ (N + 1))) (K.mul T PH)) (alR K wq R1 z Qs)) := by
  have hE : O.le K.zero (K.mul (cN K 1000000) (pwR K σ (N + 1))) := O.mul_nonneg _ _ (BDom.cnn K O h1 _) (AreaLower.pw_nn K O σ hσ0 h1 _)
  have hEN : O.le K.zero (K.mul (cN K 64000) (K.mul (cN K 1000000) (pwR K σ N))) :=
    O.mul_nonneg _ _ (BDom.cnn K O h1 _) (O.mul_nonneg _ _ (BDom.cnn K O h1 _) (AreaLower.pw_nn K O σ hσ0 h1 _))
  have a := PolyMono.mul_le_left K O _ _ _ hEN hwq
  have b := R2aAbs.negle K O _ _ (PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 2000) hR1)
  have c := O.add_le_add _ _ _ _ a b
  have d := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ hT hPH) c
  have e := R2aAbs.negle K O _ _ (PolyMono.mul_le_left K O _ _ _ hE
    (O.le_trans _ _ _ (PolyMono.mul_le_left K O _ _ _ hzP0 hQs) (O.mul_le_mul_right _ _ _ hzP hQ0)))
  have s := O.add_le_add _ _ _ _ d e
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · unfold A0
    generalize pwR K σ N = P
    generalize cN K 64000 = a1
    generalize cN K 1000000 = a2
    generalize cN K 2000 = a3
    lib_ring
  · unfold alR
    rw [show pwR K σ (N + 1) = K.mul (pwR K σ N) σ from rfl]
    generalize pwR K σ N = P
    generalize cN K 64000 = a1
    generalize cN K 1000000 = a2
    generalize cN K 2000 = a3
    lib_ring

set_option maxHeartbeats 0 in
theorem alpha0_f (h1 : O.le K.zero K.one) (σ wq WQ R1 R1H z Qs QsH T : R) (N : Nat) (hσ0 : O.le K.zero σ)
    (hT : O.le K.zero T) (hwq : O.le WQ (K.mul σ wq))
    (hR1 : O.le (K.mul (K.mul (cN K 1000000) (pwR K σ (N + 1))) R1) R1H)
    (hz0 : O.le K.zero z) (hQs : O.le (K.mul T Qs) QsH) (hQ0 : O.le QsH K.zero) :
    O.le (K.mul T (A0 K σ WQ R1H N))
      (K.mul (K.mul (K.mul (cN K 1000000) (pwR K σ (N + 1))) T) (alR K wq R1 z Qs)) := by
  have hE : O.le K.zero (K.mul (cN K 1000000) (pwR K σ (N + 1))) := O.mul_nonneg _ _ (BDom.cnn K O h1 _) (AreaLower.pw_nn K O σ hσ0 h1 _)
  have hEN : O.le K.zero (K.mul (cN K 64000) (K.mul (cN K 1000000) (pwR K σ N))) :=
    O.mul_nonneg _ _ (BDom.cnn K O h1 _) (O.mul_nonneg _ _ (BDom.cnn K O h1 _) (AreaLower.pw_nn K O σ hσ0 h1 _))
  have a := PolyMono.mul_le_left K O _ _ _ hEN hwq
  have b := R2aAbs.negle K O _ _ (PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 2000) hR1)
  have d := PolyMono.mul_le_left K O _ _ _ hT (O.add_le_add _ _ _ _ a b)
  -- −E·z·(T·Qs) ≥ 0
  have zq : O.le (K.mul z (K.mul T Qs)) K.zero :=
    O.le_trans _ _ _ (PolyMono.mul_le_left K O _ _ _ hz0 (O.le_trans _ _ _ hQs hQ0)) (N0Close.le_eq K O _ _ (by lib_ring))
  have e := PolyMono.mul_le_left K O _ _ _ hE zq
  have e' := R2aAbs.negle K O _ _ e
  have s := O.add_le_add _ _ _ _ d e'
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · unfold A0
    generalize pwR K σ N = P
    generalize cN K 64000 = a1
    generalize cN K 1000000 = a2
    generalize cN K 2000 = a3
    lib_ring
  · unfold alR
    rw [show pwR K σ (N + 1) = K.mul (pwR K σ N) σ from rfl]
    generalize pwR K σ N = P
    generalize cN K 64000 = a1
    generalize cN K 1000000 = a2
    generalize cN K 2000 = a3
    lib_ring

set_option maxHeartbeats 0 in
theorem p_f (h1 : O.le K.zero K.one) (σ u x wq WQ R1 R1H R2 R2H z Qs QsH Q0 Q0H PH T F G Zf : R) (N : Nat)
    (hσ0 : O.le K.zero σ) (hu0 : O.le K.zero u) (hx0 : O.le K.zero x) (hF : O.le K.zero F) (hPH : O.le K.zero PH)
    (hG : O.le K.zero G) (hFG : K.mul G T = F)
    (hcoef : O.le (K.mul (cN K 64256) x) (K.mul (cN K 64000) u)) (hwq : O.le WQ (K.mul σ wq))
    (hR1 : O.le (K.mul (K.mul (cN K 1000000) (pwR K σ (N + 1))) R1) R1H)
    (hR2 : O.le (K.mul (K.mul (cN K 1000000) (pwR K σ (N + 1))) R2) R2H)
    (hzP0 : O.le K.zero (K.mul z PH)) (hzP : O.le (K.mul z PH) Zf)
    (hQs : O.le (K.mul T Qs) QsH) (hQ0 : O.le (K.mul F Q0) Q0H)
    (hQP : O.le K.zero (K.add (K.mul u (K.mul G QsH)) (K.mul (K.mul (cN K 2) x) Q0H))) :
    O.le (K.add (K.mul (K.mul F PH) (P0 K σ u x WQ R1H R2H N))
        (K.neg (K.mul (K.mul (cN K 1000000) (pwR K σ (N + 1))) (K.mul Zf (K.add (K.mul u (K.mul G QsH)) (K.mul (K.mul (cN K 2) x) Q0H))))))
      (K.mul (K.mul (K.mul (cN K 1000000) (pwR K σ (N + 1))) (K.mul F PH))
        (K.add (K.mul u (alR K wq R1 z Qs)) (K.mul (K.mul (cN K 2) x) (beR K wq R2 z Q0)))) := by
  have hE : O.le K.zero (K.mul (cN K 1000000) (pwR K σ (N + 1))) := O.mul_nonneg _ _ (BDom.cnn K O h1 _) (AreaLower.pw_nn K O σ hσ0 h1 _)
  have hc : O.le K.zero (K.add (K.mul (cN K 64000) u) (K.neg (K.mul (cN K 64256) x))) := BDom.subNN K O _ _ hcoef
  have hEN : O.le K.zero (K.mul (K.add (K.mul (cN K 64000) u) (K.neg (K.mul (cN K 64256) x))) (K.mul (cN K 1000000) (pwR K σ N))) :=
    O.mul_nonneg _ _ hc (O.mul_nonneg _ _ (BDom.cnn K O h1 _) (AreaLower.pw_nn K O σ hσ0 h1 _))
  have a := PolyMono.mul_le_left K O _ _ _ hEN hwq
  have r := O.add_le_add _ _ _ _ (PolyMono.mul_le_left K O _ _ _ hu0 hR1) (PolyMono.mul_le_left K O _ _ _ hx0 hR2)
  have b := R2aAbs.negle K O _ _ (PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 2000) r)
  have d := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ hF hPH) (O.add_le_add _ _ _ _ a b)
  have q1 := PolyMono.mul_le_left K O _ _ _ hu0 (PolyMono.mul_le_left K O _ _ _ hG hQs)
  have q2 := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 2) hx0) hQ0
  have qq := O.add_le_add _ _ _ _ q1 q2
  have zz := O.le_trans _ _ _ (PolyMono.mul_le_left K O _ _ _ hzP0 qq) (O.mul_le_mul_right _ _ _ hzP hQP)
  have e := R2aAbs.negle K O _ _ (PolyMono.mul_le_left K O _ _ _ hE zz)
  have s := O.add_le_add _ _ _ _ d e
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · unfold P0
    generalize pwR K σ N = P
    generalize cN K 64000 = a1
    generalize cN K 64256 = a4
    generalize cN K 1000000 = a2
    generalize cN K 2000 = a3
    generalize cN K 2 = a5
    lib_ring
  · unfold alR beR
    rw [show pwR K σ (N + 1) = K.mul (pwR K σ N) σ from rfl, ← hFG,
      show cN K 64256 = K.mul (cN K 2) (cN K 32128) from SU2CharExp.cN_mul K 2 32128,
      show cN K 2000 = K.mul (cN K 2) (cN K 1000) from SU2CharExp.cN_mul K 2 1000]
    generalize pwR K σ N = P
    generalize cN K 64000 = a1; generalize cN K 1000000 = a2; generalize cN K 2 = a5
    generalize cN K 32128 = b1; generalize cN K 1000 = b2
    lib_ring

set_option maxHeartbeats 0 in
theorem p0_f (h1 : O.le K.zero K.one) (σ u x wq WQ R1 R1H R2 R2H z Qs QsH Q0 Q0H T F G : R) (N : Nat)
    (hσ0 : O.le K.zero σ) (hu0 : O.le K.zero u) (hx0 : O.le K.zero x) (hF : O.le K.zero F)
    (hG : O.le K.zero G) (hFG : K.mul G T = F)
    (hcoef : O.le (K.mul (cN K 64256) x) (K.mul (cN K 64000) u)) (hwq : O.le WQ (K.mul σ wq))
    (hR1 : O.le (K.mul (K.mul (cN K 1000000) (pwR K σ (N + 1))) R1) R1H)
    (hR2 : O.le (K.mul (K.mul (cN K 1000000) (pwR K σ (N + 1))) R2) R2H)
    (hz0 : O.le K.zero z) (hQs : O.le (K.mul T Qs) QsH) (hQ0 : O.le (K.mul F Q0) Q0H)
    (hQP : O.le (K.add (K.mul u (K.mul G QsH)) (K.mul (K.mul (cN K 2) x) Q0H)) K.zero) :
    O.le (K.mul F (P0 K σ u x WQ R1H R2H N))
      (K.mul (K.mul (K.mul (cN K 1000000) (pwR K σ (N + 1))) F)
        (K.add (K.mul u (alR K wq R1 z Qs)) (K.mul (K.mul (cN K 2) x) (beR K wq R2 z Q0)))) := by
  have hE : O.le K.zero (K.mul (cN K 1000000) (pwR K σ (N + 1))) := O.mul_nonneg _ _ (BDom.cnn K O h1 _) (AreaLower.pw_nn K O σ hσ0 h1 _)
  have hc : O.le K.zero (K.add (K.mul (cN K 64000) u) (K.neg (K.mul (cN K 64256) x))) := BDom.subNN K O _ _ hcoef
  have hEN : O.le K.zero (K.mul (K.add (K.mul (cN K 64000) u) (K.neg (K.mul (cN K 64256) x))) (K.mul (cN K 1000000) (pwR K σ N))) :=
    O.mul_nonneg _ _ hc (O.mul_nonneg _ _ (BDom.cnn K O h1 _) (AreaLower.pw_nn K O σ hσ0 h1 _))
  have a := PolyMono.mul_le_left K O _ _ _ hEN hwq
  have r := O.add_le_add _ _ _ _ (PolyMono.mul_le_left K O _ _ _ hu0 hR1) (PolyMono.mul_le_left K O _ _ _ hx0 hR2)
  have b := R2aAbs.negle K O _ _ (PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 2000) r)
  have d := PolyMono.mul_le_left K O _ _ _ hF (O.add_le_add _ _ _ _ a b)
  have q1 := PolyMono.mul_le_left K O _ _ _ hu0 (PolyMono.mul_le_left K O _ _ _ hG hQs)
  have q2 := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 2) hx0) hQ0
  have qq := O.le_trans _ _ _ (O.add_le_add _ _ _ _ q1 q2) hQP
  have zz := O.le_trans _ _ _ (PolyMono.mul_le_left K O _ _ _ hz0 qq) (N0Close.le_eq K O _ K.zero (by lib_ring))
  have e := R2aAbs.negle K O _ _ (PolyMono.mul_le_left K O _ _ _ hE zz)
  have s := O.add_le_add _ _ _ _ d e
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · unfold P0
    generalize pwR K σ N = P
    generalize cN K 64000 = a1
    generalize cN K 64256 = a4
    generalize cN K 1000000 = a2
    generalize cN K 2000 = a3
    generalize cN K 2 = a5
    lib_ring
  · unfold alR beR
    rw [show pwR K σ (N + 1) = K.mul (pwR K σ N) σ from rfl, ← hFG,
      show cN K 64256 = K.mul (cN K 2) (cN K 32128) from SU2CharExp.cN_mul K 2 32128,
      show cN K 2000 = K.mul (cN K 2) (cN K 1000) from SU2CharExp.cN_mul K 2 1000]
    generalize pwR K σ N = P
    generalize cN K 64000 = a1; generalize cN K 1000000 = a2; generalize cN K 2 = a5
    generalize cN K 32128 = b1; generalize cN K 1000 = b2
    lib_ring

theorem selim (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u x S al be : R) (hx : YMChain.Pos K O x)
    (hS : O.le u (K.mul (K.mul (cN K 2) x) S)) (ha : O.le K.zero al)
    (hp : O.le K.zero (K.add (K.mul u al) (K.mul (K.mul (cN K 2) x) be))) :
    O.le K.zero (K.add (K.mul S al) be) := by
  have t := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.subNN K O _ _ hS) ha) hp
  have t2 : O.le K.zero (K.mul (K.mul (cN K 2) x) (K.add (K.mul S al) be)) :=
    O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by generalize cN K 2 = c2; lib_ring))
  exact B2Box.nn_cancel K O _ _ (B2Box.pos_mul K O _ _ (R2aPos.cpos K O h1 h10 1) hx) t2

end R2a7FoldA

#print axioms R2a7FoldA.alpha_f
#print axioms R2a7FoldA.alpha0_f
#print axioms R2a7FoldA.p_f
#print axioms R2a7FoldA.p0_f
#print axioms R2a7FoldA.selim
