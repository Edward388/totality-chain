/-
  ym/R2a7FoldQ — T45, G56e-4b5 [T1] (R2a-7h, step h3): the folded upper bounds of the end-term factors
  Qs = 1000·(2m·X₀ − 128ρ²) and Q0 = 1000·(m²X₀ − 128m·ρ²) + 1 (R2a7Qb), homogeneous with c = σ·u
  (σ for 10⁴·L²x, tl ≤ σ ≤ th the t-bin, v = 1 − ρ):
      cv_le   m·u ≤ 3 + 2u, v ≤ u + 2m·x  ⇒  c·v ≤ VH = th·u² + 2(3σ + 2th·u)·x
      x0_f    0 ≤ v, c·v ≤ VH  ⇒  c²·X₀ ≤ X0bH = 64c·VH + 64VH² + 10th·x·σu²
      om_f    c·v ≤ VH  ⇒  c − 2VH ≤ c·ρ²
      qs_f    3 ≤ m·u ≤ 3 + 2u  ⇒  (tl·u)·c²·Qs ≤ QsH = 1000·(2·MH·X0bH − 128·tl·u·c·(c − 2VH)),  MH = 3σ + 2tl·u
      q0_f    same  ⇒  (tl·u)²c²(th·u)·Q0 ≤ Q0H = 1000·(MH²·X0bH·(th·u) − 128(tl·u)²c·3σ·(c − 2VH)) + (tl·u)²c²(th·u)
  Lean 4 core only, no axioms.
-/
import ym.R2a7Qb
import ym.R2a7Fold

namespace R2a7FoldQ

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def VH (σ th u x : R) : R :=
  K.add (K.mul th (K.mul u u)) (K.mul (K.mul (cN K 2) x) (K.add (K.mul (cN K 3) σ) (K.mul (cN K 2) (K.mul th u))))
def X0bH (σ th u x : R) : R :=
  K.add (K.add (K.mul (cN K 64) (K.mul (K.mul σ u) (VH K σ th u x))) (K.mul (cN K 64) (K.mul (VH K σ th u x) (VH K σ th u x))))
    (K.mul (cN K 10) (K.mul th (K.mul x (K.mul σ (K.mul u u)))))
def omH (σ th u x : R) : R := K.add (K.mul σ u) (K.neg (K.mul (cN K 2) (VH K σ th u x)))
def MH (σ tl u : R) : R := K.add (K.mul (cN K 3) σ) (K.mul (cN K 2) (K.mul tl u))
def QsH (σ th tl u x : R) : R :=
  K.mul (cN K 1000) (K.add (K.mul (cN K 2) (K.mul (MH K σ tl u) (X0bH K σ th u x)))
    (K.neg (K.mul (cN K 128) (K.mul (K.mul tl u) (K.mul (K.mul σ u) (omH K σ th u x))))))
def Q0H (σ th tl u x : R) : R :=
  K.add (K.mul (cN K 1000) (K.add (K.mul (K.mul (MH K σ tl u) (MH K σ tl u)) (K.mul (X0bH K σ th u x) (K.mul th u)))
      (K.neg (K.mul (cN K 128) (K.mul (K.mul (K.mul tl u) (K.mul tl u)) (K.mul (K.mul σ u) (K.mul (K.mul (cN K 3) σ) (omH K σ th u x))))))))
    (K.mul (K.mul (K.mul tl u) (K.mul tl u)) (K.mul (K.mul (K.mul σ u) (K.mul σ u)) (K.mul th u)))

theorem cv_le (h1 : O.le K.zero K.one) (σ th u x v : R) (m : Nat) (hu0 : O.le K.zero u) (hx0 : O.le K.zero x)
    (hσ0 : O.le K.zero σ) (hσt : O.le σ th)
    (hmu : O.le (K.mul (cN K m) u) (K.add (cN K 3) (K.mul (cN K 2) u)))
    (hv : O.le v (K.add u (K.mul (cN K (2 * m)) x))) :
    O.le (K.mul (K.mul σ u) v) (VH K σ th u x) := by
  have hc : O.le K.zero (K.mul σ u) := O.mul_nonneg _ _ hσ0 hu0
  have s1 := PolyMono.mul_le_left K O _ _ _ hc hv
  have h2 := BDom.cnn K O h1 2
  have hsx : O.le K.zero (K.mul (cN K 2) (K.mul σ x)) := O.mul_nonneg _ _ h2 (O.mul_nonneg _ _ hσ0 hx0)
  have s2 := O.add_le_add _ _ _ _ (O.mul_le_mul_right _ _ (K.mul u u) hσt (O.mul_nonneg _ _ hu0 hu0))
    (PolyMono.mul_le_left K O _ _ _ hsx hmu)
  have t4 := O.mul_le_mul_right _ _ u hσt hu0
  have s3 := O.add_le_add _ _ _ _ (O.le_refl (K.add (K.mul th (K.mul u u)) (K.mul (K.mul (cN K 2) x) (K.mul (cN K 3) σ))))
    (PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h2 h2) hx0) t4)
  refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2
    (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s3 (N0Close.le_eq K O _ _ ?_)))))
  · rw [SU2CharExp.cN_mul K 2 m]
    generalize cN K m = M
    generalize cN K 2 = c2
    lib_ring
  · generalize cN K 2 = c2
    generalize cN K 3 = c3
    lib_ring
  · unfold VH
    generalize cN K 2 = c2
    generalize cN K 3 = c3
    lib_ring

theorem x0_f (h1 : O.le K.zero K.one) (σ th u x ρ : R) (hu0 : O.le K.zero u) (hx0 : O.le K.zero x)
    (hσ0 : O.le K.zero σ) (hσt : O.le σ th) (hv0 : O.le K.zero (K.add K.one (K.neg ρ)))
    (hcv : O.le (K.mul (K.mul σ u) (K.add K.one (K.neg ρ))) (VH K σ th u x)) :
    O.le (K.mul (K.mul (K.mul σ u) (K.mul σ u)) (R2a7EndB.X0 K ρ (K.add K.one (K.neg x)))) (X0bH K σ th u x) := by
  rw [R2a7Qb.x0_eq K ρ x]
  have hc : O.le K.zero (K.mul σ u) := O.mul_nonneg _ _ hσ0 hu0
  have cv0 : O.le K.zero (K.mul (K.mul σ u) (K.add K.one (K.neg ρ))) := O.mul_nonneg _ _ hc hv0
  have c64 := BDom.cnn K O h1 64
  have a := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ c64 hc) hcv
  have b := PolyMono.mul_le_left K O _ _ _ c64 (R2aT6.pm K O _ _ _ _ cv0 hcv cv0 hcv).1
  have d := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 10) (O.mul_nonneg _ _ hx0 (O.mul_nonneg _ _ hσ0 (O.mul_nonneg _ _ hu0 hu0))))
    hσt
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ a b) d
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · generalize K.add K.one (K.neg ρ) = v
    generalize cN K 64 = c64
    generalize cN K 10 = c10
    lib_ring
  · unfold X0bH
    generalize VH K σ th u x = V
    generalize cN K 64 = c64
    generalize cN K 10 = c10
    lib_ring

theorem om_f (h1 : O.le K.zero K.one) (σ th u x ρ : R) (hσ0 : O.le K.zero σ) (hu0 : O.le K.zero u)
    (hcv : O.le (K.mul (K.mul σ u) (K.add K.one (K.neg ρ))) (VH K σ th u x)) :
    O.le (omH K σ th u x) (K.mul (K.mul σ u) (K.mul ρ ρ)) := by
  have r := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ hσ0 hu0) (R2a7Qb.rho2 K O ρ)
  have n := R2aAbs.negle K O _ _ (PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 2) hcv)
  have s := O.add_le_add _ _ _ _ (O.le_refl (K.mul σ u)) n
  refine O.le_trans _ _ _ s (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) r)
  generalize cN K 2 = c2
  lib_ring

/-- (tl·u)·m ≤ MH from m·u ≤ 3 + 2u and tl ≤ σ -/
theorem tlm_le (h1 : O.le K.zero K.one) (σ tl u : R) (m : Nat) (hu0 : O.le K.zero u) (htl0 : O.le K.zero tl)
    (htlσ : O.le tl σ) (hmu : O.le (K.mul (cN K m) u) (K.add (cN K 3) (K.mul (cN K 2) u))) :
    O.le K.zero (K.mul (K.mul tl u) (cN K m)) ∧ O.le (K.mul (K.mul tl u) (cN K m)) (MH K σ tl u) := by
  refine ⟨O.mul_nonneg _ _ (O.mul_nonneg _ _ htl0 hu0) (BDom.cnn K O h1 m), ?_⟩
  have a := PolyMono.mul_le_left K O _ _ _ htl0 hmu
  have b := O.add_le_add _ _ _ _ (PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 3) htlσ) (O.le_refl (K.mul (cN K 2) (K.mul tl u)))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) b))
  · generalize cN K m = M
    lib_ring
  · generalize cN K 2 = c2
    generalize cN K 3 = c3
    lib_ring

set_option maxHeartbeats 0 in
theorem qs_f (h1 : O.le K.zero K.one) (σ th tl u x ρ : R) (m : Nat) (hu0 : O.le K.zero u) (hx0 : O.le K.zero x)
    (hσ0 : O.le K.zero σ) (htl0 : O.le K.zero tl) (htlσ : O.le tl σ) (hσt : O.le σ th)
    (hmu : O.le (K.mul (cN K m) u) (K.add (cN K 3) (K.mul (cN K 2) u)))
    (hv0 : O.le K.zero (K.add K.one (K.neg ρ)))
    (hcv : O.le (K.mul (K.mul σ u) (K.add K.one (K.neg ρ))) (VH K σ th u x)) :
    O.le (K.mul (K.mul (K.mul tl u) (K.mul (K.mul σ u) (K.mul σ u)))
        (R2a7Qb.Qs K (cN K m) (R2a7EndB.X0 K ρ (K.add K.one (K.neg x))) ρ))
      (QsH K σ th tl u x) := by
  have hc : O.le K.zero (K.mul σ u) := O.mul_nonneg _ _ hσ0 hu0
  have X0 := R2a7Qb.x0_nn K O h1 ρ x hv0 hx0
  have cX0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hc hc) X0
  have xf := x0_f K O h1 σ th u x ρ hu0 hx0 hσ0 hσt hv0 hcv
  have tm := tlm_le K O h1 σ tl u m hu0 htl0 htlσ hmu
  have A := (R2aT6.pm K O _ _ _ _ tm.1 tm.2 cX0 xf).1
  have B := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ htl0 hu0)
    (PolyMono.mul_le_left K O _ _ _ hc (om_f K O h1 σ th u x ρ hσ0 hu0 hcv))
  have s := O.add_le_add _ _ _ _ (PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 2) A)
    (R2aAbs.negle K O _ _ (PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 128) B))
  have s2 := PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 1000) s
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2 (N0Close.le_eq K O _ _ ?_))
  · unfold R2a7Qb.Qs
    generalize R2a7EndB.X0 K ρ (K.add K.one (K.neg x)) = X
    generalize cN K m = M
    generalize cN K 2 = c2
    generalize cN K 128 = c128
    generalize cN K 1000 = c1000
    lib_ring
  · unfold QsH
    rfl

set_option maxHeartbeats 0 in
theorem q0_f (h1 : O.le K.zero K.one) (σ th tl u x ρ : R) (m : Nat) (hu0 : O.le K.zero u) (hx0 : O.le K.zero x)
    (hσ0 : O.le K.zero σ) (htl0 : O.le K.zero tl) (htlσ : O.le tl σ) (hσt : O.le σ th)
    (hmu0 : O.le (cN K 3) (K.mul (cN K m) u)) (hmu : O.le (K.mul (cN K m) u) (K.add (cN K 3) (K.mul (cN K 2) u)))
    (hv0 : O.le K.zero (K.add K.one (K.neg ρ)))
    (hcv : O.le (K.mul (K.mul σ u) (K.add K.one (K.neg ρ))) (VH K σ th u x)) :
    O.le (K.mul (K.mul (K.mul (K.mul tl u) (K.mul tl u)) (K.mul (K.mul (K.mul σ u) (K.mul σ u)) (K.mul th u)))
        (R2a7Qb.Q0 K (cN K m) (R2a7EndB.X0 K ρ (K.add K.one (K.neg x))) ρ))
      (Q0H K σ th tl u x) := by
  have hc : O.le K.zero (K.mul σ u) := O.mul_nonneg _ _ hσ0 hu0
  have ht0 : O.le K.zero th := O.le_trans _ _ _ hσ0 hσt
  have htu : O.le K.zero (K.mul th u) := O.mul_nonneg _ _ ht0 hu0
  have X0 := R2a7Qb.x0_nn K O h1 ρ x hv0 hx0
  have cX0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hc hc) X0
  have xf := x0_f K O h1 σ th u x ρ hu0 hx0 hσ0 hσt hv0 hcv
  have tm := tlm_le K O h1 σ tl u m hu0 htl0 htlσ hmu
  have sq := R2aT6.pm K O _ _ _ _ tm.1 tm.2 tm.1 tm.2
  have xt := O.mul_le_mul_right _ _ _ xf htu
  have A := (R2aT6.pm K O _ _ _ _ sq.2 sq.1 (O.mul_nonneg _ _ cX0 htu) xt).1
  -- (th·u·m)·(c·ρ²) ≥ 3σ·omH, for either sign of omH
  have cr0 : O.le K.zero (K.mul (K.mul σ u) (K.mul ρ ρ)) := O.mul_nonneg _ _ hc (CBLib.sq_nn K O ρ)
  have tum0 : O.le K.zero (K.mul (K.mul th u) (cN K m)) := O.mul_nonneg _ _ htu (BDom.cnn K O h1 m)
  have s30 : O.le K.zero (K.mul (cN K 3) σ) := O.mul_nonneg _ _ (BDom.cnn K O h1 3) hσ0
  have B0 : O.le (K.mul (K.mul (cN K 3) σ) (omH K σ th u x)) (K.mul (K.mul (K.mul th u) (cN K m)) (K.mul (K.mul σ u) (K.mul ρ ρ))) := by
    cases O.le_total K.zero (omH K σ th u x) with
    | inl hp =>
      have t3 : O.le (K.mul (cN K 3) σ) (K.mul (K.mul th u) (cN K m)) := by
        have a := PolyMono.mul_le_left K O _ _ _ ht0 hmu0
        have b := O.mul_le_mul_right _ _ (cN K 3) hσt (BDom.cnn K O h1 3)
        refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
          (O.le_trans _ _ _ a (N0Close.le_eq K O _ _ ?_))))
        · generalize cN K 3 = c3
          lib_ring
        · generalize cN K 3 = c3
          lib_ring
        · generalize cN K m = M
          lib_ring
      exact (R2aT6.pm K O _ _ _ _ s30 t3 hp (om_f K O h1 σ th u x ρ hσ0 hu0 hcv)).1
    | inr hn =>
      have a := PolyMono.mul_le_left K O _ _ _ s30 hn
      exact O.le_trans _ _ _ a (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.mul_nonneg _ _ tum0 cr0))
  have B := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ htl0 hu0) (O.mul_nonneg _ _ htl0 hu0))
    (PolyMono.mul_le_left K O _ _ _ hc B0)
  have s := O.add_le_add _ _ _ _ A (R2aAbs.negle K O _ _ (PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 128) B))
  have s2 := O.add_le_add _ _ _ _ (PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 1000) s)
    (O.le_refl (K.mul (K.mul (K.mul tl u) (K.mul tl u)) (K.mul (K.mul (K.mul σ u) (K.mul σ u)) (K.mul th u))))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2 (N0Close.le_eq K O _ _ ?_))
  · unfold R2a7Qb.Q0
    generalize R2a7EndB.X0 K ρ (K.add K.one (K.neg x)) = X
    generalize cN K m = M
    generalize cN K 128 = c128
    generalize cN K 1000 = c1000
    lib_ring
  · unfold Q0H
    generalize MH K σ tl u = Mh
    generalize X0bH K σ th u x = Xb
    generalize omH K σ th u x = om
    generalize cN K 3 = c3
    generalize cN K 128 = c128
    generalize cN K 1000 = c1000
    lib_ring

end R2a7FoldQ

#print axioms R2a7FoldQ.cv_le
#print axioms R2a7FoldQ.x0_f
#print axioms R2a7FoldQ.om_f
#print axioms R2a7FoldQ.tlm_le
#print axioms R2a7FoldQ.qs_f
#print axioms R2a7FoldQ.q0_f
