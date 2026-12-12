/-
  ym/RefRung — T45, G78g route (B): one rung between two concrete route (B) references. The current reference
  Mr = refL (K1, junction N1, end ratio r1 = a1/d1, last index M + 1) and the next M′ = refL (K2, N2, r2 = a2/d2,
  4M + 4). Every hypothesis of LadderRef.rung_ref is reduced to natural-number checks (headLE/tailLo/headGE/tailUp
  bounds of the first M0 + 2 entries, the tail mass, the mass error, rungsLU, the junction cross inequality) plus
  the scalar facts on r1, ρ1 = c1/e1, r2 supplied by RefDen. Lean 4 core only, no axioms.
-/
import ym.RefBounds
import ym.LadderRef

namespace RefRung

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem dot_cast (g : Nat → Nat) : ∀ (m : Nat) (l : List Nat),
    dot K m (l.map (cN K)) (fun j => cN K (g j)) = cN K (CertSound.dotN m l g)
  | _, [] => rfl
  | m, c :: l => by
    show K.add (K.mul (cN K c) (cN K (g m))) (dot K (m + 1) (l.map (cN K)) (fun j => cN K (g j)))
      = cN K (c * g m + CertSound.dotN (m + 1) l g)
    rw [dot_cast g (m + 1) l, cN_add, SU2CharExp.cN_mul]

/-- the weighted mass of a cast natural-number list -/
theorem W_cast (H : List Nat) : WMass.W K (H.map (cN K)) = cN K (CertSound.dotN 0 H (fun k => k + 1)) :=
  dot_cast K (fun k => k + 1) 0 H

/-- 1 − 2ρ > 0 from ρ·e = c and 2c < e -/
theorem one_sub_two (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (ρ : R) (c e : Nat) (hρc : K.mul ρ (cN K e) = cN K c)
    (h2c : 2 * c < e) :
    O.le K.zero (K.add K.one (K.neg (K.add ρ ρ))) ∧ K.add K.one (K.neg (K.add ρ ρ)) ≠ K.zero ∧
      K.mul (K.add K.one (K.neg (K.add ρ ρ))) (cN K e) = cN K (e - 2 * c) := by
  obtain ⟨g, hg⟩ := LibNatSub.le_ex (show 2 * c + 1 ≤ e from h2c)
  have hE : cN K e = K.add (K.add (K.add (cN K c) (cN K c)) K.one) (cN K g) := by
    rw [hg, show 2 * c + 1 + g = c + c + 1 + g by lib_nat, cN_add, cN_add, cN_add, SU2CharExp.cN_one]
  have eq : K.mul (K.add K.one (K.neg (K.add ρ ρ))) (cN K e) = K.add K.one (cN K g) := by
    calc K.mul (K.add K.one (K.neg (K.add ρ ρ))) (cN K e)
        = K.add (cN K e) (K.neg (K.add (K.mul ρ (cN K e)) (K.mul ρ (cN K e)))) := by lib_ring
      _ = K.add (cN K e) (K.neg (K.add (cN K c) (cN K c))) := by rw [hρc]
      _ = K.add K.one (cN K g) := by rw [hE]; lib_ring
  have hsub : e - 2 * c = 1 + g := by
    rw [hg, show 2 * c + 1 + g = 2 * c + (1 + g) by lib_nat]; exact LibNatSub.add_sub_l _ _
  have ge1 : O.le K.one (K.add K.one (cN K g)) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) (SU2CharExp.cN_nn K O h1 g)
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this
  have ep := SU2CharExp.pos_of_ge_one K O h1 h10 e (Nat.lt_of_le_of_lt (Nat.zero_le _) h2c)
  refine ⟨?_, ?_, ?_⟩
  · refine O.pos_cancel _ _ _ ep.1 ep.2 ?_
    rw [eq]
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ h1 ge1)
  · intro z
    rw [z] at eq
    have : K.zero = K.add K.one (cN K g) := by rw [← eq]; lib_ring
    rw [← this] at ge1
    exact h10 (O.le_antisymm _ _ ge1 h1)
  · rw [eq, hsub, cN_add, SU2CharExp.cN_one]

/-- **one rung between two concrete references** -/
theorem rung_rr (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (M : Nat)
    (K1 K2 Hlo Hup : List Nat) (N1 N2 T T2 Tm M0 e τ a1 d1 c1 e1 a2 d2 : Nat) (r1 ρ1 r2 : R)
    (hXg : L1Full.Good K O X) (hX : X.length = M + 2)
    (hb : FlowCmp.Below K O X (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)))
    (hMg : L1Full.Good K O (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)))
    (haM : FlowStep.ANoninc K O (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)))
    (hM'g : L1Full.Good K O (RefB.refL K O F (fun n => cN K (HeatLadder.coN K2 n)) N2 r2 (4 * M + 4)))
    -- scalar data
    (hr1 : O.le K.zero r1) (hra1 : K.mul r1 (cN K d1) = cN K a1) (hd1 : 1 ≤ d1)
    (hρc : K.mul ρ1 (cN K e1) = cN K c1) (he1 : 1 ≤ e1) (h2c : 2 * c1 < e1)
    (hzb1 : ∀ m, O.le (RefB.zB K O F r1 (M + 1) m) ρ1 ∧ O.le K.zero (RefB.zB K O F r1 (M + 1) m) ∧
      (m < M + 1 → O.le r1 (RefB.zB K O F r1 (M + 1) m)))
    (hr2 : O.le K.zero r2) (hr2n : r2 ≠ K.zero) (lam2 : R) (hra2 : K.mul lam2 (cN K d2) = cN K a2) (hd2 : 1 ≤ d2)
    (hdd2 : ∀ k, O.le K.zero (RefB.den K O F r2 k)) (hdn2 : ∀ k, RefB.den K O F r2 k ≠ K.zero)
    (hz2 : O.le lam2 (RefB.zB K O F r2 (4 * M + 4) N2))
    -- sizes
    (hlo : Hlo.length = M0 + 2) (hupl : Hup.length = M0 + 2) (hNT : M0 + 2 = N1 + 1 + T) (hN1 : N1 ≤ M0 + 1)
    (hTm : M + 2 = M0 + 2 + Tm) (hNT2 : 4 * M + 4 = N2 + T2) (hN2 : N2 < 4 * M + 4)
    -- natural-number checks
    (hcl : RefBounds.headLE Hlo K1 (N1 + 1) = true)
    (htl : RefBounds.tailLo Hlo N1 (HeatLadder.coN K1 N1) a1 d1 T = true)
    (hcu : RefBounds.headLE K1 Hup (N1 + 1) = true)
    (htu : RefBounds.tailUp Hup N1 (HeatLadder.coN K1 N1) c1 e1 T = true)
    (hτN : c1 * HeatLadder.coN Hup (M0 + 1) * (M0 + 1 + 1 + 1) + 2 * c1 * τ ≤ e1 * τ)
    (hm : τ * (CertSound.dotN 0 Hup (fun k => k + 1) + τ + CertSound.dotN 0 Hup (fun k => k + 1)) *
      ((CertSound.dotN 0 Hup (fun k => k + 1) + τ) * (CertSound.dotN 0 Hup (fun k => k + 1) + τ) +
        CertSound.dotN 0 Hup (fun k => k + 1) * CertSound.dotN 0 Hup (fun k => k + 1)) ≤ e)
    (hc : RungCheck.rungsLU Hlo Hup K2 M0 M0 e N2 = true)
    (hjn : (CertSound.cgcN (HeatLadder.ZN Hup M0) (HeatLadder.ZN Hup M0) (N2 + 1) + e) ^ 4 * (N2 + 1) ^ 3 * d2
        ≤ CertSound.cgcN (HeatLadder.ZN Hlo M0) (HeatLadder.ZN Hlo M0) N2 ^ 4 * (N2 + 2) ^ 3 * a2) :
    FlowCmp.Below K O (FlowStep.mk K O F X M) (RefB.refL K O F (fun n => cN K (HeatLadder.coN K2 n)) N2 r2 (4 * M + 4)) := by
  have hMr : (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)).length = M + 2 :=
    RefB.refL_len K O F _ N1 r1 (M + 1)
  have hMn := hMg.1
  have hM0 : M0 + 2 ≤ M + 2 := by rw [hTm]; exact Nat.le_add_right _ _
  have hLE : M0 + 2 ≤ M + 1 + 1 := hM0
  have hle := RefBounds.ref_lo K O F h1 h10 K1 Hlo N1 r1 (M + 1) (M0 + 2) T a1 d1 hr1 hra1 hd1
    (fun m _ hm => (hzb1 m).2.2 hm) hMn hlo hLE hNT hcl htl
  have hge := RefBounds.ref_up K O F h1 h10 K1 Hup N1 r1 ρ1 (M + 1) (M0 + 2) T c1 e1 hρc he1
    (fun m _ _ => ⟨(hzb1 m).1, (hzb1 m).2.1⟩) hMn hupl hLE hNT hcu htu
  have hHn : ∀ k, O.le K.zero (co K (Hlo.map (cN K)) k) := fun k => by
    rw [GeoTail.co_mapN K Hlo k]; exact SU2CharExp.cN_nn K O h1 _
  -- the head mass
  have hP := RungFull.hP_of_head K O h1 _ Hup M M0 hM0
    (fun k => by rw [GeoTail.co_mapN K Hup k]; exact SU2CharExp.cN_nn K O h1 _) hge
  rw [W_cast K Hup] at hP
  -- the tail mass, ratio 2ρ1
  have os := one_sub_two K O h1 h10 ρ1 c1 e1 hρc h2c
  have ρ0 : O.le K.zero ρ1 := O.le_trans _ _ _ (hzb1 0).2.1 (hzb1 0).1
  have hτ : O.le (WMass.W K (HeatTrunc.tlL K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1))
      (M0 + 2) (M + 2))) (cN K τ) := by
    refine RungFull.hτ_of_ratio K O _ M M0 Tm hTm (K.add ρ1 ρ1) (cN K τ)
      (fun i => O.mul_nonneg _ _ (hMn _) (SU2CharExp.cN_nn K O h1 _)) (fun i => ?_) os.1 os.2.1 ?_
    · -- Mr_{n+1}(n+2) ≤ 2ρ1·Mr_n(n+1), n = M0 + 2 + i ≥ N1
      have hn : N1 ≤ M0 + 2 + i := Nat.le_trans hN1 (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
      have key : O.le (K.mul (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)) (M0 + 2 + i + 1))
            (cN K (M0 + 2 + i + 1 + 1)))
          (K.mul (K.add ρ1 ρ1) (K.mul (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)) (M0 + 2 + i))
            (cN K (M0 + 2 + i + 1)))) := by
        rw [RefTail.ref_ratio K O F _ N1 r1 (M + 1) (M0 + 2 + i) hn]
        have z := hzb1 (M0 + 2 + i)
        have x0 := hMn (M0 + 2 + i)
        have c2 : O.le (cN K (M0 + 2 + i + 1 + 1)) (K.add (cN K (M0 + 2 + i + 1)) (cN K (M0 + 2 + i + 1))) := by
          rw [← cN_add]; exact SU2CharExp.cN_mono K O h1 _ _ (by lib_nat_le)
        have u := O.mul_le_mul_right _ _ (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)) (M0 + 2 + i))
          z.1 x0
        have v := O.mul_le_mul_right _ _ (cN K (M0 + 2 + i + 1 + 1)) u (SU2CharExp.cN_nn K O h1 _)
        have w := O.mul_le_mul_right _ _
          (K.mul ρ1 (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)) (M0 + 2 + i))) c2
          (O.mul_nonneg _ _ ρ0 x0)
        exact O.le_trans _ _ _ v (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring))
          (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ (by lib_ring))))
      exact key
    · -- Mr_{M0+2}(M0+3) ≤ (1 − 2ρ1)τ from Mr_{M0+2} ≤ ρ1·Hup_{M0+1} and the natural-number check
      have key : O.le (K.mul (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)) (M0 + 1 + 1))
            (cN K (M0 + 1 + 1 + 1)))
          (K.mul (K.add K.one (K.neg (K.add ρ1 ρ1))) (cN K τ)) := by
        rw [RefTail.ref_ratio K O F _ N1 r1 (M + 1) (M0 + 1) hN1]
        have hu := hge (M0 + 1)
        rw [RatioStep.co_lmap K _ (M0 + 2) 0 (M0 + 1) (Nat.lt_succ_self _), Nat.zero_add, GeoTail.co_mapN K Hup] at hu
        have z := hzb1 (M0 + 1)
        have x0 := hMn (M0 + 1)
        have y1 := O.mul_le_mul_right _ _ (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)) (M0 + 1))
          z.1 x0
        have y2 := O.mul_le_mul_right _ _ ρ1 hu ρ0
        have s1 : O.le (K.mul (RefB.zB K O F r1 (M + 1) (M0 + 1))
            (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)) (M0 + 1)))
            (K.mul ρ1 (cN K (HeatLadder.coN Hup (M0 + 1)))) :=
          O.le_trans _ _ _ y1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring))
            (O.le_trans _ _ _ y2 (TripleE.le_of_eq' K O _ _ (by lib_ring))))
        have ep := SU2CharExp.pos_of_ge_one K O h1 h10 e1 he1
        have s2 := O.mul_le_mul_right _ _ (K.mul (cN K (M0 + 1 + 1 + 1)) (cN K e1)) s1
          (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) ep.1)
        have nat : c1 * HeatLadder.coN Hup (M0 + 1) * (M0 + 1 + 1 + 1) ≤ (e1 - 2 * c1) * τ := by
          rw [LibNatSub.sub_mul]
          exact LibNatSub.le_sub_of_add_le hτN
        have cn := SU2CharExp.cN_mono K O h1 _ _ nat
        rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul, ← os.2.2, ← hρc] at cn
        refine O.pos_cancel _ _ _ ep.1 ep.2 ?_
        exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ s2
          (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ cn (TripleE.le_of_eq' K O _ _ (by lib_ring)))))
      exact key
  -- the mass error
  have he : O.le (K.mul (K.mul (cN K τ) (K.add (K.add (cN K (CertSound.dotN 0 Hup (fun k => k + 1))) (cN K τ))
      (cN K (CertSound.dotN 0 Hup (fun k => k + 1)))))
      (K.add (K.mul (K.add (cN K (CertSound.dotN 0 Hup (fun k => k + 1))) (cN K τ))
        (K.add (cN K (CertSound.dotN 0 Hup (fun k => k + 1))) (cN K τ)))
        (K.mul (cN K (CertSound.dotN 0 Hup (fun k => k + 1))) (cN K (CertSound.dotN 0 Hup (fun k => k + 1)))))) (cN K e) := by
    have c := SU2CharExp.cN_mono K O h1 _ _ hm
    repeat (first | rw [SU2CharExp.cN_mul] at c | rw [cN_add] at c)
    exact c
  have hW := RungFull.hW_of_bounds K O h1 _ M M0 e hMr hMn _ _ hP hτ he
  -- the junction
  have fs := FlowStep.flow_step K O F h1 h10 _ hMg M hMr haM
  have hlen := FlowStep.len_mk K O F (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)) M
  have hN2l : N2 < (FlowStep.mk K O F (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)) M).length := by
    rw [hlen]; exact Nat.lt_trans hN2 (Nat.lt_succ_self _)
  have cr := RungCheck.head_cross K O F h1 h10 _ Hlo Hup M M0 N2 e d2 a2 hMr hMn hlo hupl hM0 hHn hle hge hW hjn
  have dp := SU2CharExp.pos_of_ge_one K O h1 h10 d2 hd2
  have hJ0 : O.le (co K (FlowStep.mk K O F (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)) M) (N2 + 1))
      (K.mul lam2 (co K (FlowStep.mk K O F (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) N1 r1 (M + 1)) M) N2)) := by
    refine O.pos_cancel _ _ _ dp.1 dp.2 (O.le_trans _ _ _ cr (TripleE.le_of_eq' K O _ _ ?_))
    rw [← hra2]; lib_ring
  have yJ := RatioSeq.yr_le_of K O F _ N2 lam2 (fs.1.1 N2) (fs.1.2.1 N2 hN2l) hJ0
  have hJ := O.le_trans _ _ _ yJ hz2
  exact LadderRef.rung_ref K O F h1 h10 X _ M hXg hMg haM hX hMr hb K2 N2 T2 r2 hNT2 hM'g hr2 hr2n hdd2 hdn2
    Hlo Hup M0 e hlo hupl hM0 hHn hle hge hW hc hJ

end RefRung

#print axioms RefRung.dot_cast
#print axioms RefRung.W_cast
#print axioms RefRung.one_sub_two
#print axioms RefRung.rung_rr
