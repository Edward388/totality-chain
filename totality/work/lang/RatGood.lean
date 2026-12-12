/-
  lang/RatGood — ℚ is a good field (LGL P2d-0, T4, Tr20a): no zero divisors, 1 ≠ 0, arbitrarily long lists of
  distinct nonzero elements, characteristic 0, and the factor oracle.
  The oracle: for a monic l ∈ ℚ[x] of degree n ≥ 1 with common denominator c, F = c^n l(x/c) is a monic integer
  polynomial (QScale.scale_int); it has a monic factor g irreducible in Gauss form (ZIrrFac.irr_factor), which is
  irreducible in ℚ[x] (GaussIrr.gauss_irr); composing back with x ↦ c x (QScale.irr_comp) and making the result monic
  (TragerIrr.unit_or_monic, TragerFac.irr_of_const) gives an irreducible monic factor of l.
    fac_Q', fac_Q, natL, natL_len, natL_lt, natL_dist, cast_inj1, list_Q, nat1_Q, char0_Q, good_Q
  Lean 4 core plus lang/QScale, lang/GoodField and lang/TragerFac; proofs by hand (lib_ring), no axioms.
-/
import lang.QScale
import lang.GoodField
import lang.TragerFac

namespace RatGood

open DetChain
open LibInt (intR)
open LibRat (Q ratR)
open LibPoly (Dist)
open LibPolyComp (compP)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (scal mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_val mk_eq ext_mk)
open HenselDeg (mk_mul mk_cmul)
open Frobenius (pw)
open KronCast (castQ castQ_inj)
open KronDivZ (castH)
open RatFieldT (ratFT)
open MonicD (MonicD)
open FactorRoot (map_mulR map_ext)
open ShiftIrr (Cm cm_congr cm_mul)
open DerivCoef (nat1)

/-- **every monic rational polynomial of positive degree has an irreducible monic factor** (no separability needed). -/
theorem fac_Q' : ∀ (l : List Q) (e : Nat), MonicD ratR l (e + 1) →
    Exists fun H : PolT ratR ratFT.Z => Exists fun e' : Nat =>
      MonicD ratR H.1 (e' + 1) ∧ LibIrrDomain.Irr (polRing ratR ratFT.Z) H ∧
      LibIrrDomain.Dvd' (polRing ratR ratFT.Z) H (mk ratR ratFT.Z l) := fun l e hl => by
  obtain ⟨a, L, hL⟩ := GaussIrr.clear_den l
  obtain ⟨F, hF, hFe⟩ := QScale.scale_int l e hl a L hL
  have hcs := QScale.cs_one a
  have hsc : ratR.mul (LibRat.normQ 1 (a + 1) (Nat.succ_pos a)) (castQ (Int.ofNat (a + 1))) = ratR.one := by
    have e0 : ratR.mul (LibRat.normQ 1 (a + 1) (Nat.succ_pos a)) (castQ (Int.ofNat (a + 1)))
        = ratR.mul (castQ (Int.ofNat (a + 1))) (LibRat.normQ 1 (a + 1) (Nat.succ_pos a)) := by lib_ring
    rw [e0]
    exact hcs
  have hTS := QScale.comp_x ratR ratFT.Z _ _ hcs
  have hST := QScale.comp_x ratR ratFT.Z _ _ hsc
  have mF := GaussIrr.zp_monic F (e + 1) hF
  obtain ⟨g, h, mg, ig, dg, pe⟩ := ZIrrFac.irr_factor (e + 1) F mF.1
    (by rw [mF.2]; exact Nat.succ_le_succ (Nat.zero_le e)) (Nat.le_of_eq mF.2)
  have hgD := ZIrrFac.monicD_of g mg
  have hirr := GaussIrr.gauss_irr g (NumField.degZ g) hgD ig
  have hgQ : MonicD ratR (g.map castH.f) (NumField.degZ g) :=
    ⟨(FactorRoot.coef_mapH intR ratR castH g _).trans (congrArg castQ hgD.1),
      fun i hi => (FactorRoot.coef_mapH intR ratR castH g i).trans (congrArg castQ (hgD.2 i hi))⟩
  -- F = h g in ℚ[x]
  have hhg : mk ratR ratFT.Z (F.map castH.f)
      = (polRing ratR ratFT.Z).mul (mk ratR ratFT.Z (h.map castH.f)) (mk ratR ratFT.Z (g.map castH.f)) := by
    rw [← mk_mul]
    apply mk_eq
    have p := KronMap.peq_ext _ _ pe
    rw [KronMap.mulZ_eq] at p
    exact ext_trans ratR _ _ _ (map_ext intR ratR castH _ _ (ext_symm intR _ _ p)) (map_mulR intR ratR castH g h)
  -- composing back
  have hT : Cm ratR ratFT.Z [ratR.zero, castQ (Int.ofNat (a + 1))] (mk ratR ratFT.Z (F.map castH.f))
      = (polRing ratR ratFT.Z).mul (mk ratR ratFT.Z [pw ratR (castQ (Int.ofNat (a + 1))) (e + 1)]) (mk ratR ratFT.Z l) := by
    rw [mk_eq ratR ratFT.Z _ _ hFe, cm_congr, CompHom.comp_scal, CompHom.comp_inv ratR ratFT.Z _ _ hTS l]
  rw [hhg, cm_mul] at hT
  have hD0 := QScale.irr_comp ratR ratFT.Z _ _ hTS hST _ hirr
  have hnz : Cm ratR ratFT.Z [ratR.zero, castQ (Int.ofNat (a + 1))] (mk ratR ratFT.Z (g.map castH.f))
      = (polRing ratR ratFT.Z).zero → False := fun h0 => by
    have e5 := QScale.cm_inv ratR ratFT.Z _ _ hST (mk ratR ratFT.Z (g.map castH.f))
    rw [h0] at e5
    exact GaussIrr.fq_nz _ _ hgQ (e5.symm.trans (CompHom.comp_nil ratR ratFT.Z _))
  cases TragerIrr.unit_or_monic ratR ratFT _ hnz with
  | inl hu =>
    exfalso
    obtain ⟨w, hw⟩ := QScale.unit_back ratR ratFT.Z _ _ hST _ hu
    obtain ⟨r, hr⟩ := ZIrrFac.le_dest dg
    have hm : MonicD ratR (mk ratR ratFT.Z (g.map castH.f)).1 (r + 1) := by
      have er : NumField.degZ g = r + 1 := hr.trans (FTAChain.nadd_comm 1 r)
      rw [er] at hgQ
      exact ⟨(ext_mk ratR ratFT.Z _ (r + 1)).trans hgQ.1,
        fun i hi => (ext_mk ratR ratFT.Z _ i).trans (hgQ.2 i hi)⟩
    exact NormCoprime.monic_not_unit ratR ratFT.Z GaussIrr.q10 _ w r hm hw
  | inr hd =>
    obtain ⟨c0, am, e1, hd1, ham⟩ := hd
    refine ⟨am, e1, ham, TragerFac.irr_of_const ratR ratFT.Z c0 _ am hd1 hD0, ?_⟩
    have hinv : mk ratR ratFT.Z [ratR.one] = (polRing ratR ratFT.Z).mul
        (mk ratR ratFT.Z [pw ratR (LibRat.normQ 1 (a + 1) (Nat.succ_pos a)) (e + 1)])
        (mk ratR ratFT.Z [pw ratR (castQ (Int.ofNat (a + 1))) (e + 1)]) := by
      rw [← mk_cmul]
      have e6 : ratR.one = ratR.mul (pw ratR (LibRat.normQ 1 (a + 1) (Nat.succ_pos a)) (e + 1))
          (pw ratR (castQ (Int.ofNat (a + 1))) (e + 1)) :=
        (QScale.pw_inv ratR _ _ hcs (e + 1)).symm.trans (by lib_ring)
      rw [← e6]
    refine ⟨(polRing ratR ratFT.Z).mul (mk ratR ratFT.Z [pw ratR (LibRat.normQ 1 (a + 1) (Nat.succ_pos a)) (e + 1)])
      ((polRing ratR ratFT.Z).mul (mk ratR ratFT.Z [c0])
        (Cm ratR ratFT.Z [ratR.zero, castQ (Int.ofNat (a + 1))] (mk ratR ratFT.Z (h.map castH.f)))), ?_⟩
    have e7 : mk ratR ratFT.Z l = (polRing ratR ratFT.Z).mul (mk ratR ratFT.Z [ratR.one]) (mk ratR ratFT.Z l) := by
      show _ = (polRing ratR ratFT.Z).mul (polRing ratR ratFT.Z).one _
      lib_ring
    rw [e7, hinv]
    have e8 : (polRing ratR ratFT.Z).mul ((polRing ratR ratFT.Z).mul
        (mk ratR ratFT.Z [pw ratR (LibRat.normQ 1 (a + 1) (Nat.succ_pos a)) (e + 1)])
        (mk ratR ratFT.Z [pw ratR (castQ (Int.ofNat (a + 1))) (e + 1)])) (mk ratR ratFT.Z l)
        = (polRing ratR ratFT.Z).mul
          (mk ratR ratFT.Z [pw ratR (LibRat.normQ 1 (a + 1) (Nat.succ_pos a)) (e + 1)])
          ((polRing ratR ratFT.Z).mul (mk ratR ratFT.Z [pw ratR (castQ (Int.ofNat (a + 1))) (e + 1)])
            (mk ratR ratFT.Z l)) := by lib_ring
    rw [e8, ← hT, hd1]
    lib_ring

/-- **the factor oracle over ℚ.** -/
theorem fac_Q : OracleLift.FacOr ratR ratFT := fun l e hl _ _ _ => fac_Q' l e hl

/-- [M − 1, …, 1, 0]. -/
def natL : Nat → List Nat
  | 0 => []
  | M + 1 => M :: natL M

theorem natL_len : ∀ M, (natL M).length = M
  | 0 => rfl
  | M + 1 => congrArg (· + 1) (natL_len M)

theorem natL_lt : ∀ M b, b ∈ natL M → b < M
  | 0, b, h => by
    have h2 : b ∈ ([] : List Nat) := h
    cases h2
  | M + 1, b, h => by
    have h2 : b ∈ M :: natL M := h
    cases h2 with
    | head => exact Nat.lt_succ_self M
    | tail _ h3 => exact Nat.lt_trans (natL_lt M b h3) (Nat.lt_succ_self M)

theorem natL_dist : ∀ M, Dist (natL M)
  | 0 => True.intro
  | M + 1 => by
    show (∀ b, b ∈ natL M → b ≠ M) ∧ Dist (natL M)
    exact ⟨fun b hb e => Nat.lt_irrefl M (e ▸ natL_lt M b hb), natL_dist M⟩

theorem cast_inj1 (x y : Nat) (h : castQ (Int.ofNat (x + 1)) = castQ (Int.ofNat (y + 1))) : x = y :=
  Nat.succ.inj (Int.ofNat.inj (castQ_inj _ _ h))

/-- **long lists of distinct nonzero rationals.** -/
theorem list_Q (M : Nat) : Exists fun l : List Q => Dist l ∧ M < l.length ∧ ∀ x, x ∈ l → ratFT.Z.isZ x = false := by
  refine ⟨(natL (M + 1)).map (fun k => castQ (Int.ofNat (k + 1))),
    OracleLift.dist_map (fun k : Nat => castQ (Int.ofNat (k + 1))) cast_inj1 _ (natL_dist (M + 1)), ?_, fun x hx => ?_⟩
  · rw [OracleLift.len_mapL, natL_len]
    exact Nat.lt_succ_self M
  · obtain ⟨k, _, ek⟩ := OracleLift.mem_map' _ x _ hx
    rw [← ek]
    show RatFieldT.isZI (castQ (Int.ofNat (k + 1))).num = false
    rw [KronCast.castQ_num]
    rfl

theorem nat1_Q : ∀ n, nat1 ratR n = castQ (Int.ofNat n)
  | 0 => rfl
  | n + 1 => by
    show ratR.add (nat1 ratR n) ratR.one = castQ (Int.ofNat (n + 1))
    rw [nat1_Q n]
    exact (KronCast.castQ_add (Int.ofNat n) 1).symm

theorem char0_Q : GoodField.Char0 ratR ratFT := fun n => by
  rw [nat1_Q]
  show RatFieldT.isZI (castQ (Int.ofNat (n + 1))).num = false
  rw [KronCast.castQ_num]
  rfl

/-- **ℚ is a good field.** -/
theorem good_Q : GoodField.Good ratR ratFT :=
  ⟨LibRat.rat_noZD, GaussIrr.q10, list_Q, char0_Q, fac_Q⟩

end RatGood

#print axioms RatGood.fac_Q'
#print axioms RatGood.fac_Q
#print axioms RatGood.natL
#print axioms RatGood.natL_len
#print axioms RatGood.natL_lt
#print axioms RatGood.natL_dist
#print axioms RatGood.cast_inj1
#print axioms RatGood.list_Q
#print axioms RatGood.nat1_Q
#print axioms RatGood.char0_Q
#print axioms RatGood.good_Q
