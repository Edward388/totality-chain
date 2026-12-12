/-
  lang/LayerU — an element failing the test of lang/LayerM is a unit modulo (ℓ, φ(θ)) (LGL P2d-0, T4, Tr23f-3g, K7c,
  MG8-e3: the hypothesis hout of lang/IntClosedA). Let ℓ = j + 2 be prime, φ = p ++ [1] monic with φ̄ irreducible
  over 𝔽_ℓ, and z ∈ R = ℤ[y]/(G). If LayerM.inM z = false, i.e. the remainder r of z modulo φ has a coefficient
  ≢ 0 (mod ℓ), then
      z U + φ(θ) V = 1 + ℓ W   in R                                                            (out_unit)
  for some U, V, W. Proof: the class of r̄ in the field 𝔽_ℓ[y]/(φ̄) (lang/QuotField) is nonzero (res_class_nz), so it
  has an inverse s̄; s̄ r̄ = 1 + ū φ̄ in 𝔽_ℓ[y] (lang/ClassEqW.cg_of_qred), and for the lifts s, u the integer
  polynomial s r − 1 − u φ reduces to 0, hence is ℓ W (lang/IntRed.red_list); with z = q φ + r this gives the
  identity above (U = s, V = −(s q + u)).
    allT_of, alg, qv, res_class_nz, out_unit
  Lean 4 core plus lang/LayerM, lang/QuotMap, lang/QuotField, lang/ZpField, lang/HenselRed, lang/ClassEqW,
  lang/IntClosedA;
  proofs by hand (lib_ring), no axioms.
-/
import lang.LayerM
import lang.QuotMap
import lang.QuotField
import lang.ZpField
import lang.HenselRed
import lang.ClassEqW
import lang.IntClosedA
import lib.RingTac

namespace LayerU

open DetChain LibRing
open LibInt (intR)
open Found.Mot57 (coef Ext)
open Found.Mot60 (ZTest PolT mk polRing mk_val mk_eq ext_mk)
open HenselDeg (mk_add mk_mul mk_scal)
open PolQuotZ (QT qRing qred red red_short Gm)
open AdjRootZ (iota qred_add qred_mul)
open LocDich (intZT)
open FactorRoot (coef_mapH map_ext)
open QuotMap (polMapH pm_G)

/-- every entry has residue 0 ⇒ the test passes. -/
theorem allT_of (j : Nat) : ∀ r : List Int, (∀ i, IrrEx.redI j (coef intR r i) = 0) → LayerM.allT j r = true
  | [], _ => rfl
  | c :: r, h => by
    show (Nat.beq (IrrEx.redI j c) 0 && LayerM.allT j r) = true
    rw [show IrrEx.redI j c = 0 from h 0, allT_of j r (fun i => h (i + 1))]
    rfl

/-- the ring identity of out_unit: z = Q Φ + R and S R − (1 + U Φ) = LW give z S + Φ (−(S Q + U)) = 1 + LW. -/
theorem alg {T : Type} (P : CRing T) (Z0 S Q R U Φ LW : T) (h1 : Z0 = P.add (P.mul Q Φ) R)
    (h2 : P.add (P.mul S R) (P.neg (P.add P.one (P.mul U Φ))) = LW) :
    P.add (P.mul Z0 S) (P.mul Φ (P.neg (P.add (P.mul S Q) U))) = P.add P.one LW := by
  rw [h1, ← h2]
  lib_ring

/-- a class is the class of its representative. -/
theorem qv {R : Type} (K : CRing R) (Z : ZTest K) (h : List R) (a : QT K Z h) : qred K Z h a.1 = a :=
  PolQuotZ.cg_val K Z h a a.1 (PolQuot.cg_refl _ _ a.1)

/-- **the residue r̄ of an element failing the test is a nonzero class of 𝔽_ℓ[y]/(φ̄).** -/
theorem res_class_nz (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (p r : List Int)
    (hr : r.length = p.length) (ha : LayerM.allT j r = false)
    (e : qred (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (p.map (IntRed.rho (j + 1)).f)
        (mk (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (r.map (IntRed.rho (j + 1)).f))
      = (qRing (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (p.map (IntRed.rho (j + 1)).f)).zero) : False := by
  have hl : (mk (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (r.map (IntRed.rho (j + 1)).f)).1.length
      ≤ (p.map (IntRed.rho (j + 1)).f).length :=
    Nat.le_trans (PolQuot.len_trim _ _) (Nat.le_of_eq ((KronMap.len_map _ r).trans
      (hr.trans (KronMap.len_map _ p).symm)))
  have e2 : mk (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (r.map (IntRed.rho (j + 1)).f)
      = (polRing (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z).zero := by
    have e1 := congrArg Subtype.val e
    rw [show (qred (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (p.map (IntRed.rho (j + 1)).f)
        (mk (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (r.map (IntRed.rho (j + 1)).f))).1
      = red (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (p.map (IntRed.rho (j + 1)).f)
        (mk (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (r.map (IntRed.rho (j + 1)).f)) from rfl,
      red_short _ _ _ _ hl] at e1
    exact e1.trans (red_short _ _ _ _ (Nat.zero_le _))
  have hz : ∀ i, IrrEx.redI j (coef intR r i) = 0 := fun i => by
    have e3 := ext_mk (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (r.map (IntRed.rho (j + 1)).f) i
    rw [e2, coef_mapH] at e3
    obtain ⟨w, hw⟩ := IntRed.red_zero (j + 1) (coef intR r i) e3.symm
    exact IrrEx.red_of_dvd j _ w hw
  have h1 := allT_of j r hz
  rw [h1] at ha
  exact Bool.noConfusion ha

/-- **an element failing the test (ℓ, φ(θ)) is a unit modulo (ℓ, φ(θ)).** -/
theorem out_unit (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (z : QT intR intZT g) (hz : LayerM.inM j g p z = false) :
    IntClosedA.RU (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one])))
      ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) z := by
  have hlen : (MonicDiv.divM intR p z.1.1).2.length = p.length := MonicDiv.divM_len intR p z.1.1
  have hex : Exists fun Y : QT (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (p.map (IntRed.rho (j + 1)).f) =>
      (qRing (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (p.map (IntRed.rho (j + 1)).f)).mul Y
        (qred (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (p.map (IntRed.rho (j + 1)).f)
          (mk (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z ((MonicDiv.divM intR p z.1.1).2.map (IntRed.rho (j + 1)).f)))
      = (qRing (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (p.map (IntRed.rho (j + 1)).f)).one := by
    cases hc : (QuotField.quotField (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f) hI).Z.isZ
        (qred (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (p.map (IntRed.rho (j + 1)).f)
          (mk (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z ((MonicDiv.divM intR p z.1.1).2.map (IntRed.rho (j + 1)).f))) with
    | false =>
      exact ⟨_, (QuotField.quotField (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f) hI).inv_mul _ hc⟩
    | true =>
      exact False.elim (res_class_nz j hpr p _ hlen hz
        ((QuotField.quotField (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f) hI).Z.sound _ hc))
  obtain ⟨Y, hY⟩ := hex
  have hq1 : qred (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (p.map (IntRed.rho (j + 1)).f)
      ((polRing (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z).mul Y.1
        (mk (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z ((MonicDiv.divM intR p z.1.1).2.map (IntRed.rho (j + 1)).f)))
      = qred (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (p.map (IntRed.rho (j + 1)).f)
        (polRing (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z).one := by
    rw [qred_mul, qv]
    exact hY
  obtain ⟨u, hu⟩ := ClassEqW.cg_of_qred (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (p.map (IntRed.rho (j + 1)).f)
    _ _ hq1
  -- the lifts and their images
  have hS : (polMapH intR intZT (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (IntRed.rho (j + 1))).f
      (mk intR intZT (HenselRed.liftL (j + 1) Y.1.1)) = Y.1 := by
    show mk (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z
      ((mk intR intZT (HenselRed.liftL (j + 1) Y.1.1)).1.map (IntRed.rho (j + 1)).f) = Y.1
    rw [mk_eq _ _ _ _ (map_ext intR (ZMod.ring (j + 1)) (IntRed.rho (j + 1)) _ _ (ext_mk intR intZT _)),
      HenselRed.lift_map]
    exact mk_val _ _ Y.1
  have hU : (polMapH intR intZT (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (IntRed.rho (j + 1))).f
      (mk intR intZT (HenselRed.liftL (j + 1) u.1)) = u := by
    show mk (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z
      ((mk intR intZT (HenselRed.liftL (j + 1) u.1)).1.map (IntRed.rho (j + 1)).f) = u
    rw [mk_eq _ _ _ _ (map_ext intR (ZMod.ring (j + 1)) (IntRed.rho (j + 1)) _ _ (ext_mk intR intZT _)),
      HenselRed.lift_map]
    exact mk_val _ _ u
  have hR : (polMapH intR intZT (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (IntRed.rho (j + 1))).f
      (mk intR intZT (MonicDiv.divM intR p z.1.1).2)
      = mk (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z ((MonicDiv.divM intR p z.1.1).2.map (IntRed.rho (j + 1)).f) :=
    mk_eq _ _ _ _ (map_ext intR (ZMod.ring (j + 1)) (IntRed.rho (j + 1)) _ _ (ext_mk intR intZT _))
  have hP : (polMapH intR intZT (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (IntRed.rho (j + 1))).f
      (mk intR intZT (p ++ [intR.one])) = Gm (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (p.map (IntRed.rho (j + 1)).f) :=
    pm_G intR intZT (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (IntRed.rho (j + 1)) p
  -- E = s r − (1 + u φ) reduces to 0
  have hE0 : (polMapH intR intZT (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (IntRed.rho (j + 1))).f
      ((polRing intR intZT).add
        ((polRing intR intZT).mul (mk intR intZT (HenselRed.liftL (j + 1) Y.1.1)) (mk intR intZT (MonicDiv.divM intR p z.1.1).2))
        ((polRing intR intZT).neg ((polRing intR intZT).add (polRing intR intZT).one
          ((polRing intR intZT).mul (mk intR intZT (HenselRed.liftL (j + 1) u.1)) (mk intR intZT (p ++ [intR.one]))))))
      = (polRing (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z).zero := by
    rw [(polMapH intR intZT (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (IntRed.rho (j + 1))).add,
      (polMapH intR intZT (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (IntRed.rho (j + 1))).mul,
      (polMapH intR intZT (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (IntRed.rho (j + 1))).neg,
      (polMapH intR intZT (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (IntRed.rho (j + 1))).add,
      (polMapH intR intZT (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (IntRed.rho (j + 1))).one,
      (polMapH intR intZT (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (IntRed.rho (j + 1))).mul,
      hS, hR, hU, hP, hu]
    lib_ring
  have hc : ∀ i, (IntRed.rho (j + 1)).f (coef intR ((polRing intR intZT).add
        ((polRing intR intZT).mul (mk intR intZT (HenselRed.liftL (j + 1) Y.1.1)) (mk intR intZT (MonicDiv.divM intR p z.1.1).2))
        ((polRing intR intZT).neg ((polRing intR intZT).add (polRing intR intZT).one
          ((polRing intR intZT).mul (mk intR intZT (HenselRed.liftL (j + 1) u.1)) (mk intR intZT (p ++ [intR.one])))))).1 i)
      = (ZMod.ring (j + 1)).zero := fun i => by
    have e := ext_mk (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (((polRing intR intZT).add
        ((polRing intR intZT).mul (mk intR intZT (HenselRed.liftL (j + 1) Y.1.1)) (mk intR intZT (MonicDiv.divM intR p z.1.1).2))
        ((polRing intR intZT).neg ((polRing intR intZT).add (polRing intR intZT).one
          ((polRing intR intZT).mul (mk intR intZT (HenselRed.liftL (j + 1) u.1)) (mk intR intZT (p ++ [intR.one])))))).1.map
        (IntRed.rho (j + 1)).f) i
    rw [show mk (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z (((polRing intR intZT).add
        ((polRing intR intZT).mul (mk intR intZT (HenselRed.liftL (j + 1) Y.1.1)) (mk intR intZT (MonicDiv.divM intR p z.1.1).2))
        ((polRing intR intZT).neg ((polRing intR intZT).add (polRing intR intZT).one
          ((polRing intR intZT).mul (mk intR intZT (HenselRed.liftL (j + 1) u.1)) (mk intR intZT (p ++ [intR.one])))))).1.map
        (IntRed.rho (j + 1)).f) = (polRing (ZMod.ring (j + 1)) (ZpField.zpField j hpr).Z).zero from hE0, coef_mapH] at e
    exact e.symm
  obtain ⟨W, hW⟩ := IntRed.red_list (j + 1) _ hc
  have hEW : (polRing intR intZT).add
        ((polRing intR intZT).mul (mk intR intZT (HenselRed.liftL (j + 1) Y.1.1)) (mk intR intZT (MonicDiv.divM intR p z.1.1).2))
        ((polRing intR intZT).neg ((polRing intR intZT).add (polRing intR intZT).one
          ((polRing intR intZT).mul (mk intR intZT (HenselRed.liftL (j + 1) u.1)) (mk intR intZT (p ++ [intR.one])))))
      = (polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT W) :=
    (mk_val intR intZT _).symm.trans ((mk_eq intR intZT _ _ hW).trans (mk_scal intR intZT _ W))
  -- z = q φ + r
  have hz1 : z.1 = (polRing intR intZT).add
      ((polRing intR intZT).mul (mk intR intZT (MonicDiv.divM intR p z.1.1).1) (mk intR intZT (p ++ [intR.one])))
      (mk intR intZT (MonicDiv.divM intR p z.1.1).2) := by
    rw [← mk_mul intR intZT (MonicDiv.divM intR p z.1.1).1 (p ++ [intR.one]), ← mk_add intR intZT _ _]
    exact (mk_val intR intZT z.1).symm.trans (mk_eq intR intZT _ _ (MonicDiv.divM_ext intR p z.1.1))
  have hId : (polRing intR intZT).add
      ((polRing intR intZT).mul z.1 (mk intR intZT (HenselRed.liftL (j + 1) Y.1.1)))
      ((polRing intR intZT).mul (mk intR intZT (p ++ [intR.one]))
        ((polRing intR intZT).neg ((polRing intR intZT).add
          ((polRing intR intZT).mul (mk intR intZT (HenselRed.liftL (j + 1) Y.1.1)) (mk intR intZT (MonicDiv.divM intR p z.1.1).1))
          (mk intR intZT (HenselRed.liftL (j + 1) u.1)))))
      = (polRing intR intZT).add (polRing intR intZT).one
        ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT W)) :=
    alg (polRing intR intZT) _ _ _ _ _ _ _ hz1 hEW
  refine ⟨qred intR intZT g (mk intR intZT (HenselRed.liftL (j + 1) Y.1.1)),
    qred intR intZT g ((polRing intR intZT).neg ((polRing intR intZT).add
      ((polRing intR intZT).mul (mk intR intZT (HenselRed.liftL (j + 1) Y.1.1)) (mk intR intZT (MonicDiv.divM intR p z.1.1).1))
      (mk intR intZT (HenselRed.liftL (j + 1) u.1)))),
    qred intR intZT g (mk intR intZT W), ?_⟩
  have h1 := congrArg (qred intR intZT g) hId
  rw [qred_add, qred_add, qred_mul, qred_mul, qred_mul, qv] at h1
  exact h1

end LayerU

#print axioms LayerU.allT_of
#print axioms LayerU.alg
#print axioms LayerU.qv
#print axioms LayerU.res_class_nz
#print axioms LayerU.out_unit
