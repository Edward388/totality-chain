/-
  lang/GaussIrr — a monic integer polynomial irreducible in Gauss form (NumField.IrrQ) is irreducible in ℚ[x]
  (LGL P2d-0, T4, Tr20a). If f = d e in ℚ[x] with neither factor a unit, write d = c·dm, e = c′·em with dm, em
  monic of positive degree (TragerIrr.unit_or_monic); comparing top coefficients gives c c′ = 1, so dm em = f.
  Clearing denominators (clear_den) and Gauss's lemma (GaussDesc.gauss_desc) make dm and em integral, and the
  integer factorization contradicts IrrQ.
    q10, den_mul_aux, den_mul, clear_den, top_one, fq_nz, int_of_one, monic_int, zp_monic, gauss_irr
  Lean 4 core plus lang/GaussDesc, lang/TragerIrr and the Kronecker modules; proofs by hand (lib_ring, lib_nat,
  lib_int), no axioms.
-/
import lang.GaussDesc
import lang.TragerIrr
import lang.KronIrr

namespace GaussIrr

open DetChain LibRing
open LibInt (intR)
open LibRat (Q ratR)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (scal mulR coef_scal mul_congr_l mul_congr_r cons_congr)
open Found.Mot60 (PolT mk polRing mk_val)
open HenselDeg (mk_mul mk_scal mk_cmul ext_of_mk)
open KronCast (castQ castQ_inj castQ_mul)
open KronDivZ (castH)
open RatFieldT (ratFT)
open MonicD (MonicD)
open FactorRoot (coef_mapH map_mulR)
open GaussDesc (IntL)

theorem q10 : ratR.one = ratR.zero → False := fun h => by
  have h2 : (1 : Int) = 0 := castQ_inj 1 0 h
  exact Int.noConfusion h2 (fun h' => Nat.noConfusion h')

theorem den_mul_aux (n : Int) (d : Nat) (hd : 0 < d) :
    LibRat.mulQ (castQ (Int.ofNat d)) (LibRat.normQ n d hd) = castQ n := by
  show LibRat.mulQ (LibRat.normQ (Int.ofNat d) 1 (Nat.succ_pos 0)) (LibRat.normQ n d hd) = LibRat.normQ n 1 (Nat.succ_pos 0)
  rw [LibRat.mul_nn]
  apply (LibRat.normQ_eq_iff _ _ _ _ _ _).2
  rw [LibRat.ofNat_mul_split]
  lib_int

/-- **den(q) · q = num(q).** -/
theorem den_mul (q : Q) : ratR.mul (castQ (Int.ofNat q.den)) q = castQ q.num := by
  have h := den_mul_aux q.num q.den q.den_pos
  rw [← LibRat.self_norm q] at h
  exact h

theorem den_succ (q : Q) : Exists fun k : Nat => q.den = k + 1 :=
  match q.den, q.den_pos with
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | k + 1, _ => ⟨k, rfl⟩

/-- **every rational list has a common denominator.** -/
theorem clear_den : ∀ g : List Q, Exists fun a : Nat => Exists fun G : List Int => IntL (a + 1) g G
  | [] => ⟨0, [], fun _ => rfl⟩
  | q :: g => by
    obtain ⟨a, G, hG⟩ := clear_den g
    obtain ⟨k, hk⟩ := den_succ q
    have hd : ratR.mul (castQ (Int.ofNat (k + 1))) q = castQ q.num := by
      have h := den_mul q
      rw [hk] at h
      exact h
    have eN : k * (a + 1) + a + 1 = (k + 1) * (a + 1) := by lib_nat
    have eC : castQ (Int.ofNat (k * (a + 1) + a + 1))
        = ratR.mul (castQ (Int.ofNat (k + 1))) (castQ (Int.ofNat (a + 1))) := by
      rw [eN, LibRat.ofNat_mul_split]
      exact castQ_mul _ _
    refine ⟨k * (a + 1) + a, Int.ofNat (a + 1) * q.num :: scal intR (Int.ofNat (k + 1)) G, ?_⟩
    apply cons_congr
    · show castQ (Int.ofNat (a + 1) * q.num) = ratR.mul (castQ (Int.ofNat (k * (a + 1) + a + 1))) q
      rw [eC, castQ_mul, ← hd]
      lib_ring
    · intro i
      show coef ratR ((scal intR (Int.ofNat (k + 1)) G).map castH.f) i
        = coef ratR (scal ratR (castQ (Int.ofNat (k * (a + 1) + a + 1))) g) i
      have h := hG i
      rw [coef_mapH intR ratR castH G i, coef_scal] at h
      rw [coef_mapH intR ratR castH, coef_scal, coef_scal, eC]
      show castQ (Int.ofNat (k + 1) * coef intR G i) = _
      rw [castQ_mul]
      show ratR.mul (castQ (Int.ofNat (k + 1))) (castH.f (coef intR G i)) = _
      rw [h]
      lib_ring

/-- **k P = f with P, f monic ⇒ k = 1.** -/
theorem top_one (k : Q) (P fQ : List Q) (D n : Nat) (hP : MonicD ratR P D) (hf : MonicD ratR fQ n)
    (h : Ext ratR fQ (scal ratR k P)) : k = ratR.one := by
  have hn := h n
  rw [hf.1, coef_scal] at hn
  have hD := h D
  rw [coef_scal, hP.1] at hD
  match Nat.lt_or_ge D n with
  | Or.inl hlt =>
    rw [hP.2 n hlt] at hn
    exact (q10 (hn.trans (by lib_ring))).elim
  | Or.inr hge =>
    match Nat.lt_or_ge n D with
    | Or.inl hlt =>
      rw [hf.2 D hlt] at hD
      have hk : k = ratR.zero := by
        have e2 : k = ratR.mul k ratR.one := by lib_ring
        rw [e2]
        exact hD.symm
      rw [hk] at hn
      exact (q10 (hn.trans (by lib_ring))).elim
    | Or.inr hge2 =>
      have e : D = n := Nat.le_antisymm hge2 hge
      rw [e, hf.1] at hD
      rw [hD]
      lib_ring

/-- a monic rational list is not zero in ℚ[x]. -/
theorem fq_nz (fQ : List Q) (n : Nat) (hf : MonicD ratR fQ n)
    (h : mk ratR ratFT.Z fQ = (polRing ratR ratFT.Z).zero) : False := by
  have e := ext_of_mk ratR ratFT.Z fQ ((polRing ratR ratFT.Z).zero).1
    (h.trans (mk_val ratR ratFT.Z (polRing ratR ratFT.Z).zero).symm) n
  rw [hf.1] at e
  exact q10 e

theorem int_of_one (g : List Q) (G : List Int) (h : IntL 1 g G) : Ext ratR (G.map castH.f) g := fun i => by
  rw [h i, coef_scal]
  show ratR.mul ratR.one (coef ratR g i) = coef ratR g i
  lib_ring

theorem monic_int (g : List Q) (G : List Int) (e : Nat) (hg : MonicD ratR g e) (h : Ext ratR (G.map castH.f) g) :
    MonicD intR G e :=
  ⟨castQ_inj _ _ ((coef_mapH intR ratR castH G e).symm.trans ((h e).trans hg.1)),
    fun i hi => castQ_inj _ _ ((coef_mapH intR ratR castH G i).symm.trans ((h i).trans (hg.2 i hi)))⟩

theorem zp_monic (G : List Int) (e : Nat) (h : MonicD intR G e) : NumField.Monic G ∧ NumField.degZ G = e := by
  have hv : ZPDeg.VanAbove G e := fun i => (KronMap.cf_eq G _).trans
    (h.2 _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self e) (Nat.le_add_left (e + 1) i)))
  have hc : NumField.cf G e = 1 := (KronMap.cf_eq G e).trans h.1
  refine ⟨CompY1.monic_of_top G e hv hc, ZPDeg2.deg_of_top G e hv (fun h0 => ?_)⟩
  have h2 : (1 : Int) = 0 := hc.symm.trans h0
  exact Int.noConfusion h2 (fun h' => Nat.noConfusion h')

/-- **Gauss: IrrQ f ⇒ f is irreducible in ℚ[x].** -/
theorem gauss_irr (f : List Int) (n : Nat) (hf : MonicD intR f n) (hirr : NumField.IrrQ f) :
    LibIrrDomain.Irr (polRing ratR ratFT.Z) (mk ratR ratFT.Z (f.map castH.f)) := fun d e hde => by
  have hfQ : MonicD ratR (f.map castH.f) n :=
    ⟨(coef_mapH intR ratR castH f n).trans (congrArg castQ hf.1),
      fun i hi => (coef_mapH intR ratR castH f i).trans (congrArg castQ (hf.2 i hi))⟩
  have hdz : d = (polRing ratR ratFT.Z).zero → False := fun h0 => by
    rw [h0] at hde
    exact fq_nz _ n hfQ (hde.trans (by lib_ring))
  have hez : e = (polRing ratR ratFT.Z).zero → False := fun h0 => by
    rw [h0] at hde
    exact fq_nz _ n hfQ (hde.trans (by lib_ring))
  cases TragerIrr.unit_or_monic ratR ratFT d hdz with
  | inl hu => exact Or.inl hu
  | inr hd =>
  cases TragerIrr.unit_or_monic ratR ratFT e hez with
  | inl hu => exact Or.inr hu
  | inr he =>
  obtain ⟨c, dm, e1, hd1, hdm⟩ := hd
  obtain ⟨c', em, e2, he1, hem⟩ := he
  exfalso
  have e3 : mk ratR ratFT.Z (f.map castH.f)
      = mk ratR ratFT.Z (scal ratR (ratR.mul c c') (mulR ratR dm.1 em.1)) := by
    rw [hde, hd1, he1, mk_scal, mk_cmul, mk_mul, mk_val, mk_val]
    lib_ring
  have hP := MonicD.mul_monic ratR em.1 (e2 + 1) hem (e1 + 1) dm.1 hdm
  have hk := top_one _ _ _ _ _ hP hfQ (ext_of_mk ratR ratFT.Z _ _ e3)
  have hprod : Ext ratR (mulR ratR dm.1 em.1) (f.map castH.f) := fun i => by
    rw [ext_of_mk ratR ratFT.Z _ _ e3 i, coef_scal, hk]
    lib_ring
  have hprod' : Ext ratR (mulR ratR em.1 dm.1) (f.map castH.f) :=
    ext_trans ratR _ _ _ (ext_of_mk ratR ratFT.Z _ _ (by rw [mk_mul, mk_mul]; lib_ring)) hprod
  obtain ⟨a, G, hG⟩ := clear_den dm.1
  obtain ⟨b, H, hH⟩ := clear_den em.1
  obtain ⟨G0, hG0⟩ := GaussDesc.gauss_desc dm.1 em.1 f (e1 + 1) (e2 + 1) hdm hem hprod ((a + 1) * (b + 1)) a b G H
    (Nat.le_refl _) hG hH
  obtain ⟨H0, hH0⟩ := GaussDesc.gauss_desc em.1 dm.1 f (e2 + 1) (e1 + 1) hem hdm hprod' ((b + 1) * (a + 1)) b a H G
    (Nat.le_refl _) hH hG
  have hG1 := int_of_one _ _ hG0
  have hH1 := int_of_one _ _ hH0
  have hint : Ext intR (mulR intR G0 H0) f :=
    GaussDesc.cast_inj_list _ _ (ext_trans ratR _ _ _ (map_mulR intR ratR castH H0 G0)
      (ext_trans ratR _ _ _ (mul_congr_l ratR (H0.map castH.f) (G0.map castH.f) dm.1 hG1)
        (ext_trans ratR _ _ _ (mul_congr_r ratR (H0.map castH.f) em.1 hH1 dm.1) hprod)))
  have mG := zp_monic G0 (e1 + 1) (monic_int _ _ _ hdm hG1)
  have mH := zp_monic H0 (e2 + 1) (monic_int _ _ _ hem hH1)
  have hpe : NumField.PEq (NumField.mulZ G0 H0) f := by
    apply KronMap.ext_peq
    rw [KronMap.mulZ_eq]
    exact hint
  cases hirr G0 H0 mG.1 mH.1 hpe with
  | inl h0 => exact Nat.noConfusion (mG.2.symm.trans h0)
  | inr h0 => exact Nat.noConfusion (mH.2.symm.trans h0)

end GaussIrr

#print axioms GaussIrr.q10
#print axioms GaussIrr.den_mul_aux
#print axioms GaussIrr.den_mul
#print axioms GaussIrr.den_succ
#print axioms GaussIrr.clear_den
#print axioms GaussIrr.top_one
#print axioms GaussIrr.fq_nz
#print axioms GaussIrr.int_of_one
#print axioms GaussIrr.monic_int
#print axioms GaussIrr.zp_monic
#print axioms GaussIrr.gauss_irr
