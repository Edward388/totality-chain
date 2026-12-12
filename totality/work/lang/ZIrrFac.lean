/-
  lang/ZIrrFac — every monic integer polynomial of positive degree has a monic factor irreducible in Gauss form
  (LGL P2d-0, T4, Tr20a). Repeat Kronecker's decision (lang/KronIrr.irr_or_split) on the left factor; the degree
  drops at every split (ZPDeg2.deg_mul_monic).
      Monic f, 1 ≤ deg f  ⇒  f = h g with g monic, IrrQ g, 1 ≤ deg g.                          (irr_factor)
  Also: equal polynomials have equal degree (deg_peq); a monic g is MonicD of degree degZ g (monicD_of).
    le_dest, one_ne, deg_peq, monic_peq, monicD_of, irr_factor
  Lean 4 core plus lang/KronIrr and lang/ZPDeg2; proofs by hand, no axioms.
-/
import lang.KronIrr
import lang.ZPDeg2
import lang.MonicD

namespace ZIrrFac

open DetChain
open LibInt (intR)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (mulR mul_congr_l mul_congr_r)
open NumField (ZP Monic IrrQ degZ PEq mulZ cf)
open MonicD (MonicD)

/-- a ≤ b ⇒ b = a + r. -/
theorem le_dest : ∀ {a b : Nat}, a ≤ b → Exists fun r : Nat => b = a + r
  | _, _, Nat.le.refl => ⟨0, rfl⟩
  | _, _, Nat.le.step h =>
    match le_dest h with
    | ⟨r, hr⟩ => ⟨r + 1, congrArg Nat.succ hr⟩

theorem one_ne (h : (1 : Int) = 0) : False := Int.noConfusion h (fun h' => Nat.noConfusion h')

/-- **equal polynomials, one monic, have equal degree.** -/
theorem deg_peq (p f : ZP) (hf : Monic f) (h : PEq p f) : degZ p = degZ f :=
  have t := ZPDeg2.monic_top f hf
  ZPDeg2.deg_of_top p (degZ f) (fun i => (h _).trans (t.1 i)) (fun h0 => one_ne (t.2.symm.trans ((h _).symm.trans h0)))

theorem monic_peq (p f : ZP) (hf : Monic f) (h : PEq p f) : Monic p :=
  have t := ZPDeg2.monic_top f hf
  CompY1.monic_of_top p (degZ f) (fun i => (h _).trans (t.1 i)) ((h _).trans t.2)

/-- **a monic g is MonicD of degree degZ g.** -/
theorem monicD_of (g : ZP) (hg : Monic g) : MonicD intR g (degZ g) := by
  have t := ZPDeg2.monic_top g hg
  refine ⟨(KronMap.cf_eq g _).symm.trans t.2, fun i hi => ?_⟩
  obtain ⟨r, hr⟩ := le_dest hi
  rw [hr]
  have e : degZ g + 1 + r = r + (degZ g + 1) := FTAChain.nadd_comm _ _
  rw [e]
  exact (KronMap.cf_eq g _).symm.trans (t.1 r)

/-- **a monic IrrQ factor of positive degree.** -/
theorem irr_factor : ∀ (N : Nat) (f : ZP), Monic f → 1 ≤ degZ f → degZ f ≤ N →
    Exists fun g : ZP => Exists fun h : ZP => Monic g ∧ IrrQ g ∧ 1 ≤ degZ g ∧ PEq (mulZ h g) f
  | 0, _, _, h1, hN => absurd (Nat.le_trans h1 hN) (Nat.not_succ_le_zero 0)
  | N + 1, f, hf, h1, hN =>
    match KronIrr.irr_or_split f hf with
    | Or.inl hi => ⟨f, [1], hf, hi, h1, KronMap.ext_peq _ _ (by
        rw [KronMap.mulZ_eq]
        exact Found.Mot59.one_mul intR f)⟩
    | Or.inr ⟨g, h, mg, mh, he, dg, dh⟩ => by
      have hd : degZ h + degZ g = degZ f :=
        (ZPDeg2.deg_mul_monic g h mg mh).symm.trans (deg_peq (mulZ g h) f hf he)
      have hgN : degZ g ≤ N := by
        apply Nat.le_of_succ_le_succ
        show degZ g + 1 ≤ N + 1
        have e : degZ g + 1 = 1 + degZ g := FTAChain.nadd_comm _ _
        rw [e]
        exact Nat.le_trans (Nat.add_le_add_right dh (degZ g)) (Nat.le_trans (Nat.le_of_eq hd) hN)
      obtain ⟨g', h', mg', ig', dg', pe'⟩ := irr_factor N g mg dg hgN
      refine ⟨g', mulZ h h', mg', ig', dg', KronMap.ext_peq _ _ ?_⟩
      have e1 : Ext intR (mulR intR h' g') g := by
        have p := KronMap.peq_ext _ _ pe'
        rw [KronMap.mulZ_eq] at p
        exact p
      have e2 : Ext intR (mulR intR g h) f := by
        have p := KronMap.peq_ext _ _ he
        rw [KronMap.mulZ_eq] at p
        exact p
      rw [KronMap.mulZ_eq, KronMap.mulZ_eq]
      exact ext_trans intR _ _ _ (Found.Mot59.mul_assoc' intR h' g' h)
        (ext_trans intR _ _ _ (mul_congr_r intR _ _ e1 h)
          (ext_trans intR _ _ _ (Found.Mot59.mul_comm' intR h g) e2))

end ZIrrFac

#print axioms ZIrrFac.le_dest
#print axioms ZIrrFac.one_ne
#print axioms ZIrrFac.deg_peq
#print axioms ZIrrFac.monic_peq
#print axioms ZIrrFac.monicD_of
#print axioms ZIrrFac.irr_factor
