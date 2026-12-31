/-
  bsd/WAffAdd.lean — BSD goal T39F-E1e-3g (window 1's chord-tangent sum satisfies the addition relation): over
  K = Q[t]/(g), g in normal form with 1 /= 0, take the field datum bsd/KFD.kFD and the coefficients a1, a2, a3, a4 of
  E as elements of K. For two affine points (x1, y1), (x2, y2) of E, the sum WeierBridge.waddA of window 1
  (lang/WeierBridge, chord when x1 /= x2, O when x1 = x2 and s = 0, tangent otherwise, s = y1 + y2 + a1 x2 + a3)
  written as a projective triple (fromPt: O to [0 : 1 : 0], (x, y) to [x : y : 1]) satisfies
  stmt/bsdf/Sha.AffAddK. With bsd/AffUniq.aff_uniq this identifies the value of the addition cover with window 1's
  group law, the step that carries window 1's associativity (ChordGroupAssocAll.assoc_full through
  WeierBridge.weier_assoc) to clause 3 of the trivial torsor (bsd/TrivC3.AssocCov).
    fromPt     a point of window 1's type as a projective triple
    prop_refl  PropK is reflexive
    w_aff      the statement
  Lean 4 core plus bsd/KFD, bsd/TanBridge, bsd/TanLam and lang/WeierBridge (window 1, via lib_shared). Proofs by hand.
-/
import bsd.KFD
import bsd.TanBridge
import bsd.TanLam
import lang.WeierBridge

namespace WAffAdd
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt
  ChordGroup WeierBridge

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

/-- A point of window 1's type as a projective triple. -/
def fromPt : Pt (Kt g) → List QP
  | Pt.O => OK g
  | Pt.A x y => [x.1, y.1, kone g]

include hg hg1 in
/-- PropK is reflexive. -/
theorem prop_refl (v : List QP) : PropK g v v := fun _ _ => kmul_comm g n hg hg1 _ _

include hg hg1 in
/-- **Window 1's sum of two affine points of E satisfies AffAddK.** -/
theorem w_aff (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = []) :
    AffAddK g E x1.1 y1.1 x2.1 y2.1 (fromPt g (waddA (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone)
      (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) x1 y1 x2 y2)) := by
  generalize hF : KFD.kFD g n hg hg1 hnf hone = F
  unfold waddA
  cases hb : F.isz (CRing.add (kRing g n hg hg1) x1 (CRing.neg (kRing g n hg hg1) x2)) with
  | false =>
    have hd : x1.1 ≠ x2.1 := fun e => by
      have ex : x1 = x2 := Subtype.ext e
      have hz : F.isz (CRing.add (kRing g n hg hg1) x1 (CRing.neg (kRing g n hg hg1) x2)) = true := isz_of_zero (kRing g n hg hg1) F _ (by rw [ex]; lib_ring)
      rw [hz] at hb
      exact Bool.noConfusion hb
    have hi := F.hi _ hb
    have e1 : CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y1 (CRing.neg (kRing g n hg hg1) y2)) (F.inv (CRing.add (kRing g n hg hg1) x1 (CRing.neg (kRing g n hg hg1) x2))))
        (CRing.add (kRing g n hg hg1) x2 (CRing.neg (kRing g n hg hg1) x1)) = CRing.add (kRing g n hg hg1) y2 (CRing.neg (kRing g n hg hg1) y1) := by
      have k : CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y1 (CRing.neg (kRing g n hg hg1) y2)) (F.inv (CRing.add (kRing g n hg hg1) x1 (CRing.neg (kRing g n hg hg1) x2))))
          (CRing.add (kRing g n hg hg1) x2 (CRing.neg (kRing g n hg hg1) x1)) = CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y2 (CRing.neg (kRing g n hg hg1) y1))
            (CRing.mul (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y2 (CRing.neg (kRing g n hg hg1) y1))
              (CRing.add (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) (F.inv (CRing.add (kRing g n hg hg1) x1 (CRing.neg (kRing g n hg hg1) x2))) (CRing.add (kRing g n hg hg1) x1 (CRing.neg (kRing g n hg hg1) x2))) (CRing.neg (kRing g n hg hg1) (CRing.one (kRing g n hg hg1))))) := by
        generalize F.inv (CRing.add (kRing g n hg hg1) x1 (CRing.neg (kRing g n hg hg1) x2)) = e
        lib_ring
      rw [k, hi]
      lib_ring
    unfold AffAddK
    intro c s
    refine ⟨fun h => (hd h.1).elim, fun _ => ⟨(CRing.mul (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y1 (CRing.neg (kRing g n hg hg1) y2)) (F.inv (CRing.add (kRing g n hg hg1) x1 (CRing.neg (kRing g n hg hg1) x2)))).1,
      (CRing.mul (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y1 (CRing.neg (kRing g n hg hg1) y2)) (F.inv (CRing.add (kRing g n hg hg1) x1 (CRing.neg (kRing g n hg hg1) x2)))).2,
      Or.inl ⟨hd, congrArg Subtype.val e1⟩, prop_refl g n hg hg1 _⟩⟩
  | true =>
    have ex : x1 = x2 := eq_of_isz (kRing g n hg hg1) F x1 x2 hb
    cases hb2 : F.isz (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y1 y2) (CRing.mul (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) x2)) (kofIntK g n hg hg1 (LawTup9.aρ E 2))) with
    | true =>
      have hs := F.hz _ hb2
      unfold AffAddK
      intro c s
      exact ⟨fun _ => prop_refl g n hg hg1 _, fun hn => (hn ⟨congrArg Subtype.val ex, congrArg Subtype.val hs⟩).elim⟩
    | false =>
      have hsn : ¬ (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y1 y2) (CRing.mul (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) x2)) (kofIntK g n hg hg1 (LawTup9.aρ E 2))).1 = [] := fun e => by
        have hz : F.isz (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y1 y2) (CRing.mul (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) x2)) (kofIntK g n hg hg1 (LawTup9.aρ E 2))) = true := isz_of_zero (kRing g n hg hg1) F _ (Subtype.ext e)
        rw [hz] at hb2
        exact Bool.noConfusion hb2
      have ey := (TanLam.tan_lam g n hg hg1 hnf E x1 y1 x2 y2 h1 h2 (congrArg Subtype.val ex) hsn).1
      subst ex
      have ey' := ey.symm
      subst ey'
      have hi := F.hi _ hb2
      have hL : CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) (tnum (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) x1 y1) (F.inv (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y1 y1) (CRing.mul (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) x1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)))))
          (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) (castZ (kRing g n hg hg1) 2) y1) (CRing.mul (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) x1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)))
          = CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) (castZ (kRing g n hg hg1) 3) (CRing.mul (kRing g n hg hg1) x1 x1))
              (CRing.mul (kRing g n hg hg1) (castZ (kRing g n hg hg1) 2) (CRing.mul (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) x1))) (kofIntK g n hg hg1 (LawTup9.aρ E 3)))
            (CRing.neg (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) y1)) := by
        have k : CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) (tnum (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) x1 y1) (F.inv (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y1 y1) (CRing.mul (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) x1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)))))
            (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) (castZ (kRing g n hg hg1) 2) y1) (CRing.mul (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) x1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)))
            = CRing.add (kRing g n hg hg1) (tnum (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) x1 y1)
              (CRing.mul (kRing g n hg hg1) (tnum (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) x1 y1)
                (CRing.add (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) (F.inv (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y1 y1) (CRing.mul (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) x1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)))) (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y1 y1) (CRing.mul (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) x1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2))))
                  (CRing.neg (kRing g n hg hg1) (CRing.one (kRing g n hg hg1))))) := by
          generalize F.inv (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y1 y1) (CRing.mul (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) x1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2))) = e
          unfold tnum
          lib_ring
        rw [k, hi]
        unfold tnum
        lib_ring
      have hT := TanBridge.tan_aff g n hg hg1 E x1 y1 _ hL
      unfold AffAddK
      intro c s
      exact ⟨fun h => (hsn h.2).elim, fun _ => ⟨_, (CRing.mul (kRing g n hg hg1) (tnum (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) x1 y1)
        (F.inv (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y1 y1) (CRing.mul (kRing g n hg hg1) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) x1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2))))).2, Or.inr ⟨rfl, hT⟩, prop_refl g n hg hg1 _⟩⟩

end

end WAffAdd

#print axioms WAffAdd.fromPt
#print axioms WAffAdd.prop_refl
#print axioms WAffAdd.w_aff
