/-
  bsd/CovW.lean — BSD goal T39F-E1e-3h (the addition cover agrees with window 1's group law at affine points): over
  K = Q[t]/(g), g in normal form with 1 /= 0, for two affine points (x1, y1), (x2, y2) of E with disc E /= 0, every
  value w of the cover MapsAtO.cov E at [x1, y1, 1, x2, y2, 1] is proportional to window 1's sum
  WeierBridge.waddA written as a projective triple (bsd/WAffAdd.fromPt). In each case a known value v of the cover
  satisfies AffAddK:
    x1 /= x2                    the six-term value (bsd/MapsChord.maps_chord, bsd/ChordAdd.aff_chord)
    x1 = x2, y1 = y2, s = 0     O (bsd/DiscK.maps_tors')
    x1 = x2, y1 = y2, s /= 0    the nine-term value (bsd/MapsDiag.maps_diag, bsd/TanAdd.aff_tan)
    x1 = x2, y2 = -y1, s /= 0   O (bsd/MapsOpp.maps_opp)
  so w ~ v (bsd/MapsUniq2), v ~ fromPt(waddA) (bsd/AffUniq.aff_uniq with bsd/WAffAdd.w_aff), and v is nonzero (it is
  a value of the cover), which gives w ~ fromPt(waddA) (bsd/PropTrans.prop_trans).
    from_K     the entries of fromPt are elements of K
    cov_via    the step through a value v satisfying AffAddK
    cov_w      the statement
  Lean 4 core plus bsd/WAffAdd, bsd/MapsPairP, bsd/AffRel, bsd/TanAdd, bsd/MapsUniq2. Proofs by hand.
-/
import bsd.WAffAdd
import bsd.MapsPairP
import bsd.AffRel
import bsd.TanAdd
import bsd.MapsUniq2

namespace CovW
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt
  ChordGroup WeierBridge

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
/-- The entries of fromPt are elements of K. -/
theorem from_K : ∀ P : Pt (Kt g), ∀ a, a ∈ WAffAdd.fromPt g P → KElt g a
  | Pt.O, a, h => AffRel.xs_elt g [CRing.zero (kRing g n hg hg1), CRing.one (kRing g n hg hg1), CRing.zero (kRing g n hg hg1)] a h
  | Pt.A x y, a, h => AffRel.xs_elt g [x, y, CRing.one (kRing g n hg hg1)] a h

/-- **The step through a value v of the cover that satisfies AffAddK.** -/
theorem cov_via (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (w v : List QP) (hwK : ∀ a, a ∈ w → KElt g a) (hvK : ∀ a, a ∈ v → KElt g a)
    (hw : MapsTo g (MapsAtO.cov E) ([x1, y1, CRing.one (kRing g n hg hg1), x2, y2, CRing.one (kRing g n hg hg1)].map Subtype.val) w)
    (hv : MapsTo g (MapsAtO.cov E) ([x1, y1, CRing.one (kRing g n hg hg1), x2, y2, CRing.one (kRing g n hg hg1)].map Subtype.val) v)
    (hA : AffAddK g E x1.1 y1.1 x2.1 y2.1 v) :
    PropK g w (WAffAdd.fromPt g (waddA (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) x1 y1 x2 y2)) := by
  have hx := AffRel.xs_elt g [x1, y1, CRing.one (kRing g n hg hg1), x2, y2, CRing.one (kRing g n hg hg1)]
  have hFK := from_K g n hg hg1 (waddA (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) x1 y1 x2 y2)
  have p1 := MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w v hx hwK hvK hw hv
  have p2 := AffUniq.aff_uniq g n hg hg1 hnf hone E x1 y1 x2 y2 h1 h2 v _ hvK hFK hA
    (WAffAdd.w_aff g n hg hg1 hnf hone E x1 y1 x2 y2 h1 h2)
  obtain ⟨a, ha, hne⟩ := hv.1
  obtain ⟨k, hk⟩ := MapsUniq.mem_idx a hne v ha
  exact PropTrans.prop_trans g n hg hg1 hnf w v _ hwK hvK hFK k hk p1 p2

/-- **Every value of the cover at two affine points is proportional to window 1's sum.** -/
theorem cov_w (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (w : List QP) (hwK : ∀ a, a ∈ w → KElt g a)
    (hw : MapsTo g (MapsAtO.cov E) ([x1, y1, CRing.one (kRing g n hg hg1), x2, y2, CRing.one (kRing g n hg hg1)].map Subtype.val) w) :
    PropK g w (WAffAdd.fromPt g (waddA (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) x1 y1 x2 y2)) := by
  cases AffSplit.x_cases g n hg hg1 x1 x2 with
  | inr hx =>
    exact cov_via g n hg hg1 hnf hone E x1 y1 x2 y2 h1 h2 w _ hwK
      (MapsScale.val_K g n hg hg1 [x1, y1, CRing.one (kRing g n hg hg1), x2, y2, CRing.one (kRing g n hg hg1)] _) hw
      (MapsChord.maps_chord g n hg hg1 hnf hone E x1 y1 x2 y2 h1 h2 hx)
      (ChordAdd.aff_chord g n hg hg1 hnf E x1 y1 x2 y2 h1 h2 hx)
  | inl ex =>
    subst ex
    cases MapsPair.two_roots g n hg hg1 hnf E x1 y1 y2 h1 h2 with
    | inl ey =>
      subst ey
      cases AffSplit.zero_cases g n hg hg1 (Diag9K.sK g n hg hg1 E x1 y1) with
      | inl hs =>
        have hs' := congrArg Subtype.val hs
        exact cov_via g n hg hg1 hnf hone E x1 y1 x1 y1 h1 h1 w (OK g) hwK (from_K g n hg hg1 Pt.O) hw
          (DiscK.maps_tors' g n hg hg1 hnf hone E hd x1 y1 h1 hs')
          (by
            unfold AffAddK
            intro c s
            exact ⟨fun _ => WAffAdd.prop_refl g n hg hg1 _, fun hn => (hn ⟨rfl, hs'⟩).elim⟩)
      | inr hs =>
        exact cov_via g n hg hg1 hnf hone E x1 y1 x1 y1 h1 h1 w _ hwK
          (MapsScale.val_K g n hg hg1 [x1, y1, CRing.one (kRing g n hg hg1), x1, y1, CRing.one (kRing g n hg hg1)] _) hw
          (MapsDiag.maps_diag g n hg hg1 hnf hone E x1 y1 h1 hs)
          (TanAdd.aff_tan g n hg hg1 hnf E x1 y1 x1 y1 h1 h1 rfl hs)
    | inr ho =>
      obtain ⟨ey, hs⟩ := ho
      subst ey
      have hz : CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) (CRing.add (kRing g n hg hg1) y1 (MapsOpp.negY g n hg hg1 E x1 y1))
          (CRing.mul (kRing g n hg hg1) (kofIntK g n hg hg1 E.a1) x1)) (kofIntK g n hg hg1 E.a3) = CRing.zero (kRing g n hg hg1) := by
        unfold MapsOpp.negY
        lib_ring
      have hz' := congrArg Subtype.val hz
      exact cov_via g n hg hg1 hnf hone E x1 y1 x1 (MapsOpp.negY g n hg hg1 E x1 y1) h1 h2 w (OK g) hwK
        (from_K g n hg hg1 Pt.O) hw (MapsOpp.maps_opp g n hg hg1 hnf hone E x1 y1 h1 hs)
        (by
          unfold AffAddK
          intro c s
          exact ⟨fun _ => WAffAdd.prop_refl g n hg hg1 _, fun hn => (hn ⟨rfl, hz'⟩).elim⟩)

end

end CovW

#print axioms CovW.from_K
#print axioms CovW.cov_via
#print axioms CovW.cov_w
