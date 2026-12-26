/-
  bsd/MapsPair.lean — BSD goal T39F-E1c-4 -14 (the cover at any two affine points): over K = Q[t]/(g), g irreducible,
  for a curve with nonzero discriminant and any two affine points (x1, y1), (x2, y2) of E(K), the cover cov E = [L9, L6]
  sends [x1, y1, 1, x2, y2, 1] to some point. The four branches:
    x1 differs from x2                   the chord (bsd/MapsChord.maps_chord)
    x1 = x2, y1 differs from y2          then y2 = -y1 - a1 x - a3 and s' = 2 y1 + a1 x + a3 is nonzero: (P, -P) goes
                                         to O (bsd/MapsOpp.maps_opp)
    x1 = x2, y1 = y2, s nonzero          the tangent (bsd/MapsDiag.maps_diag)
    x1 = x2, y1 = y2, s = 0              a point of order two goes to O (bsd/DiscK.maps_tors')
  The alternatives are decided constructively (bsd/AffSplit.x_cases, zero_cases).
    two_roots    two points with the same x: y1 = y2 or y2 = -y1 - a1 x - a3 with s' nonzero
    maps_pair    the statement
  Lean 4 core plus bsd/MapsChord, bsd/MapsOpp, bsd/MapsDiag, bsd/DiscK, bsd/AffSplit. Proofs by hand.
-/
import bsd.MapsChord
import bsd.MapsOpp
import bsd.DiscK
import bsd.AffSplit

namespace MapsPair
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **Two points with the same x: y1 = y2, or y2 is the opposite y and s' is nonzero.** -/
theorem two_roots (hnf : NF g) (E : WCurve) (x y1 y2 : Kt g)
    (h1 : evalK g (eqE E) [x.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x.1, y2.1, kone g] = []) :
    y1 = y2 ∨ (y2 = MapsOpp.negY g n hg hg1 E x y1 ∧
      (CRing.add KR (CRing.add KR (CRing.add KR y1 y1) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
        (kofIntK g n hg hg1 E.a3)).1 ≠ []) := by
  have o1 := Z3Aff6.on_curve g n hg hg1 E x y1 h1
  have o2 := Z3Aff6.on_curve g n hg hg1 E x y2 h2
  have prod : CRing.mul KR (CRing.add KR y1 (CRing.neg KR y2))
      (CRing.add KR (CRing.add KR (CRing.add KR y1 y2) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
        (kofIntK g n hg hg1 E.a3)) = CRing.zero KR := by
    have e : CRing.mul KR (CRing.add KR y1 (CRing.neg KR y2))
        (CRing.add KR (CRing.add KR (CRing.add KR y1 y2) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
          (kofIntK g n hg hg1 E.a3))
        = CRing.add KR (Z3Aff6.wF KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
            (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6) x y1)
          (CRing.neg KR (Z3Aff6.wF KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
            (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6) x y2)) := by
      unfold Z3Aff6.wF
      lib_ring
    rw [e, o1, o2]
    lib_ring
  cases KDom.dom g n hg hg1 hnf _ _ prod with
  | inl hd =>
    exact Or.inl (AffSplit.eq_of_sub g n hg hg1 y2 y1 (Subtype.ext hd))
  | inr hs =>
    have hs' : CRing.add KR (CRing.add KR (CRing.add KR y1 y2) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
        (kofIntK g n hg hg1 E.a3) = CRing.zero KR := Subtype.ext hs
    cases AffSplit.x_cases g n hg hg1 y1 y2 with
    | inl e => exact Or.inl e
    | inr hne =>
      refine Or.inr ⟨?_, fun h0 => hne ?_⟩
      · calc
          y2 = CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR y1 y2)
              (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3))
              (MapsOpp.negY g n hg hg1 E x y1) := by
            unfold MapsOpp.negY
            lib_ring
          _ = CRing.add KR (CRing.zero KR) (MapsOpp.negY g n hg hg1 E x y1) := by rw [hs']
          _ = MapsOpp.negY g n hg hg1 E x y1 := by lib_ring
      · have z : CRing.add KR (CRing.add KR (CRing.add KR y1 y1) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
            (kofIntK g n hg hg1 E.a3) = CRing.zero KR := Subtype.ext h0
        have e : y1 = y2 := by
          calc y1 = CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR y1 y1)
                (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3))
                (CRing.neg KR (CRing.add KR (CRing.add KR (CRing.add KR y1 y2)
                  (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)))) y2 := by lib_ring
            _ = CRing.add KR (CRing.add KR (CRing.zero KR) (CRing.neg KR (CRing.zero KR))) y2 := by rw [z, hs']
            _ = y2 := by lib_ring
        rw [e]

/-- **The cover sends any two affine points of E(K) to a point.** -/
theorem maps_pair (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = []) :
    ∃ w, MapsTo g (MapsAtO.cov E) ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val) w := by
  cases AffSplit.x_cases g n hg hg1 x1 x2 with
  | inr hx => exact ⟨_, MapsChord.maps_chord g n hg hg1 hnf hone E x1 y1 x2 y2 h1 h2 hx⟩
  | inl ex =>
    rw [← ex] at h2 ⊢
    cases two_roots g n hg hg1 hnf E x1 y1 y2 h1 h2 with
    | inl ey =>
      rw [← ey]
      cases AffSplit.zero_cases g n hg hg1 (Diag9K.sK g n hg hg1 E x1 y1) with
      | inl hs =>
        exact ⟨_, DiscK.maps_tors' g n hg hg1 hnf hone E hd x1 y1 h1 (congrArg Subtype.val hs)⟩
      | inr hs =>
        exact ⟨_, MapsDiag.maps_diag g n hg hg1 hnf hone E x1 y1 h1 hs⟩
    | inr ho =>
      obtain ⟨ey, hs⟩ := ho
      rw [ey]
      exact ⟨_, MapsOpp.maps_opp g n hg hg1 hnf hone E x1 y1 h1 hs⟩

end

end MapsPair

#print axioms MapsPair.two_roots
#print axioms MapsPair.maps_pair
