/-
  bsd/ChordOnK.lean — T39F-E1c (the sum lies on E, over K): for K = Q[t]/(g) with NF g and a Weierstrass curve E,
  the chord sum of two points [x1 : y1 : 1], [x2 : y2 : 1] of E(K) with x1 /= x2 (slope l, l (x2 - x1) = y2 - y1)
  and the tangent sum at a point with l F_y = -F_x are again points [x3 : y3 : 1] of E(K), by bsd/ChordOn over the
  domain K (bsd/KDom) and the affine form of eqE (bsd/Z3Aff6).
    kdom, sub_nz        K has no zero divisors; x1 /= x2 gives x2 - x1 /= 0
    of_wF               wF = 0 gives eqE = 0 at [x : y : 1]
    chord_on_k          the chord sum is on E
    tan_on_k            the tangent sum is on E
  Lean 4 core plus bsd/ChordOn, bsd/Z3Aff6, bsd/KDom. Proofs by hand.
-/
import bsd.ChordOn
import bsd.Z3Aff6
import bsd.KDom

namespace ChordOnK
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt
  KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **K has no zero divisors.** -/
theorem kdom (hnf : NF g) : ∀ a b : Kt g, CRing.mul KR a b = CRing.zero KR → a = CRing.zero KR ∨ b = CRing.zero KR :=
  fun a b h => match KDom.dom g n hg hg1 hnf a b h with
    | Or.inl e => Or.inl (Subtype.ext e)
    | Or.inr e => Or.inr (Subtype.ext e)

theorem sub_nz (x1 x2 : Kt g) (hd : x1.1 ≠ x2.1) : CRing.add KR x2 (CRing.neg KR x1) ≠ CRing.zero KR := fun e' => by
  apply hd
  have t : x2 = x1 :=
    calc x2 = CRing.add KR (CRing.add KR x2 (CRing.neg KR x1)) x1 := by lib_ring
      _ = CRing.add KR (CRing.zero KR) x1 := by rw [e']
      _ = x1 := by lib_ring
  exact (congrArg Subtype.val t).symm

/-- **wF = 0 puts [x : y : 1] on the curve.** -/
theorem of_wF (E : WCurve) (x y : Kt g)
    (h : Z3Aff6.wF KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
      (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6) x y = CRing.zero KR) :
    evalK g (eqE E) [x.1, y.1, kone g] = [] := by
  have e := eval_val g n hg hg1 (eqE E) [x, y, CRing.one KR]
  rw [Z3Aff6.eval_aff_g] at e
  have hX : CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR
      (CRing.mul KR (kofIntK g n hg hg1 1) (CRing.mul KR y y))
      (CRing.mul KR (kofIntK g n hg hg1 E.a1) (CRing.mul KR x y)))
      (CRing.mul KR (kofIntK g n hg hg1 E.a3) y))
      (CRing.mul KR (kofIntK g n hg hg1 (-1)) (CRing.mul KR x (CRing.mul KR x x))))
      (CRing.mul KR (kofIntK g n hg hg1 (-E.a2)) (CRing.mul KR x x)))
      (CRing.mul KR (kofIntK g n hg hg1 (-E.a4)) x)) (kofIntK g n hg hg1 (-E.a6)) = CRing.zero KR := by
    rw [kofIntK_neg g n hg hg1 E.a2, kofIntK_neg g n hg hg1 E.a4, kofIntK_neg g n hg hg1 E.a6,
      kofIntK_neg g n hg hg1 1, kofIntK_one g n hg hg1, ← h]
    unfold Z3Aff6.wF
    lib_ring
  exact e.symm.trans (congrArg Subtype.val hX)

/-- **The chord sum is a point of E(K).** -/
theorem chord_on_k (hnf : NF g) (E : WCurve) (x1 y1 x2 y2 l : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (hd : x1.1 ≠ x2.1) (hl : CRing.mul KR l (CRing.add KR x2 (CRing.neg KR x1)) = CRing.add KR y2 (CRing.neg KR y1)) :
    evalK g (eqE E)
      [(ChordOn.x3c KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) l x1 x2).1,
       (ChordOn.y3c KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a3) l x1 y1
         (ChordOn.x3c KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) l x1 x2)).1, kone g] = [] :=
  of_wF g n hg hg1 E _ _
    (ChordOn.chord_on KR (kdom g n hg hg1 hnf) _ _ _ _ _ l x1 y1 x2 y2
      (Z3Aff6.on_curve g n hg hg1 E x1 y1 h1) (Z3Aff6.on_curve g n hg hg1 E x2 y2 h2) (sub_nz g n hg hg1 x1 x2 hd) hl)

/-- **The tangent sum is a point of E(K).** -/
theorem tan_on_k (E : WCurve) (x1 y1 l : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = [])
    (ht : CRing.mul KR l (CRing.add KR (CRing.add KR (CRing.add KR y1 y1) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1))
        (kofIntK g n hg hg1 E.a3))
      = CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR x1 x1) (CRing.mul KR x1 x1))
          (CRing.mul KR x1 x1)) (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 E.a2) x1)
          (CRing.mul KR (kofIntK g n hg hg1 E.a2) x1)))
          (CRing.add KR (kofIntK g n hg hg1 E.a4) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) y1)))) :
    evalK g (eqE E)
      [(ChordOn.x3c KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) l x1 x1).1,
       (ChordOn.y3c KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a3) l x1 y1
         (ChordOn.x3c KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) l x1 x1)).1, kone g] = [] :=
  of_wF g n hg hg1 E _ _
    (ChordOn.tan_on KR _ _ _ _ _ l x1 y1 (Z3Aff6.on_curve g n hg hg1 E x1 y1 h1) ht)

end

end ChordOnK

#print axioms ChordOnK.kdom
#print axioms ChordOnK.sub_nz
#print axioms ChordOnK.of_wF
#print axioms ChordOnK.chord_on_k
#print axioms ChordOnK.tan_on_k
