/-
  hodge/P1OctRem.lean — HODGE goal HC-T1c-d (second piece): the first-order remainders of the octahedral lifts are
  exact squares in h. With q' = q + h d and m' = m + h e (the bump, hodge/P1OctBump q_bump, m_bump):
    upper lift (1, q):              σ(q') − σ(q) − h·(0, d) = 0                         (rem_up1, rem_up2)
    lower lift (2m q̄, 2|q|²+2−2m):  first  coordinate remainder = h²·2e·d̄              (rem_lo1)
                                     second coordinate remainder = h²·2|d|²              (rem_lo2)
  so the remainder is bounded by h² times a bound of e, d on the simplex (the C¹ clause of IsSmooth, step -d3).
  Lean 4 core plus hodge/P1OctBump. Proofs by hand (lib_ring over ratR).
-/
import hodge.P1OctBump

namespace P1OctRem
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctPt P1OctFace P1OctBump

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-! ## Scalar identities -/

theorem lo1x (a1 d1 a2 d2 m e h : Q) :
    A (A (M (A (A m (M h e)) (A m (M h e))) (A a1 (M h d1))) (N (M (A m m) a1))) (N (A (M h (A (M (A m m) d1) (M (A e e) a1))) (N (M ratR.zero (A (M (A m m) (N d2)) (M (A e e) (N a2)))))))
    = M (M h h) (M (A e e) d1) := by
  lib_ring

theorem lo1y (a1 d1 a2 d2 m e h : Q) :
    A (A (M (A (A m (M h e)) (A m (M h e))) (N (A a2 (M h d2)))) (N (M (A m m) (N a2))))
      (N (A (M h (A (M (A m m) (N d2)) (M (A e e) (N a2)))) (M ratR.zero (A (M (A m m) d1) (M (A e e) a1)))))
    = M (M h h) (M (A e e) (N d2)) := by
  lib_ring

theorem lo2x (a1 d1 a2 d2 m e h : Q) :
    A (A (A (A (A (A (M (A a1 (M h d1)) (A a1 (M h d1))) (M (A a2 (M h d2)) (A a2 (M h d2))))
                 (A (M (A a1 (M h d1)) (A a1 (M h d1))) (M (A a2 (M h d2)) (A a2 (M h d2)))))
              (A ratR.one ratR.one)) (N (A (A m (M h e)) (A m (M h e)))))
        (N (A (A (A (A (M a1 a1) (M a2 a2)) (A (M a1 a1) (M a2 a2))) (A ratR.one ratR.one)) (N (A m m)))))
      (N (A (M h (A (A (A (A (M a1 d1) (M a2 d2)) (A (M a1 d1) (M a2 d2)))
                     (A (A (M a1 d1) (M a2 d2)) (A (M a1 d1) (M a2 d2)))) (N (A e e))))
            (N (M ratR.zero ratR.zero))))
    = M (M h h) (A (A (M d1 d1) (M d2 d2)) (A (M d1 d1) (M d2 d2))) := by
  lib_ring

theorem lo2y (a1 d1 a2 d2 e h : Q) :
    A (A ratR.zero (N ratR.zero))
      (N (A (M h ratR.zero) (M ratR.zero (A (A (A (A (M a1 d1) (M a2 d2)) (A (M a1 d1) (M a2 d2)))
                     (A (A (M a1 d1) (M a2 d2)) (A (M a1 d1) (M a2 d2)))) (N (A e e))))))
    = M (M h h) ratR.zero := by
  lib_ring

theorem upx (x d1 d2 h : Q) :
    A (A (A x (M h d1)) (N x)) (N (A (M h d1) (N (M ratR.zero d2)))) = ratR.zero := by
  lib_ring

theorem upy (y d1 d2 h : Q) :
    A (A (A y (M h d2)) (N y)) (N (A (M h d2) (M ratR.zero d1))) = ratR.zero := by
  lib_ring

theorem up0x (h : Q) :
    A (A ratR.one (N ratR.one)) (N (A (M h ratR.zero) (N (M ratR.zero ratR.zero)))) = ratR.zero := by
  lib_ring

theorem up0y (h : Q) :
    A (A ratR.zero (N ratR.zero)) (N (A (M h ratR.zero) (M ratR.zero ratR.zero))) = ratR.zero := by
  lib_ring

/-! ## The remainders of the lifts -/

/-- q' = q + h d. -/
def qb (q d : GQ) (h : Q) : GQ := gadd q (gscale h d)

/-- Lower lift, first coordinate: remainder 2e·d̄·h². -/
theorem rem_lo1 (q d : GQ) (m e h : Q) :
    gsub (gsub (gscale (addQ (addQ m (mulQ h e)) (addQ m (mulQ h e))) (gconj (qb q d h)))
        (gscale (addQ m m) (gconj q)))
      (gmul (h, zeroQ) (gadd (gscale (addQ m m) (gconj d)) (gscale (addQ e e) (gconj q))))
    = gscale (mulQ h h) (gscale (addQ e e) (gconj d)) :=
  gq _ _ (lo1x q.1 d.1 q.2 d.2 m e h) (lo1y q.1 d.1 q.2 d.2 m e h)

/-- Lower lift, second coordinate: remainder 2|d|²·h². -/
theorem rem_lo2 (q d : GQ) (m e h : Q) :
    gsub (gsub (subQ (addQ (addQ (gnorm2 (qb q d h)) (gnorm2 (qb q d h))) (addQ oneQ oneQ))
          (addQ (addQ m (mulQ h e)) (addQ m (mulQ h e))), zeroQ)
        (subQ (addQ (addQ (gnorm2 q) (gnorm2 q)) (addQ oneQ oneQ)) (addQ m m), zeroQ))
      (gmul (h, zeroQ) (subQ (addQ (addQ (reDot q d) (reDot q d)) (addQ (reDot q d) (reDot q d))) (addQ e e), zeroQ))
    = (mulQ (mulQ h h) (addQ (gnorm2 d) (gnorm2 d)), mulQ (mulQ h h) zeroQ) :=
  gq _ _ (lo2x q.1 d.1 q.2 d.2 m e h) (lo2y q.1 d.1 q.2 d.2 e h)

/-- Upper lift, second coordinate: no remainder. -/
theorem rem_up2 (q d : GQ) (h : Q) : gsub (gsub (qb q d h) q) (gmul (h, zeroQ) d) = gzero :=
  gq _ _ (upx q.1 d.1 d.2 h) (upy q.2 d.1 d.2 h)

/-- Upper lift, first coordinate (constant 1): no remainder. -/
theorem rem_up1 (h : Q) : gsub (gsub (oneQ, zeroQ) (oneQ, zeroQ)) (gmul (h, zeroQ) (zeroQ, zeroQ)) = gzero :=
  gq _ _ (up0x h) (up0y h)

/-! ## The size of an h²-remainder -/

/-- x·e² − x²·G = x(e² − δ²B) + xB(δ² − x) + x²(B − G). -/
theorem rem_split (x G B d2 e2 : Q) :
    A (M x e2) (N (M (M x x) G))
    = A (A (M x (A e2 (N (M d2 B)))) (M (M x B) (A d2 (N x)))) (M (M x x) (A B (N G))) := by
  lib_ring

/-- **h²-remainder bound**: with x = h² ≤ δ², G ≤ B and δ²B ≤ e², the squared remainder x²G is at most e²x. -/
theorem rem_le (x G B d2 e2 : Q) (hx : ratPos.nn x) (hB : ratPos.nn B) (hG : ratPos.nn (subQ B G))
    (hxd : ratPos.nn (subQ d2 x)) (hde : ratPos.nn (subQ e2 (mulQ d2 B))) :
    ratPos.nn (subQ (mulQ x e2) (mulQ (mulQ x x) G)) := by
  have e := rem_split x G B d2 e2
  show ratPos.nn (A (M x e2) (N (M (M x x) G)))
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hx hde)
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hx hB) hxd)) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hx hx) hG)

/-- gnorm2 (x·c) = x²·gnorm2 c. -/
theorem gn_scale (x : Q) (c : GQ) : gnorm2 (gscale x c) = mulQ (mulQ x x) (gnorm2 c) := by
  show A (M (M x c.1) (M x c.1)) (M (M x c.2) (M x c.2)) = M (M x x) (A (M c.1 c.1) (M c.2 c.2))
  generalize c.1 = u
  generalize c.2 = v
  lib_ring

end P1OctRem

#print axioms P1OctRem.lo1x
#print axioms P1OctRem.lo1y
#print axioms P1OctRem.lo2x
#print axioms P1OctRem.lo2y
#print axioms P1OctRem.upx
#print axioms P1OctRem.upy
#print axioms P1OctRem.up0x
#print axioms P1OctRem.up0y
#print axioms P1OctRem.rem_lo1
#print axioms P1OctRem.rem_lo2
#print axioms P1OctRem.rem_up2
#print axioms P1OctRem.rem_up1
#print axioms P1OctRem.rem_split
#print axioms P1OctRem.rem_le
#print axioms P1OctRem.gn_scale
