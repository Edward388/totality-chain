/-
  hodge/HomFS.lean — HODGE goal HC-R2a-2 (homogeneity of the Fubini–Study form, the entries): for l with |l|^2
  nonzero, the Fubini–Study entries of stmt/hodgef/Alg.hFS scale as
      hFS (l z) j k = |l|^(-2) hFS z j k,
  since r(l z) = |l|^2 r(z) and conj(l z_j)(l z_k) = |l|^2 conj(z_j) z_k (hodge/HomTools), and
  1/(|l|^4 r^2) = |l|^(-2) |l|^(-2) r^(-2) (hodge/HomInv; r may be zero).
    conj_scale, sub_scale, fin, dscale   component identities
    hfs_scale                            the statement
  Lean 4 core plus hodge/HomTools, hodge/HomInv, stmt/hodgef/Alg. Proofs by hand.
-/
import hodge.IteHand
import hodge.HomTools
import hodge.HomInv
import stmt.hodgef.Alg

namespace HomFS
open Open.HodgeF LibRat Open.RQ LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem conj_scale (l1 l2 p1 p2 q1 q2 : Q) :
    gmul (gconj (gmul (l1, l2) (p1, p2))) (gmul (l1, l2) (q1, q2))
      = gmul (gnorm2 (l1, l2), zeroQ) (gmul (gconj (p1, p2)) (q1, q2)) := by
  have e1 : (A (M (A (M l1 p1) (N (M l2 p2))) (A (M l1 q1) (N (M l2 q2)))) (N (M (N (A (M l1 p2) (M l2 p1))) (A (M l1 q2) (M l2 q1))))) = (A (M (A (M l1 l1) (M l2 l2)) (A (M p1 q1) (N (M (N p2) q2)))) (N (M ratR.zero (A (M p1 q2) (M (N p2) q1))))) := by lib_ring
  have e2 : (A (M (A (M l1 p1) (N (M l2 p2))) (A (M l1 q2) (M l2 q1))) (M (N (A (M l1 p2) (M l2 p1))) (A (M l1 q1) (N (M l2 q2))))) = (A (M (A (M l1 l1) (M l2 l2)) (A (M p1 q2) (M (N p2) q1))) (M ratR.zero (A (M p1 q1) (N (M (N p2) q2))))) := by lib_ring
  show ((A (M (A (M l1 p1) (N (M l2 p2))) (A (M l1 q1) (N (M l2 q2)))) (N (M (N (A (M l1 p2) (M l2 p1))) (A (M l1 q2) (M l2 q1))))), (A (M (A (M l1 p1) (N (M l2 p2))) (A (M l1 q2) (M l2 q1))) (M (N (A (M l1 p2) (M l2 p1))) (A (M l1 q1) (N (M l2 q2)))))) = ((A (M (A (M l1 l1) (M l2 l2)) (A (M p1 q1) (N (M (N p2) q2)))) (N (M ratR.zero (A (M p1 q2) (M (N p2) q1))))), (A (M (A (M l1 l1) (M l2 l2)) (A (M p1 q2) (M (N p2) q1))) (M ratR.zero (A (M p1 q1) (N (M (N p2) q2))))))
  rw [e1, e2]

theorem sub_scale (c d1 d2 x1 x2 : Q) :
    gsub (gmul (c, zeroQ) (d1, d2)) (gmul (c, zeroQ) (x1, x2)) = gmul (c, zeroQ) (gsub (d1, d2) (x1, x2)) := by
  have e1 : (A (A (M c d1) (N (M ratR.zero d2))) (N (A (M c x1) (N (M ratR.zero x2))))) = (A (M c (A d1 (N x1))) (N (M ratR.zero (A d2 (N x2))))) := by lib_ring
  have e2 : (A (A (M c d2) (M ratR.zero d1)) (N (A (M c x2) (M ratR.zero x1)))) = (A (M c (A d2 (N x2))) (M ratR.zero (A d1 (N x1)))) := by lib_ring
  show ((A (A (M c d1) (N (M ratR.zero d2))) (N (A (M c x1) (N (M ratR.zero x2))))), (A (A (M c d2) (M ratR.zero d1)) (N (A (M c x2) (M ratR.zero x1))))) = ((A (M c (A d1 (N x1))) (N (M ratR.zero (A d2 (N x2))))), (A (M c (A d2 (N x2))) (M ratR.zero (A d1 (N x1)))))
  rw [e1, e2]

theorem fin (c ic iR a1 a2 : Q) (h : M c ic = ratR.one) :
    gmul (gmul (c, zeroQ) (a1, a2)) (M (M ic ic) iR, zeroQ) = gmul (ic, zeroQ) (gmul (a1, a2) (iR, zeroQ)) := by
  have e1 : (A (M (A (M c a1) (N (M ratR.zero a2))) (M (M ic ic) iR)) (N (M (A (M c a2) (M ratR.zero a1)) ratR.zero))) = (A (M ic (A (M a1 iR) (N (M a2 ratR.zero)))) (N (M ratR.zero (A (M a1 ratR.zero) (M a2 iR))))) := calc
    (A (M (A (M c a1) (N (M ratR.zero a2))) (M (M ic ic) iR)) (N (M (A (M c a2) (M ratR.zero a1)) ratR.zero))) = M (M c ic) (A (M ic (A (M a1 iR) (N (M a2 ratR.zero)))) (N (M ratR.zero (A (M a1 ratR.zero) (M a2 iR))))) := by lib_ring
    _ = (A (M ic (A (M a1 iR) (N (M a2 ratR.zero)))) (N (M ratR.zero (A (M a1 ratR.zero) (M a2 iR))))) := by rw [h]; lib_ring
  have e2 : (A (M (A (M c a1) (N (M ratR.zero a2))) ratR.zero) (M (A (M c a2) (M ratR.zero a1)) (M (M ic ic) iR))) = (A (M ic (A (M a1 ratR.zero) (M a2 iR))) (M ratR.zero (A (M a1 iR) (N (M a2 ratR.zero))))) := calc
    (A (M (A (M c a1) (N (M ratR.zero a2))) ratR.zero) (M (A (M c a2) (M ratR.zero a1)) (M (M ic ic) iR))) = M (M c ic) (A (M ic (A (M a1 ratR.zero) (M a2 iR))) (M ratR.zero (A (M a1 iR) (N (M a2 ratR.zero))))) := by lib_ring
    _ = (A (M ic (A (M a1 ratR.zero) (M a2 iR))) (M ratR.zero (A (M a1 iR) (N (M a2 ratR.zero))))) := by rw [h]; lib_ring
  show ((A (M (A (M c a1) (N (M ratR.zero a2))) (M (M ic ic) iR)) (N (M (A (M c a2) (M ratR.zero a1)) ratR.zero))), (A (M (A (M c a1) (N (M ratR.zero a2))) ratR.zero) (M (A (M c a2) (M ratR.zero a1)) (M (M ic ic) iR)))) = ((A (M ic (A (M a1 iR) (N (M a2 ratR.zero)))) (N (M ratR.zero (A (M a1 ratR.zero) (M a2 iR))))), (A (M ic (A (M a1 ratR.zero) (M a2 iR))) (M ratR.zero (A (M a1 iR) (N (M a2 ratR.zero))))))
  rw [e1, e2]

theorem dscale (c r : Q) : ((mulQ c r, zeroQ) : GQ) = gmul (c, zeroQ) (r, zeroQ) := by
  have e1 : M c r = A (M c r) (N (M ratR.zero ratR.zero)) := by lib_ring
  have e2 : (ratR.zero : Q) = A (M c ratR.zero) (M ratR.zero r) := by lib_ring
  show ((M c r, ratR.zero) : GQ) = (A (M c r) (N (M ratR.zero ratR.zero)), A (M c ratR.zero) (M ratR.zero r))
  rw [← e1, ← e2]

/-- **The Fubini–Study entries scale by |l|^(-2).** -/
theorem hfs_scale (l : GQ) (hl : gnorm2 l ≠ zeroQ) (z : List GQ) (j k : Nat) :
    hFS (gscale z l) j k = gmul (invQ (gnorm2 l), zeroQ) (hFS z j k) := by
  show gmul (gsub (if j = k then (sumQL ((gscale z l).map gnorm2), zeroQ) else gzero)
      (gmul (gconj (nthD (gscale z l) j gzero)) (nthD (gscale z l) k gzero)))
      (invQ (mulQ (sumQL ((gscale z l).map gnorm2)) (sumQL ((gscale z l).map gnorm2))), zeroQ)
    = gmul (invQ (gnorm2 l), zeroQ) (gmul (gsub (if j = k then (sumQL (z.map gnorm2), zeroQ) else gzero)
      (gmul (gconj (nthD z j gzero)) (nthD z k gzero)))
      (invQ (mulQ (sumQL (z.map gnorm2)) (sumQL (z.map gnorm2))), zeroQ))
  rw [HomTools.nth_scale, HomTools.nth_scale, HomTools.sum_scale]
  generalize sumQL (z.map gnorm2) = r
  generalize nthD z j gzero = p
  generalize nthD z k gzero = q
  have hcc : M (gnorm2 l) (gnorm2 l) ≠ zeroQ := fun e =>
    match rat_noZD _ _ e with
    | Or.inl h => hl h
    | Or.inr h => hl h
  have einv : invQ (mulQ (mulQ (gnorm2 l) r) (mulQ (gnorm2 l) r))
      = M (M (invQ (gnorm2 l)) (invQ (gnorm2 l))) (invQ (M r r)) := by
    have e : mulQ (mulQ (gnorm2 l) r) (mulQ (gnorm2 l) r) = M (M (gnorm2 l) (gnorm2 l)) (M r r) := by
      generalize gnorm2 l = g
      show M (M g r) (M g r) = M (M g g) (M r r)
      lib_ring
    rw [e, HomInv.inv_mul _ _ hcc, HomInv.inv_mul _ _ hl]
  rw [einv]
  have hc := mul_invQ (gnorm2 l) hl
  cases l with
  | mk l1 l2 =>
  cases p with
  | mk p1 p2 =>
  cases q with
  | mk q1 q2 =>
  rw [conj_scale]
  have hD : (if j = k then ((mulQ (gnorm2 (l1, l2)) r, zeroQ) : GQ) else gzero)
      = gmul (gnorm2 (l1, l2), zeroQ) (if j = k then ((r, zeroQ) : GQ) else gzero) := by
    cases Nat.decEq j k with
    | isTrue h => rw [IteHand.ite_t h, IteHand.ite_t h]; exact dscale _ _
    | isFalse h => rw [IteHand.ite_f h, IteHand.ite_f h]; exact (HomTools.gmul_zero _).symm
  rw [hD]
  generalize (if j = k then ((r, zeroQ) : GQ) else gzero) = D
  cases D with
  | mk d1 d2 =>
  generalize gmul (gconj (p1, p2)) (q1, q2) = X
  cases X with
  | mk x1 x2 =>
  rw [sub_scale]
  generalize gsub (d1, d2) (x1, x2) = a
  cases a with
  | mk a1 a2 =>
  exact fin _ _ _ a1 a2 hc

end HomFS

#print axioms HomFS.conj_scale
#print axioms HomFS.sub_scale
#print axioms HomFS.fin
#print axioms HomFS.dscale
#print axioms HomFS.hfs_scale
