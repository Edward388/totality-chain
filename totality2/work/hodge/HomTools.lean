/-
  hodge/HomTools.lean — HODGE goal HC-R2a-2 (homogeneity of the Fubini–Study form, first tools): under the scaling
  z -> l z (stmt/hodgef/Basic.gscale) the entries scale by l, the squared norm |l a|^2 = |l|^2 |a|^2, and the sum
  of squared norms r(l z) = |l|^2 r(z).
    gmul_zero    l * 0 = 0
    nth_scale    the j-th entry of l z is l z_j
    norm_mul     |l a|^2 = |l|^2 |a|^2
    fold_scale   folds of addQ commute with a common factor
    sum_scale    r(l z) = |l|^2 r(z)
  Lean 4 core plus stmt/hodgef/Basic, lib/RatField. Proofs by hand.
-/
import stmt.hodgef.Basic
import lib.RatField

namespace HomTools
open Open.HodgeF LibRat Open.RQ LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem gmul_zero (l : GQ) : gmul l gzero = gzero := by
  have e1 : A (M l.1 ratR.zero) (N (M l.2 ratR.zero)) = ratR.zero := by lib_ring
  have e2 : A (M l.1 ratR.zero) (M l.2 ratR.zero) = ratR.zero := by lib_ring
  show (A (M l.1 ratR.zero) (N (M l.2 ratR.zero)), A (M l.1 ratR.zero) (M l.2 ratR.zero)) = (ratR.zero, ratR.zero)
  rw [e1, e2]

/-- **The j-th entry of l z is l z_j.** -/
theorem nth_scale (l : GQ) : ∀ (z : List GQ) (j : Nat), nthD (gscale z l) j gzero = gmul l (nthD z j gzero)
  | [], _ => (gmul_zero l).symm
  | _ :: _, 0 => rfl
  | _ :: z, j + 1 => nth_scale l z j

/-- **|l a|^2 = |l|^2 |a|^2.** -/
theorem norm_mul (l a : GQ) : gnorm2 (gmul l a) = mulQ (gnorm2 l) (gnorm2 a) := by
  show A (M (A (M l.1 a.1) (N (M l.2 a.2))) (A (M l.1 a.1) (N (M l.2 a.2))))
      (M (A (M l.1 a.2) (M l.2 a.1)) (A (M l.1 a.2) (M l.2 a.1)))
    = M (A (M l.1 l.1) (M l.2 l.2)) (A (M a.1 a.1) (M a.2 a.2))
  lib_ring

theorem fold_scale (c : Q) : ∀ (l : List Q) (a : Q),
    (l.map (fun x => M c x)).foldl addQ (M c a) = M c (l.foldl addQ a)
  | [], _ => rfl
  | x :: l, a => by
    show (l.map (fun x => M c x)).foldl addQ (A (M c a) (M c x)) = M c (l.foldl addQ (A a x))
    have e : A (M c a) (M c x) = M c (A a x) := by lib_ring
    rw [e, fold_scale c l (A a x)]

theorem map_norm (l : GQ) : ∀ z : List GQ,
    (gscale z l).map gnorm2 = (z.map gnorm2).map (fun x => M (gnorm2 l) x)
  | [] => rfl
  | a :: z => by
    show gnorm2 (gmul l a) :: (gscale z l).map gnorm2 = M (gnorm2 l) (gnorm2 a) :: (z.map gnorm2).map _
    rw [norm_mul, map_norm l z]
    rfl

/-- **r(l z) = |l|^2 r(z).** -/
theorem sum_scale (l : GQ) (z : List GQ) :
    sumQL ((gscale z l).map gnorm2) = mulQ (gnorm2 l) (sumQL (z.map gnorm2)) := by
  show ((gscale z l).map gnorm2).foldl addQ zeroQ = M (gnorm2 l) ((z.map gnorm2).foldl addQ zeroQ)
  rw [map_norm]
  have h := fold_scale (gnorm2 l) (z.map gnorm2) ratR.zero
  have e : M (gnorm2 l) ratR.zero = ratR.zero := by lib_ring
  rw [e] at h
  exact h

end HomTools

#print axioms HomTools.gmul_zero
#print axioms HomTools.nth_scale
#print axioms HomTools.norm_mul
#print axioms HomTools.fold_scale
#print axioms HomTools.map_norm
#print axioms HomTools.sum_scale
