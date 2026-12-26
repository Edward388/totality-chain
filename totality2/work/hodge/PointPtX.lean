/-
  hodge/PointPtX.lean — HODGE cell HB-0: the point p lies on its point variety: PtX N (ptEqs eqs p) p when p has length
  N + 1, Cauchy coordinates, a nonzero coordinate and satisfies eqs. Every minor p_j z_i - p_i z_j of hodge/PointEqs
  evaluates at z = p to p_j p_i - p_i p_j = 0 exactly at every index n.
    gmul_one, gpow_one        x 1 = x and x^1 = x in the Gaussian rationals
    gmono_zeros, gmono_unit   the monomial with all exponents 0 is 1, the monomial z_i is the i-th coordinate
    len_map                   the length of a mapped list
    cancel                    a b - b a = 0 in the form produced by evalC
    eval_minor, eq_minor      the minor vanishes at p, exactly and as a complex number
    allM_zero                 every minor in the list vanishes at p
    ptx                       the statement
  Lean 4 core plus hodge/PointEqs, hodge/DetScale, hodge/TriangPt0. Proofs by hand.
-/
import hodge.PointEqs
import hodge.DetScale
import hodge.TriangPt0

namespace PointPtX
open Open.HodgeF LibRat Open.RQ LibRing PointEqs

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **x 1 = x for Gaussian rationals.** -/
theorem gmul_one (x : GQ) : gmul x gone = x := by
  have h1 : subQ (mulQ x.1 oneQ) (mulQ x.2 zeroQ) = x.1 := by
    show A (M x.1 ratR.one) (N (M x.2 ratR.zero)) = x.1
    lib_ring
  have h2 : addQ (mulQ x.1 zeroQ) (mulQ x.2 oneQ) = x.2 := by
    show A (M x.1 ratR.zero) (M x.2 ratR.one) = x.2
    lib_ring
  show (subQ (mulQ x.1 oneQ) (mulQ x.2 zeroQ), addQ (mulQ x.1 zeroQ) (mulQ x.2 oneQ)) = x
  rw [h1, h2]

/-- **x^1 = x.** -/
theorem gpow_one (x : GQ) : gpow x 1 = x := DetScale.gone_mul x

/-- **The monomial with all exponents 0 is 1.** -/
theorem gmono_zeros (n : Nat) : ∀ cs : List CR, gmono (zerosN cs.length) (cs.map (fun c => c n)) = gone
  | [] => rfl
  | c :: cs => by
    show gmul (gpow (c n) 0) (gmono (zerosN cs.length) (cs.map (fun c => c n))) = gone
    rw [gmono_zeros n cs]
    exact DetScale.gone_mul gone

/-- **The monomial z_i is the i-th coordinate.** -/
theorem gmono_unit (n : Nat) : ∀ (p : List CR) (i : Nat), i < p.length →
    gmono (unitE p.length i) (p.map (fun c => c n)) = nthC p i n
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | c :: cs, 0, _ => by
    show gmul (gpow (c n) 1) (gmono (zerosN cs.length) (cs.map (fun c => c n))) = c n
    rw [gmono_zeros n cs, gmul_one, gpow_one]
  | c :: cs, i + 1, h => by
    show gmul (gpow (c n) 0) (gmono (unitE cs.length i) (cs.map (fun c => c n))) = nthC cs i n
    rw [gmono_unit n cs i (Nat.le_of_succ_le_succ h)]
    exact DetScale.gone_mul _

/-- **a b - b a = 0 in the form produced by evalC.** -/
theorem cancel (a b : GQ) : gadd (gadd gzero (gmul a b)) (gmul (gneg b) a) = gzero := by
  have h1 : addQ (addQ zeroQ (subQ (mulQ a.1 b.1) (mulQ a.2 b.2))) (subQ (mulQ (negQ b.1) a.1) (mulQ (negQ b.2) a.2))
      = zeroQ := by
    show A (A ratR.zero (A (M a.1 b.1) (N (M a.2 b.2)))) (A (M (N b.1) a.1) (N (M (N b.2) a.2))) = ratR.zero
    lib_ring
  have h2 : addQ (addQ zeroQ (addQ (mulQ a.1 b.2) (mulQ a.2 b.1))) (addQ (mulQ (negQ b.1) a.2) (mulQ (negQ b.2) a.1))
      = zeroQ := by
    show A (A ratR.zero (A (M a.1 b.2) (M a.2 b.1))) (A (M (N b.1) a.2) (M (N b.2) a.1)) = ratR.zero
    lib_ring
  show (addQ (addQ zeroQ (subQ (mulQ a.1 b.1) (mulQ a.2 b.2))) (subQ (mulQ (negQ b.1) a.1) (mulQ (negQ b.2) a.2)),
    addQ (addQ zeroQ (addQ (mulQ a.1 b.2) (mulQ a.2 b.1))) (addQ (mulQ (negQ b.1) a.2) (mulQ (negQ b.2) a.1)))
    = (zeroQ, zeroQ)
  rw [h1, h2]

/-- **The minor vanishes at p at every index.** -/
theorem eval_minor (p : List CR) (i j : Nat) (hi : i < p.length) (hj : j < p.length) (n : Nat) :
    evalC (minor p i j) p n = gzero := by
  show gadd (gadd gzero (gmul (nthC p j n) (gmono (unitE p.length i) (p.map (fun c => c n)))))
    (gmul (gneg (nthC p i n)) (gmono (unitE p.length j) (p.map (fun c => c n)))) = gzero
  rw [gmono_unit n p i hi, gmono_unit n p j hj]
  exact cancel (nthC p j n) (nthC p i n)

/-- **The minor vanishes at p as a complex number.** -/
theorem eq_minor (p : List CR) (i j : Nat) (hi : i < p.length) (hj : j < p.length) :
    EqC (evalC (minor p i j) p) zeroC := fun η _ => ⟨0, fun n _ => by
  show leQ (gnorm2 (gsub (evalC (minor p i j) p n) gzero)) (mulQ (addQ zeroQ η) (addQ zeroQ η))
  rw [eval_minor p i j hi hj n, TriangPt0.gsub_self, TriangPt0.gnorm2_zero]
  exact TriangPt0.le_zero_of_nn (ratPos.nn_sq _)⟩

theorem row_zero (p : List CR) (i : Nat) (hi : i < p.length) :
    ∀ J, J ≤ p.length → ∀ f, f ∈ rowM p i J → EqC (evalC f p) zeroC
  | 0, _, _, h => nomatch h
  | J + 1, hJ, f, h => by
    cases h with
    | head _ => exact eq_minor p i J hi hJ
    | tail _ h2 => exact row_zero p i hi J (Nat.le_of_succ_le hJ) f h2

/-- **Every minor in the list vanishes at p.** -/
theorem allM_zero (p : List CR) : ∀ I, I ≤ p.length → ∀ f, f ∈ allM p I → EqC (evalC f p) zeroC
  | 0, _, _, h => nomatch h
  | I + 1, hI, f, h => (mem_app h).elim (fun h1 => row_zero p I hI p.length (Nat.le_refl _) f h1)
      (fun h2 => allM_zero p I (Nat.le_of_succ_le hI) f h2)

/-- **p lies on its point variety.** -/
theorem ptx (d : Nat) (eqs : List CPoly) (p : List CR) (hl : p.length = d + 1) (hc : ∀ c, c ∈ p → CauchyC c)
    (hnz : ∃ c, c ∈ p ∧ NeZeroC c) (he : ∀ f, f ∈ eqs → EqC (evalC f p) zeroC) : PtX d (ptEqs eqs p) p :=
  ⟨hl, hc, hnz, fun f hf => (mem_app hf).elim (he f) (allM_zero p p.length (Nat.le_refl _) f)⟩

end PointPtX

#print axioms PointPtX.gmul_one
#print axioms PointPtX.gpow_one
#print axioms PointPtX.gmono_zeros
#print axioms PointPtX.gmono_unit
#print axioms PointPtX.cancel
#print axioms PointPtX.eval_minor
#print axioms PointPtX.eq_minor
#print axioms PointPtX.row_zero
#print axioms PointPtX.allM_zero
#print axioms PointPtX.ptx
