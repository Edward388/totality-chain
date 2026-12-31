/-
  lang/OrbRootCnt — LGL Shimura step E11, the root count for every prime p = 2 m + 3:
      #{a ∈ F_p : a (t − a) = d} = 1 + χ(t^2 − 4 d)                                                (root_count)
  i.e. the number of roots of X^2 − t X + d. The map a ↦ 2 a − t is a bijection of F_p (2 is invertible, inverse
  y ↦ (y + t)/2; bij_l, bij_r), and a (t − a) = d exactly when (2 a − t)^2 = t^2 − 4 d (lang/OrbSquare; delta_pt), so
  the count is #{y : y^2 = t^2 − 4 d} = 1 + χ(t^2 − 4 d) (lang/SqCount.sq_count).
    two_inv, delta_iff, delta_pt, bij_l, bij_r, root_count
  Lean 4 core plus lang/SqCount and lang/OrbSquare; proofs by hand (lib_ring), no axioms.
-/
import lang.SqCount
import lang.OrbSquare

namespace OrbRootCnt

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

/-- **2 is invertible mod p, with inverse iv 2.** -/
theorem two_inv (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).one := by
  rw [(ring (2 * m + 1 + 1)).mul_comm]
  exact iv_mul_self m hpr _ (GaussSplit.two_ne_zero (2 * m))

/-- two equivalent equations have the same indicator. -/
theorem delta_iff (x u y v : Zp (2 * m + 1 + 1)) (h1 : x = u → y = v) (h2 : y = v → x = u) :
    delta LibInt.intR x u = delta LibInt.intR y v := by
  unfold delta
  by_cases h : x = u
  · rw [ite_pos' _ _ h, ite_pos' _ _ (h1 h)]
  · rw [ite_neg' _ _ h, ite_neg' _ _ (fun e => h (h2 e))]

/-- **[a (t − a) = d] = [(2 a − t)^2 = t^2 − 4 d].** -/
theorem delta_pt (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t d a : Zp (2 * m + 1 + 1)) :
    delta LibInt.intR ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg a))) d = delta LibInt.intR ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) a) ((ring (2 * m + 1 + 1)).neg t)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) a) ((ring (2 * m + 1 + 1)).neg t))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d))) :=
  delta_iff m _ _ _ _ (OrbSquare.root_to_sq (ring (2 * m + 1 + 1)) t d a)
    (OrbSquare.sq_to_root (ring (2 * m + 1 + 1)) t d a (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) (two_inv m hpr))

theorem bij_l (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t a : Zp (2 * m + 1 + 1)) :
    (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) a) ((ring (2 * m + 1 + 1)).neg t)) t) = a := by
  have e : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) a) ((ring (2 * m + 1 + 1)).neg t)) t)
      = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) a := by lib_ring
  rw [e, two_inv m hpr]
  lib_ring

theorem bij_r (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t y : Zp (2 * m + 1 + 1)) :
    (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add y t))) ((ring (2 * m + 1 + 1)).neg t) = y := by
  have e : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add y t))) ((ring (2 * m + 1 + 1)).neg t)
      = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add y t)) ((ring (2 * m + 1 + 1)).neg t) := by lib_ring
  rw [e, two_inv m hpr]
  lib_ring

/-- **#{a : a (t − a) = d} = 1 + χ(t^2 − 4 d).** -/
theorem root_count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (t d : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun a => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg a))) d) (L m) = 1 + chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d))) := by
  rw [sumK_ext LibInt.intR _ _ (fun a => delta_pt m hpr t d a) (L m)]
  have hre := reindex LibInt.intR (L m) (CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR)
    (fun a => (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) a) ((ring (2 * m + 1 + 1)).neg t)) (fun y => (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add y t))
    (fun a => bij_l m hpr t a) (fun y => bij_r m hpr t y)
    (fun y => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d))))
  rw [hre]
  exact SqCount.sq_count m hpr ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) d)))

end OrbRootCnt

#print axioms OrbRootCnt.two_inv
#print axioms OrbRootCnt.delta_iff
#print axioms OrbRootCnt.delta_pt
#print axioms OrbRootCnt.bij_l
#print axioms OrbRootCnt.bij_r
#print axioms OrbRootCnt.root_count
