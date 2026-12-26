/-
  hodge/OctSmoothL.lean — HODGE goal HC-T1d-2c-5 (smoothness of the factor maps of the product complex): for every
  vertex list s of length at most 5 (as the two projections of a simplex of hodge/ProdOct, repeated vertices
  allowed), IsSmooth 1 (octSig s): the map and each partial derivative are uniformly continuous (hodge/OctUC2L,
  OctUC3L, OctUC5L, OctUC4.up_der_close; delta = e/16 upper, e/512 lower) and the C¹ remainder clause holds
  (P1OctC1.oct_c1, valid for any list).
    map_uc, der_uc, oct_smooth
  Lean 4 core plus hodge/OctUC5L, hodge/OctSmooth. Proofs by hand.
-/
import hodge.OctUC5L
import hodge.OctSmooth

namespace OctSmoothL
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctPt P1OctBox P1OctC1 TriangPt0 SimpConv SimpUnit AffDiff
  DistCst OctUC2 OctUC3 OctUC4 OctUC5

/-- The map of an octahedral simplex is uniformly continuous. -/
theorem map_uc (s : Simp) (hs : s.length ≤ 5) : UnifCont (s.length - 1) 1 (sigMap s) := by
  refine ⟨fun t _ => uc_head _ (OctSmooth.len_cond _ _ _ rfl rfl), fun e he => ?_⟩
  cases hS : south s with
  | true =>
    refine ⟨ratR.mul Bisect.c2 (mulQ (mulQ e c16) c16), UpPick.pos_mul2 _ _ CoefClose.c2_pos (de_pos _ (de_pos e he)),
      fun u v hu hv hc => ?_⟩
    unfold sigMap
    rw [hS]
    exact OctUC3L.lo_close s hs e (nn_of_pos e he) u v _ hu hv hc
  | false =>
    refine ⟨mulQ e c16, de_pos e he, fun u v hu hv hc => ?_⟩
    unfold sigMap
    rw [hS]
    exact OctUC2L.up_close s hs e (nn_of_pos e he) u v (hu.1.trans hv.1.symm) hc

/-- Each partial derivative of an octahedral simplex is uniformly continuous. -/
theorem der_uc (s : Simp) (hs : s.length ≤ 5) (b : Nat) : UnifCont (s.length - 1) 1 (sigDer s b) := by
  refine ⟨fun t _ => uc_head _ (OctSmooth.len_cond _ _ _ rfl rfl), fun e he => ?_⟩
  cases hS : south s with
  | true =>
    refine ⟨ratR.mul Bisect.c2 (mulQ (mulQ e c16) c16), UpPick.pos_mul2 _ _ CoefClose.c2_pos (de_pos _ (de_pos e he)),
      fun u v hu hv hc => ?_⟩
    unfold sigDer
    rw [hS]
    exact OctUC5L.lo_der_close s hs b e (nn_of_pos e he) u v _ hu hv hc
  | false =>
    refine ⟨mulQ e c16, de_pos e he, fun u v _ _ _ => ?_⟩
    unfold sigDer
    rw [hS]
    exact up_der_close (qOf s u) (qOf s v) (dq s b) (mOf s u) (mOf s v) (dm s b) e

/-- **The octahedral simplex map of any vertex list of length at most 5 is a C¹ simplex in ℂ².** -/
theorem oct_smooth (s : Simp) (hs : s.length ≤ 5) : IsSmooth 1 (octSig s) :=
  ⟨map_uc s hs, fun b _ => der_uc s hs b, oct_c1 s⟩

end OctSmoothL

#print axioms OctSmoothL.map_uc
#print axioms OctSmoothL.der_uc
#print axioms OctSmoothL.oct_smooth
