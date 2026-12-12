/-
  hodge/OctSmooth.lean — HODGE goal HC-T1c-d4d: every simplex of the octahedral triangulation of P^1 is smooth,
  IsSmooth 1 (octSig s): the map and each partial derivative are uniformly continuous (OctUC2–OctUC5, with
  δ = e/16 for the upper lift and δ = e/256 for the lower lift) and the C¹ remainder clause holds (P1OctC1.oct_c1).
    len_cond, map_uc, der_uc, oct_smooth
  Lean 4 core plus hodge/OctUC5. Proofs by hand.
-/
import hodge.OctUC5

namespace OctSmooth
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctPt P1OctBox P1OctC1 TriangPt0 SimpConv SimpUnit AffDiff OctUC1
  DistCst OctUC2 OctUC3 OctUC4 OctUC5

theorem len_cond (b : Bool) (L1 L2 : List GQ) (h1 : L1.length = 2) (h2 : L2.length = 2) :
    (cond b L1 L2).length = 2 := by
  cases b with
  | false => exact h2
  | true => exact h1

/-- The map of an octahedral simplex is uniformly continuous. -/
theorem map_uc (s : Simp) (hs : s ∈ octK) : UnifCont (s.length - 1) 1 (sigMap s) := by
  refine ⟨fun t _ => uc_head _ (len_cond _ _ _ rfl rfl), fun e he => ?_⟩
  cases hS : south s with
  | true =>
    refine ⟨mulQ (mulQ e c16) c16, de_pos _ (de_pos e he), fun u v hu hv hc => ?_⟩
    unfold sigMap
    rw [hS]
    exact lo_close s hs e (nn_of_pos e he) u v _ hu hv hc
  | false =>
    refine ⟨mulQ e c16, de_pos e he, fun u v hu hv hc => ?_⟩
    unfold sigMap
    rw [hS]
    exact up_close s hs e (nn_of_pos e he) u v (hu.1.trans hv.1.symm) hc

/-- Each partial derivative of an octahedral simplex is uniformly continuous. -/
theorem der_uc (s : Simp) (hs : s ∈ octK) (b : Nat) : UnifCont (s.length - 1) 1 (sigDer s b) := by
  refine ⟨fun t _ => uc_head _ (len_cond _ _ _ rfl rfl), fun e he => ?_⟩
  cases hS : south s with
  | true =>
    refine ⟨mulQ (mulQ e c16) c16, de_pos _ (de_pos e he), fun u v hu hv hc => ?_⟩
    unfold sigDer
    rw [hS]
    exact lo_der_close s hs b e (nn_of_pos e he) u v _ hu hv hc
  | false =>
    refine ⟨mulQ e c16, de_pos e he, fun u v _ _ _ => ?_⟩
    unfold sigDer
    rw [hS]
    exact up_der_close (qOf s u) (qOf s v) (dq s b) (mOf s u) (mOf s v) (dm s b) e

/-- **Every octahedral simplex is a C¹ simplex in ℂ².** -/
theorem oct_smooth (s : Simp) (hs : s ∈ octK) : IsSmooth 1 (octSig s) :=
  ⟨map_uc s hs, fun b _ => der_uc s hs b, oct_c1 s⟩

end OctSmooth

#print axioms OctSmooth.len_cond
#print axioms OctSmooth.map_uc
#print axioms OctSmooth.der_uc
#print axioms OctSmooth.oct_smooth
