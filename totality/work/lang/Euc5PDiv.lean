/-
  lang/Euc5PDiv — T49 (ℓ = 5, assembly): **primary quotients**.
  Primary means ev_D(x)_2 = 0 in D = 𝔽_5[π]/(π²). If xy and y are primary and λ ∤ y (ev_D(y)_1 ≠ 0), then
  ev_D(x)_2·ev_D(y)_1 = ev_D(xy)_2 − ev_D(x)_1·ev_D(y)_2 = 0, so x is primary.
    evD_prim, prim_evD, prim_div
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Euc5F2
import lib.RingTac

namespace Euc5PDiv

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob Euc5Ev Euc5PUnit

theorem evD_prim (v : Int × Int × Int × Int) (hP : PrimAlpha1.Prim 3 (lift v)) : (evD v).2 = (ring 4).zero := by
  have h : (CycEis.phz (PrimAlpha1.D 3) 4 (PrimAlpha1.z 3) (lift v)).2 = (ring 4).zero := hP
  rw [phz_lift (PrimAlpha1.D 3) (PrimAlpha1.z 3) Euc5Prim.phi_D] at h
  exact h

theorem prim_evD (v : Int × Int × Int × Int) (h : (evD v).2 = (ring 4).zero) : PrimAlpha1.Prim 3 (lift v) := by
  show (CycEis.phz (PrimAlpha1.D 3) 4 (PrimAlpha1.z 3) (lift v)).2 = (ring 4).zero
  rw [phz_lift (PrimAlpha1.D 3) (PrimAlpha1.z 3) Euc5Prim.phi_D]
  exact h

/-- **xy, y primary and λ ∤ y ⇒ x primary.** -/
theorem prim_div (x y : Int × Int × Int × Int) (hy1 : (evD y).1 ≠ (ring 4).zero)
    (hxy : PrimAlpha1.Prim 3 (lift ((Cyclo5.cyc5 LibInt.intR).mul x y))) (hy : PrimAlpha1.Prim 3 (lift y)) :
    PrimAlpha1.Prim 3 (lift x) := by
  have h1 := evD_prim _ hxy
  have h2 := evD_prim y hy
  rw [evD_mul] at h1
  have h3 : (ring 4).mul (evD y).1 (evD x).2 = (ring 4).zero :=
    calc (ring 4).mul (evD y).1 (evD x).2
        = (ring 4).add ((ring 4).add ((ring 4).mul (evD x).1 (evD y).2) ((ring 4).mul (evD x).2 (evD y).1))
            ((ring 4).neg ((ring 4).mul (evD x).1 (evD y).2)) := by lib_ring
      _ = (ring 4).add (ring 4).zero ((ring 4).neg ((ring 4).mul (evD x).1 (ring 4).zero)) := by
          rw [show (ring 4).add ((ring 4).mul (evD x).1 (evD y).2) ((ring 4).mul (evD x).2 (evD y).1) = (ring 4).zero from h1, h2]
      _ = (ring 4).zero := by lib_ring
  exact prim_evD x (Euc5F2.zp4_ne _ _ hy1 h3)

end Euc5PDiv

#print axioms Euc5PDiv.evD_prim
#print axioms Euc5PDiv.prim_evD
#print axioms Euc5PDiv.prim_div
