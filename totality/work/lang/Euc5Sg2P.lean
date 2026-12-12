/-
  lang/Euc5Sg2P — T49 (ℓ = 5, degree-one primes): **σ₂ and σ₃ preserve norms and primary elements**.
  N5 is invariant under σ₂ (a polynomial identity), and on D = 𝔽_5[π]/(π²) the evaluation of σ₂x is
  (ev_D(x)_1, 2·ev_D(x)_2) because the coordinate sums differ by multiples of 5.
    nq_sg2, nq_sg3, five_zero, evD_sg2, prim_sg2, prim_sg3
  Lean 4 core only, proofs by hand (lib_ring, lib_int), concrete values by rfl, no axioms.
-/
import lang.Euc5DCj
import lang.Euc5F2
import lib.RingTac
import lib.IntRing

namespace Euc5Sg2P

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open Euc5Ev Euc5Norm Euc5PUnit Euc5DCj Euc5Form
open LibRing (castZ castN)

theorem nq_sg2 : ∀ x : Int × Int × Int × Int, Euc5Bal.Nq (sg2 x) = Euc5Bal.Nq x
  | (a, b, c, d) => by
    show N5 (a + -c) (d + -c) (b + -c) (-c) = N5 a b c d
    unfold N5
    lib_int

theorem nq_sg3 : ∀ x : Int × Int × Int × Int, Euc5Bal.Nq (sg3 x) = Euc5Bal.Nq x
  | (a, b, c, d) => (Euc5F2.nq_cj (sg2 (a, b, c, d))).trans (nq_sg2 (a, b, c, d))

theorem five_one : (ring 4).add (ring 4).one ((ring 4).add (ring 4).one ((ring 4).add (ring 4).one
    ((ring 4).add (ring 4).one (ring 4).one))) = (ring 4).zero := rfl

/-- 5x = 0 in 𝔽_5. -/
theorem five_zero (x : Zp 4) : (ring 4).add x ((ring 4).add x ((ring 4).add x ((ring 4).add x x))) = (ring 4).zero :=
  calc _ = (ring 4).mul ((ring 4).add (ring 4).one ((ring 4).add (ring 4).one ((ring 4).add (ring 4).one
        ((ring 4).add (ring 4).one (ring 4).one)))) x := by lib_ring
    _ = (ring 4).mul (ring 4).zero x := by rw [five_one]
    _ = (ring 4).zero := by lib_ring

/-- **ev_D(σ₂x) = (ev_D(x)_1, 2·ev_D(x)_2).** -/
theorem evD_sg2 : ∀ x : Int × Int × Int × Int, evD (sg2 x) = ((evD x).1, (ring 4).add (evD x).2 (evD x).2)
  | (a, b, c, d) => by
    rw [show evD (sg2 (a, b, c, d)) = evF (PrimAlpha1.D 3) (PrimAlpha1.z 3) (cm (PrimAlpha1.D 3) (a + -c, d + -c, b + -c, -c)) from rfl,
      show evD (a, b, c, d) = evF (PrimAlpha1.D 3) (PrimAlpha1.z 3) (cm (PrimAlpha1.D 3) (a, b, c, d)) from rfl,
      z_form, cm_D, cm_D, ev_base, ev_base, IntCast.castZ_add (ring 4) a, IntCast.castZ_add (ring 4) d,
      IntCast.castZ_add (ring 4) b, HasseDavenport.castZ_neg (ring 4) c]
    exact DualL.dext
      (calc _ = (ring 4).add ((ring 4).add ((ring 4).add ((ring 4).add (castZ (ring 4) a) (castZ (ring 4) b)) (castZ (ring 4) c)) (castZ (ring 4) d))
              ((ring 4).neg ((ring 4).add (castZ (ring 4) c) ((ring 4).add (castZ (ring 4) c) ((ring 4).add (castZ (ring 4) c)
                ((ring 4).add (castZ (ring 4) c) (castZ (ring 4) c)))))) := by
                show (ring 4).add ((ring 4).add ((ring 4).add ((ring 4).add (castZ (ring 4) a) ((ring 4).neg (castZ (ring 4) c))) ((ring 4).add (castZ (ring 4) d) ((ring 4).neg (castZ (ring 4) c)))) ((ring 4).add (castZ (ring 4) b) ((ring 4).neg (castZ (ring 4) c)))) ((ring 4).neg (castZ (ring 4) c)) = _
                lib_ring
          _ = _ := by
            rw [five_zero]
            show _ = (ring 4).add ((ring 4).add ((ring 4).add (castZ (ring 4) a) (castZ (ring 4) b)) (castZ (ring 4) c)) (castZ (ring 4) d)
            lib_ring)
      (calc _ = (ring 4).add ((ring 4).add
              ((ring 4).mul (nsm (ring 4) 1 (ring 4).one) ((ring 4).add ((ring 4).add (castZ (ring 4) b) ((ring 4).add (castZ (ring 4) c) (castZ (ring 4) c)))
                ((ring 4).add ((ring 4).add (castZ (ring 4) d) (castZ (ring 4) d)) (castZ (ring 4) d))))
              ((ring 4).mul (nsm (ring 4) 1 (ring 4).one) ((ring 4).add ((ring 4).add (castZ (ring 4) b) ((ring 4).add (castZ (ring 4) c) (castZ (ring 4) c)))
                ((ring 4).add ((ring 4).add (castZ (ring 4) d) (castZ (ring 4) d)) (castZ (ring 4) d)))))
              ((ring 4).neg ((ring 4).mul (nsm (ring 4) 1 (ring 4).one)
                ((ring 4).add ((ring 4).add ((ring 4).add (castZ (ring 4) c) (castZ (ring 4) c)) (castZ (ring 4) d)) ((ring 4).add ((ring 4).add ((ring 4).add (castZ (ring 4) c) (castZ (ring 4) c)) (castZ (ring 4) d)) ((ring 4).add ((ring 4).add ((ring 4).add (castZ (ring 4) c) (castZ (ring 4) c)) (castZ (ring 4) d)) ((ring 4).add ((ring 4).add ((ring 4).add (castZ (ring 4) c) (castZ (ring 4) c)) (castZ (ring 4) d)) ((ring 4).add ((ring 4).add (castZ (ring 4) c) (castZ (ring 4) c)) (castZ (ring 4) d)))))))) := by
                show (ring 4).mul (nsm (ring 4) 1 (ring 4).one) ((ring 4).add ((ring 4).add ((ring 4).add (castZ (ring 4) d) ((ring 4).neg (castZ (ring 4) c))) ((ring 4).add ((ring 4).add (castZ (ring 4) b) ((ring 4).neg (castZ (ring 4) c))) ((ring 4).add (castZ (ring 4) b) ((ring 4).neg (castZ (ring 4) c))))) ((ring 4).add ((ring 4).add ((ring 4).neg (castZ (ring 4) c)) ((ring 4).neg (castZ (ring 4) c))) ((ring 4).neg (castZ (ring 4) c)))) = _
                lib_ring
          _ = _ := by
            rw [five_zero]
            show _ = (ring 4).add ((ring 4).mul (nsm (ring 4) 1 (ring 4).one) ((ring 4).add ((ring 4).add (castZ (ring 4) b) ((ring 4).add (castZ (ring 4) c) (castZ (ring 4) c))) ((ring 4).add ((ring 4).add (castZ (ring 4) d) (castZ (ring 4) d)) (castZ (ring 4) d)))) ((ring 4).mul (nsm (ring 4) 1 (ring 4).one) ((ring 4).add ((ring 4).add (castZ (ring 4) b) ((ring 4).add (castZ (ring 4) c) (castZ (ring 4) c))) ((ring 4).add ((ring 4).add (castZ (ring 4) d) (castZ (ring 4) d)) (castZ (ring 4) d))))
            lib_ring)

theorem prim_sg2 (x : Int × Int × Int × Int) (hP : PrimAlpha1.Prim 3 (lift x)) : PrimAlpha1.Prim 3 (lift (sg2 x)) := by
  have h : (CycEis.phz (PrimAlpha1.D 3) 4 (PrimAlpha1.z 3) (lift x)).2 = (ring 4).zero := hP
  rw [phz_lift (PrimAlpha1.D 3) (PrimAlpha1.z 3) Euc5Prim.phi_D] at h
  show (CycEis.phz (PrimAlpha1.D 3) 4 (PrimAlpha1.z 3) (lift (sg2 x))).2 = (ring 4).zero
  rw [phz_lift (PrimAlpha1.D 3) (PrimAlpha1.z 3) Euc5Prim.phi_D]
  have e : evF (PrimAlpha1.D 3) (PrimAlpha1.z 3) (cm (PrimAlpha1.D 3) (sg2 x)) = evD (sg2 x) := rfl
  have e2 : evF (PrimAlpha1.D 3) (PrimAlpha1.z 3) (cm (PrimAlpha1.D 3) x) = evD x := rfl
  rw [e2] at h
  rw [e, evD_sg2, h]
  show (ring 4).add (ring 4).zero (ring 4).zero = (ring 4).zero
  lib_ring

theorem prim_sg3 : ∀ x : Int × Int × Int × Int, PrimAlpha1.Prim 3 (lift x) → PrimAlpha1.Prim 3 (lift (sg3 x))
  | (a, b, c, d), hP => prim_cj (sg2 (a, b, c, d)) (prim_sg2 (a, b, c, d) hP)

end Euc5Sg2P

#print axioms Euc5Sg2P.nq_sg2
#print axioms Euc5Sg2P.nq_sg3
#print axioms Euc5Sg2P.five_one
#print axioms Euc5Sg2P.five_zero
#print axioms Euc5Sg2P.evD_sg2
#print axioms Euc5Sg2P.prim_sg2
#print axioms Euc5Sg2P.prim_sg3
