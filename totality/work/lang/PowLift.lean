/-
  lang/PowLift — raising to the l-th power improves a congruence by one power of l (LGL P2d-3, K7c; the step that
  makes the sharp map x ↦ lim x_n^(l^n) of the tilt well defined). In every commutative ring
      (y + d)^(n+1) = y^(n+1) + d (n + 1) y^n + d^2 V        for some V                       (pw_lift)
  by induction on n. In a layer Z[y]/(g), if a ≡ b modulo l^(k+1) then a = b + l^(k+1) Y, so
  a^l − b^l = l^(k+1) l Y b^(l−1) + l^(2k+2) Y^2 V, a multiple of l^(k+2) (pow_lift_l).
    pw_lift, pow_lift_l
  Lean 4 core plus lang/FrobLayer; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobLayer
import lib.RingTac

namespace PowLift

open DetChain FTAChain Frobenius
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open NumField (ZP)
open GalFin (powZ)

/-- **(y + d)^(n+1) = y^(n+1) + d (n+1) y^n + d^2 V.** -/
theorem pw_lift {R : Type} (K : CRing R) (y d : R) : ∀ n : Nat, Exists fun V : R =>
    pw K (K.add y d) (n + 1) = K.add (pw K y (n + 1))
      (K.add (K.mul d (K.mul (nsm K (n + 1) K.one) (pw K y n))) (K.mul (K.mul d d) V))
  | 0 => ⟨K.zero, by
    show K.mul K.one (K.add y d) = K.add (K.mul K.one y)
      (K.add (K.mul d (K.mul (K.add K.zero K.one) K.one)) (K.mul (K.mul d d) K.zero))
    lib_ring⟩
  | n + 1 => by
    obtain ⟨V, hV⟩ := pw_lift K y d n
    refine ⟨K.add (K.mul V y) (K.add (K.mul (nsm K (n + 1) K.one) (pw K y n)) (K.mul d V)), ?_⟩
    show K.mul (pw K (K.add y d) (n + 1)) (K.add y d) = K.add (K.mul (pw K y (n + 1)) y)
      (K.add (K.mul d (K.mul (K.add (nsm K (n + 1) K.one) K.one) (pw K y (n + 1))))
        (K.mul (K.mul d d) (K.add (K.mul V y) (K.add (K.mul (nsm K (n + 1) K.one) (pw K y n)) (K.mul d V)))))
    rw [hV, show pw K y (n + 1) = K.mul (pw K y n) y from rfl]
    lib_ring

/-- **a ≡ b modulo l^(k+1) gives a^l ≡ b^l modulo l^(k+2) (l = n + 1).** -/
theorem pow_lift_l (g a b : ZP) (n k : Nat) (hM : 0 < (n + 1) ^ (k + 1))
    (h : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat ((n + 1) ^ (k + 1))) a b) :
    GalRepW.EqW (g ++ [intR.one]) (Int.ofNat ((n + 1) ^ (k + 1 + 1))) (powZ a (n + 1)) (powZ b (n + 1)) := by
  obtain ⟨y, hy⟩ := EqwClass.eqw_sub g a b _ hM h
  obtain ⟨V, hV⟩ := pw_lift (qRing intR intZT g) (qred intR intZT g (mk intR intZT b))
    ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((n + 1) ^ (k + 1)))) (qred intR intZT g y)) n
  have i1 : (iota intR intZT g).f (Int.ofNat ((n + 1) ^ (k + 1))) = (qRing intR intZT g).mul
      ((iota intR intZT g).f (Int.ofNat ((n + 1) ^ k))) ((iota intR intZT g).f (Int.ofNat (n + 1))) :=
    (iota intR intZT g).mul (Int.ofNat ((n + 1) ^ k)) (Int.ofNat (n + 1))
  have i2 : (iota intR intZT g).f (Int.ofNat ((n + 1) ^ (k + 1 + 1))) = (qRing intR intZT g).mul
      ((iota intR intZT g).f (Int.ofNat ((n + 1) ^ (k + 1)))) ((iota intR intZT g).f (Int.ofNat (n + 1))) :=
    (iota intR intZT g).mul (Int.ofNat ((n + 1) ^ (k + 1))) (Int.ofNat (n + 1))
  apply RootSeqLayer.eqw_of
  apply SeqComp.class_eqw' g _ (Int.ofNat ((n + 1) ^ (k + 1 + 1)))
    ((qRing intR intZT g).add
      ((qRing intR intZT g).mul (qred intR intZT g y) (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT b)) n))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((n + 1) ^ k)))
        ((qRing intR intZT g).mul ((qRing intR intZT g).mul (qred intR intZT g y) (qred intR intZT g y)) V)))
  rw [RootSeqLayer.qred_sub, FrobLayer.qred_powZ, FrobLayer.qred_powZ, hy, hV, FrobLayer.nsm_iota, i2, i1]
  show (qRing intR intZT g).add _ ((qRing intR intZT g).neg _) = _
  rw [show pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT b)) (n + 1)
    = (qRing intR intZT g).mul (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT b)) n)
      (qred intR intZT g (mk intR intZT b)) from rfl]
  lib_ring

end PowLift

#print axioms PowLift.pw_lift
#print axioms PowLift.pow_lift_l
