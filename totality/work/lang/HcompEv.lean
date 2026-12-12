/-
  lang/HcompEv — the composition numerator hcomp H s 1 is evaluation in ℤ[y]/(G) (LGL P2d-0, T4, Tr23f-3g,
  K7b-2: AlgClos.RootSeq writes h(r N) as hcomp h (r N) 1). In R = ℤ[y]/(G) (lang/PolQuotZ, G = g ++ [1]) with
  σ = class of s:
      class(s^i) = σ^i                                                                           (qred_pow)
      class(hcompAux s 1 e i) = σ^i · e(σ)                                                       (qred_hcompAux)
      class(hcomp H s 1) = H(σ)          (coefficients through ι)                                (hcomp_ev)
    one_pow', pw_succ', qred_nil, qred_pow, qred_hcompAux, hcomp_ev
  Lean 4 core plus lang/ClassEqW and lang/GalFin; proofs by hand (lib_ring), no axioms.
-/
import lang.ClassEqW
import lang.GalFin
import lib.RingTac

namespace HcompEv

open DetChain LibRing LibPoly
open LibInt (intR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq)
open HenselDeg (mk_add mk_mul mk_scal)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota qred_add qred_mul)
open LocDich (intZT)
open NumField (addZ mulZ scZ)
open GalFin (powZ hcompAux hcomp)

theorem one_pow' : ∀ n : Nat, (1 : Int) ^ n = 1
  | 0 => rfl
  | n + 1 => by
    show (1 : Int) ^ n * 1 = 1
    rw [one_pow' n]
    rfl

theorem pw_succ' {R : Type} (K : CRing R) (a : R) (n : Nat) : pw K a (n + 1) = K.mul (pw K a n) a := rfl

theorem qred_nil (g : List Int) : qred intR intZT g (mk intR intZT []) = (qRing intR intZT g).zero :=
  (congrArg (qred intR intZT g) (mk_eq intR intZT _ _ (AdjRootZ.ext_zero intR)).symm).trans (iota intR intZT g).zero

/-- class(s^i) = σ^i. -/
theorem qred_pow (g s : List Int) : ∀ i,
    qred intR intZT g (mk intR intZT (powZ s i)) = pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT s)) i
  | 0 => (iota intR intZT g).one
  | i + 1 => by
    show qred intR intZT g (mk intR intZT (mulZ s (powZ s i))) = _
    rw [KronMap.mulZ_eq, mk_mul, qred_mul, qred_pow g s i, pw_succ']
    lib_ring

/-- class(hcompAux s 1 e i) = σ^i · e(σ). -/
theorem qred_hcompAux (g s : List Int) : ∀ (e : List Int) (i : Nat),
    qred intR intZT g (mk intR intZT (hcompAux s 1 e i))
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT s)) i)
        (ev (qRing intR intZT g) (e.map (iota intR intZT g).f) (qred intR intZT g (mk intR intZT s)))
  | [], i => by
    show qred intR intZT g (mk intR intZT []) = (qRing intR intZT g).mul _ (qRing intR intZT g).zero
    rw [qred_nil]
    lib_ring
  | c :: e, i => by
    show qred intR intZT g (mk intR intZT (addZ (scZ (c * 1 ^ e.length) (powZ s i)) (hcompAux s 1 e (i + 1))))
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT s)) i)
        ((qRing intR intZT g).add ((iota intR intZT g).f c)
          ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT s))
            (ev (qRing intR intZT g) (e.map (iota intR intZT g).f) (qred intR intZT g (mk intR intZT s)))))
    rw [KronMap.addZ_eq, KronMap.scZ_eq, mk_add, mk_scal, qred_add, qred_mul, qred_pow g s i,
      qred_hcompAux g s e (i + 1), one_pow', pw_succ']
    show (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f (intR.mul c intR.one)) _) _ = _
    rw [(iota intR intZT g).mul, (iota intR intZT g).one]
    lib_ring

/-- **class(hcomp H s 1) = H(class s).** -/
theorem hcomp_ev (g H s : List Int) :
    qred intR intZT g (mk intR intZT (hcomp H s 1))
      = ev (qRing intR intZT g) (H.map (iota intR intZT g).f) (qred intR intZT g (mk intR intZT s)) := by
  show qred intR intZT g (mk intR intZT (hcompAux s 1 H 0)) = _
  rw [qred_hcompAux g s H 0]
  show (qRing intR intZT g).mul (qRing intR intZT g).one _ = _
  lib_ring

end HcompEv

#print axioms HcompEv.one_pow'
#print axioms HcompEv.pw_succ'
#print axioms HcompEv.qred_nil
#print axioms HcompEv.qred_pow
#print axioms HcompEv.qred_hcompAux
#print axioms HcompEv.hcomp_ev
