/-
  bsd/KFD.lean — BSD goal T39F-E1e-3d (the field datum of K = Q[t]/(g) for window 1's chord-tangent group law): for a
  monic g in normal form with kone g /= [] (so 1 /= 0 in K), the computable zero test isz and inverse kinv of
  bsd/KInvC form the field datum ChordGroup.FD of the ring kRing g (zero test sound, kinv a * a = 1 for a /= 0,
  1 /= 0). This is the instance that window 1's associativity lang/ChordGroupAssocAll.assoc_full and the
  Weierstrass bridge lang/WeierBridge are applied to.
    one_ne    1 /= 0 in K
    kFD       the field datum
  Lean 4 core plus bsd/KInvC and lang/ChordGroup (window 1, via lib_shared). Proofs by hand.
-/
import bsd.KInvC
import lang.ChordGroup

namespace KFD
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing PolyRing KDiv KEuclid KHom
  PDeg DetChain KEgcd KDom KInvC

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

/-- **1 /= 0 in K once kone g /= [].** -/
theorem one_ne (hone : kone g ≠ []) : (kRing g n hg hg1).one = (kRing g n hg hg1).zero → False :=
  fun h => hone (congrArg (fun x : Kt g => x.1) h)

/-- **The field datum of K = Q[t]/(g).** -/
def kFD (hnf : NF g) (hone : kone g ≠ []) : ChordGroup.FD (kRing g n hg hg1) where
  isz := isz
  inv := kinv g n hg hg1
  hz := fun a h => isz_zero g n hg hg1 a h
  hi := fun a h => kinv_mul g n hg hg1 hnf a h
  nt := one_ne g n hg hg1 hone

end

end KFD

#print axioms KFD.one_ne
#print axioms KFD.kFD
