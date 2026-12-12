/-
  lang/CycEvalK — T49 (symbols at a prime, step 4): **evaluation of K[C_ℓ]/(N) at z ∈ K is a ring map**, for any
  coefficient ring K and z with z^ℓ = 1, Σ_(a<ℓ) z^a = 0 (e.g. K = 𝔽_q with ℓ | q − 1 and z of order ℓ: the
  residue map at a prime of degree one above q):
    gev_red          gev_z(red w) = gev_z(w)   (evaluation kills N)
    evK, evK_add, evK_mul, evK_one     evK(x) := gev_z(x) is a ring map
    evK_u            evK(u) = z
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycEval
import lib.RingTac

namespace CycEvalK

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {R : Type} (K : CRing R) (n : Nat) (z : R)

/-- **evaluation kills N**: gev_z(red w) = gev_z(w). -/
theorem gev_red (hz : pw K z (n + 1) = K.one) (hs : CycChar.gs K z (n + 1) = K.zero) (w : V R (n + 1)) :
    GEval.gev K n z (CycRing.red K n w) = GEval.gev K n z w := by
  show sumK K (fun a => K.mul (gt K n (CycRing.red K n w) a) (pw K z a.val)) (L n) =
    sumK K (fun a => K.mul (gt K n w a) (pw K z a.val)) (L n)
  have e : ∀ a : Zp n, K.mul (gt K n (CycRing.red K n w) a) (pw K z a.val) =
      K.add (K.mul (gt K n w a) (pw K z a.val)) (K.mul (K.neg (gt K n w (CycRing.top n))) (pw K z a.val)) := fun a => by
    rw [CycRing.gt_red]
    lib_ring
  have e2 : sumK K (fun a : Zp n => K.mul (K.neg (gt K n w (CycRing.top n))) (pw K z a.val)) (L n) = K.zero :=
    (mul_sumK K (K.neg (gt K n w (CycRing.top n))) (fun a : Zp n => pw K z a.val) (L n)).symm.trans
      (by rw [CycEval.sum_L K n z hz, hs]; lib_ring)
  rw [sumK_ext K _ _ e (L n), sumK_add, e2]
  lib_ring

/-- evaluation on normal forms. -/
def evK (x : CycRing.C K n) : R := GEval.gev K n z x.val

theorem evK_add (a b : CycRing.C K n) :
    evK K n z ((CycRing.cyc K n).add a b) = K.add (evK K n z a) (evK K n z b) :=
  GEval.gev_add K n z a.val b.val

theorem evK_mul (hz : pw K z (n + 1) = K.one) (hs : CycChar.gs K z (n + 1) = K.zero) (a b : CycRing.C K n) :
    evK K n z ((CycRing.cyc K n).mul a b) = K.mul (evK K n z a) (evK K n z b) :=
  (gev_red K n z hz hs (gmul K n a.val b.val)).trans (GEval.gev_mul K n z hz a.val b.val)

theorem gev_mono (a : Zp n) (s : R) : GEval.gev K n z (mono K n a s) = K.mul s (pw K z a.val) := by
  show sumK K (fun b => K.mul (gt K n (mono K n a s) b) (pw K z b.val)) (L n) = _
  rw [sumK_ext K _ (fun b => K.mul (delta K b a) (K.mul s (pw K z b.val))) (fun b => by
    rw [gt_mono]; lib_ring) (L n)]
  exact pick K _ (CMInert.complete_allZ n K) (fun b => K.mul s (pw K z b.val)) a

theorem evK_one (hz : pw K z (n + 1) = K.one) (hs : CycChar.gs K z (n + 1) = K.zero) :
    evK K n z (CycRing.cyc K n).one = K.one := by
  show GEval.gev K n z (CycRing.red K n (gone K n)) = K.one
  rw [gev_red K n z hz hs, CycUnit.gone_mono, gev_mono]
  show K.mul K.one K.one = K.one
  lib_ring

theorem evK_u (hz : pw K z (n + 1) = K.one) (hs : CycChar.gs K z (n + 1) = K.zero) :
    evK K n z (CycUnit.u K n) = z := by
  show GEval.gev K n z (CycRing.red K n (mono K n (ring n).one K.one)) = z
  rw [gev_red K n z hz hs, gev_mono]
  show K.mul K.one (pw K z (md n 1)) = z
  rw [GEval.pw_md K n z hz 1]
  show K.mul K.one (K.mul K.one z) = z
  lib_ring

end CycEvalK

#print axioms CycEvalK.gev_red
#print axioms CycEvalK.evK_add
#print axioms CycEvalK.evK_mul
#print axioms CycEvalK.gev_mono
#print axioms CycEvalK.evK_one
#print axioms CycEvalK.evK_u
