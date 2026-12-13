/-
  lang/HSplitE — in a layer ℤ[y]/(g) a polynomial with a unit coefficient has at most as many approximate roots,
  pairwise distinct up to an integer, as its length minus one, once the precision is large (LGL P2d-0, T4, K7c,
  MG9d-3a, toward AlgClos.Tower.galois). Over K[y]/(h) with h of length ≥ 1, lang/HSplitD.too_many_coef at a
  coefficient equal to 1 gives ι(d^k) = ι(M) w, hence d^k = M q in K (lang/DistMod.scal_dvd):
      d^k = M q,   k = 0 + 1 + … + (|T| − 1)                                                      (few_roots)
  Over ℤ with d + 1 and M = ℓ^((d+1)^k) this is impossible ((d+1)^k < ℓ^((d+1)^k), lang/DistLayer):
      |T| = H.length  ⇒  False                                                                    (few_roots_int)
    pw_iota, pw_ofNat, pow_form, few_roots, few_roots_int
  Lean 4 core plus lang/HSplitD and lang/DistLayer; proofs by hand (lib_ring), no axioms.
-/
import lang.HSplitD
import lang.DistLayer
import lib.RingTac

namespace HSplitE

open DetChain LibRing
open LibInt (intR)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open MulMat (coord)
open HSplitC (AllPair AllRoot)
open HSplitD (tri too_many_coef)

section
variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

theorem pw_iota (c : R) : ∀ n : Nat, (iota K Z h).f (pw K c n) = pw (qRing K Z h) ((iota K Z h).f c) n
  | 0 => (iota K Z h).one
  | n + 1 => by
    show (iota K Z h).f (K.mul (pw K c n) c) = (qRing K Z h).mul (pw (qRing K Z h) ((iota K Z h).f c) n) ((iota K Z h).f c)
    rw [(iota K Z h).mul, pw_iota c n]

/-- **few approximate roots**: |T| = H.length roots pairwise distinct up to ι(d), H_i = 1, give d^k = M q. -/
theorem few_roots (hh : 1 ≤ h.length) (Zq : ZTest (qRing K Z h)) (d M : R) (H T : List (QT K Z h))
    (hp : AllPair (qRing K Z h) ((iota K Z h).f M) ((iota K Z h).f d) T)
    (hr : AllRoot (qRing K Z h) ((iota K Z h).f M) H T) (hl : T.length = H.length)
    (i : Nat) (hi : coef (qRing K Z h) H i = (qRing K Z h).one) :
    Exists fun q : R => pw K d (tri T.length) = K.mul M q := by
  obtain ⟨E, hE⟩ := too_many_coef (qRing K Z h) Zq ((iota K Z h).f M) ((iota K Z h).f d) H T hp hr hl
  have e := hE i
  rw [hi] at e
  refine ⟨coord K Z h 0 (coef (qRing K Z h) E i), DistMod.scal_dvd K Z h hh _ M _ ?_⟩
  rw [pw_iota K Z h, ← e]
  lib_ring

end

theorem pw_ofNat (a : Nat) : ∀ k : Nat, pw intR (Int.ofNat a) k = Int.ofNat (a ^ k)
  | 0 => rfl
  | k + 1 => by
    show intR.mul (pw intR (Int.ofNat a) k) (Int.ofNat a) = Int.ofNat (a ^ k * a)
    rw [pw_ofNat a k]
    rfl

theorem pow_form (d : Nat) : ∀ k : Nat, Exists fun c : Nat => (d + 1) ^ k = c + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨c, hc⟩ := pow_form d k
    refine ⟨(c + 1) * d + c, ?_⟩
    show (d + 1) ^ k * (d + 1) = _
    rw [hc]
    rfl

/-- **few approximate roots in an integer layer**: at precision ℓ^((d+1)^k) a polynomial with a coefficient 1 has
    no H.length approximate roots pairwise distinct up to d + 1. -/
theorem few_roots_int (g : List Int) (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR LocDich.intZT g)) (l' d : Nat)
    (H T : List (QT intR LocDich.intZT g))
    (hp : AllPair (qRing intR LocDich.intZT g)
      ((iota intR LocDich.intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri T.length))))
      ((iota intR LocDich.intZT g).f (Int.ofNat (d + 1))) T)
    (hr : AllRoot (qRing intR LocDich.intZT g)
      ((iota intR LocDich.intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri T.length)))) H T)
    (hl : T.length = H.length) (i : Nat) (hi : coef (qRing intR LocDich.intZT g) H i = (qRing intR LocDich.intZT g).one) :
    False := by
  obtain ⟨q, hq⟩ := few_roots intR LocDich.intZT g hg Zq _ _ H T hp hr hl i hi
  rw [pw_ofNat] at hq
  obtain ⟨c, hc⟩ := pow_form d (tri T.length)
  rw [hc] at hq
  exact DistLayer.no_dvd_big c ((l' + 2) ^ (c + 1)) (DistLayer.lt_pow l' (c + 1)) q hq

end HSplitE

#print axioms HSplitE.pw_iota
#print axioms HSplitE.few_roots
#print axioms HSplitE.pw_ofNat
#print axioms HSplitE.pow_form
#print axioms HSplitE.few_roots_int
