/-
  lang/CycGalEv — T49 (general ℓ = m + 1): **evaluation commutes with the Galois action**:
  for c·d = 1 in 𝔽_ℓ and z^ℓ = 1,   φ_z(σ_c v) = φ_(z^c)(v),
  so the symbol of σ_c(A) at the prime given by z is the symbol of A at the prime given by z^c.
    pw_mul_val   z^((a·c).val) = (z^c)^a
    phz_gsig     φ_z(σ_c v) = φ_(z^c)(v)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CycGal
import lang.CycEis

namespace CycGalEv

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob GEval
open LibRing (castZ castN)

variable {S : Type} (E : CRing S) (m : Nat) (z : S) (hz : pw E z (m + 1) = E.one)

include hz in
theorem pw_mul_val (a c : Zp m) : pw E z ((ring m).mul a c).val = pw E (pw E z c.val) a.val := by
  show pw E z (md m (a.val * c.val)) = _
  rw [pw_md E m z hz, TwoPower.pwpow, show c.val * a.val = a.val * c.val by lib_nat]

include hz in
/-- **φ_z(σ_c v) = φ_(z^c)(v)**. -/
theorem phz_gsig (c d : Zp m) (hcd : (ring m).mul c d = (ring m).one) (v : V Int (m + 1)) :
    CycEis.phz E m z (CycGal.gsig LibInt.intR m d v) = CycEis.phz E m (pw E z c.val) v := by
  show sumK E (fun b => E.mul (gt E m (gmap LibInt.intR m (castZ E) (CycGal.gsig LibInt.intR m d v)) b) (pw E z b.val)) (L m) =
    sumK E (fun a => E.mul (gt E m (gmap LibInt.intR m (castZ E) v) a) (pw E (pw E z c.val) a.val)) (L m)
  have hdc : (ring m).mul d c = (ring m).one := by
    calc (ring m).mul d c = (ring m).mul c d := by lib_ring
      _ = (ring m).one := hcd
  rw [← CycGal.scale_sum E m d c hdc (fun b => E.mul (gt E m (gmap LibInt.intR m (castZ E) (CycGal.gsig LibInt.intR m d v)) b) (pw E z b.val))]
  exact sumK_ext E _ _ (fun a => by
    show E.mul (gt E m (gmap LibInt.intR m (castZ E) (CycGal.gsig LibInt.intR m d v)) ((ring m).mul a c)) (pw E z ((ring m).mul a c).val) =
      E.mul (gt E m (gmap LibInt.intR m (castZ E) v) a) (pw E (pw E z c.val) a.val)
    unfold gmap
    rw [gt_tb, gt_tb, CycGal.gt_gsig, pw_mul_val E m z hz a c,
      show (ring m).mul ((ring m).mul a c) d = a by
        calc (ring m).mul ((ring m).mul a c) d = (ring m).mul a ((ring m).mul c d) := by lib_ring
          _ = (ring m).mul a (ring m).one := by rw [hcd]
          _ = a := by lib_ring]) (L m)

end CycGalEv

#print axioms CycGalEv.pw_mul_val
#print axioms CycGalEv.phz_gsig
