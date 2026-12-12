/-
  lang/GsigPow — T49 (O3') (v2): **φ_(z^e)(σ_d α) = φ_(z^(e·c))(α)** for c·d = 1 in 𝔽_ℓ, z^ℓ = 1
  (CycGalEv.phz_gsig at the root z^e, SymProdZ.pw_pw).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.CycGalEv
import lang.SymProdZ

namespace GsigPow

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing

theorem phz_gsig_pow {S : Type} (E : CRing S) (m : Nat) (z : S) (hz : pw E z (m + 1) = E.one) (e : Nat)
    (c d : Zp m) (hcd : (ring m).mul c d = (ring m).one) (v : V Int (m + 1)) :
    CycEis.phz E m (pw E z e) (CycGal.gsig LibInt.intR m d v) = CycEis.phz E m (pw E z (e * c.val)) v := by
  have hze : pw E (pw E z e) (m + 1) = E.one := by
    rw [SymProdZ.pw_pw]
    exact SymProdW.pw_mulE E z (m + 1) hz e
  rw [CycGalEv.phz_gsig E m (pw E z e) hze c d hcd v, SymProdZ.pw_pw]

end GsigPow

#print axioms GsigPow.phz_gsig_pow
