/-
  lang/NormGcd — a zero of the Trager norm gives a nonconstant gcd (LGL P2d-0, T4, compositum step). Let φ : K → L
  be a ring map into a field L (lang/ResEuclid.FieldT, 1 ≠ 0), G = h ++ [1] monic, K0 = K[y]/(G), g ∈ K0[x] and
  z ∈ L with (N g)(z) = 0 (N the Trager norm K0[x] → K[x], lang/PolCoord). Let ĝ ∈ L[y] be the reduced
  representative of g(z) ∈ L[y]/(G') (lang/EvalNorm) and d the extended Euclidean gcd of G' = φ(h) ++ [1] and ĝ
  (any number of steps n). Then d is not a nonzero constant:
      d = c,  c ≠ 0   ⇒   False.                                                                (gcd_nonconst)
  For L = K[z]/(H) with H an irreducible factor of N(f(z − cθ)) and z the class of z, this is the common factor
  of G and f(z − c y) over L from which the compositum is built.
    gcd_nonconst
  Lean 4 core plus lang/EvalNorm; proofs by hand (lib_ring), no axioms.
-/
import lang.EvalNorm

namespace NormGcd

open DetChain
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT mk polRing mk_val)
open ResEuclid (FieldT xg xg_bezout)
open PolQuotZ (QT qRing qred Gm)
open NormAbs (normA)
open EvalNorm (evH evA zero_eval)

variable {S T : Type} (K : CRing S) (Z : ZTest K) (L : CRing T) (FL : FieldT L) (φ : RHom K L) (h : List S)
  (Zq : ZTest (qRing K Z h)) (z : T)

/-- **the gcd of G' and g(z) is not a nonzero constant.** -/
theorem gcd_nonconst (h10 : L.one = L.zero → False) (g : PolT (qRing K Z h) Zq)
    (hz : (evH K L φ Z z).f (normA (PolCoord.polCS K Z h Zq) g) = L.zero) (n : Nat) (c : T)
    (hd : (xg L FL n (h.map φ.f ++ [L.one]) ((evA K Z L FL.Z φ h Zq z).f g).1.1).2.2 = mk L FL.Z [c])
    (hc : FL.Z.isZ c = false) : False := by
  have hB := xg_bezout L FL n (h.map φ.f ++ [L.one]) ((evA K Z L FL.Z φ h Zq z).f g).1.1
  rw [hd, mk_val L FL.Z ((evA K Z L FL.Z φ h Zq z).f g).1] at hB
  exact zero_eval K Z L FL.Z φ h Zq z h10 g hz ((evA K Z L FL.Z φ h Zq z).f g).1 _ _
    (Subtype.ext ((evA K Z L FL.Z φ h Zq z).f g).2) c (FL.inv c) hB
    ((L.mul_comm c (FL.inv c)).trans (FL.inv_mul c hc))

end NormGcd

#print axioms NormGcd.gcd_nonconst
