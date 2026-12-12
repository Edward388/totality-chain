/-
  lang/NFCl — the class map ℤ[y] → ℤ[y]/(f) for any monic f of degree n + 1 (generic form of the CycAll toolkit,
  for P1g and later fields).
    E, RR, cl                     the carrier, the ring ℤ[y]/(f) (NFQuot.R), the class map
    small_val, cst_small          classes of polynomials of degree ≤ n are themselves
    zero_val, cst_ne, one_ne      c ≠ 0 constant ⇒ class ≠ 0; 1 ≠ 0
    mkF                           f ↦ 0
    madd, mmul, mpw, mneg         the class map is a ring map
  Lean 4 core plus lang/NFQuot, lang/CycAut; proofs by hand (lib_ring), no axioms.
-/
import lang.NFQuot
import lang.CycAut

namespace NFCl

open NumField ZPDeg ZPDeg2 ZPRed GalFin ZPRing PDiv CycAut QuotRing NFQuot

section
variable (f : ZP) (hm : Monic f)

/-- the carrier of ℤ[y]/(f). -/
abbrev E : Type := Qt polyR (qd f hm)

/-- ℤ[y]/(f). -/
abbrev RR : DetChain.CRing (E f hm) := NFQuot.R f hm

/-- the class of x. -/
abbrev cl (x : T) : E f hm := mk polyR (qd f hm) x

theorem madd (x y : T) : cl f hm (polyR.add x y) = (RR f hm).add (cl f hm x) (cl f hm y) := mk_add polyR _ x y

theorem mmul (x y : T) : cl f hm (polyR.mul x y) = (RR f hm).mul (cl f hm x) (cl f hm y) := mk_mul polyR _ x y

theorem mpw (x : T) (k : Nat) : cl f hm (Frobenius.pw polyR x k) = Frobenius.pw (RR f hm) (cl f hm x) k :=
  mk_pw polyR _ x k

theorem mkF : cl f hm (nz f) = (RR f hm).zero :=
  mk_eq polyR (qd f hm) _ _ polyR.one
    (show nz f = polyR.add polyR.zero (polyR.mul polyR.one (nz f)) by lib_ring)

theorem mneg (x : T) : cl f hm (polyR.neg x) = (RR f hm).neg (cl f hm x) :=
  have h : (RR f hm).add (cl f hm x) (cl f hm (polyR.neg x)) = (RR f hm).zero :=
    (madd f hm x _).symm.trans (mk_eq polyR _ _ _ polyR.zero
      (show polyR.add x (polyR.neg x) = polyR.add polyR.zero (polyR.mul polyR.zero (nz f)) by lib_ring))
  calc cl f hm (polyR.neg x)
      = (RR f hm).add ((RR f hm).add (cl f hm x) (cl f hm (polyR.neg x))) ((RR f hm).neg (cl f hm x)) := by lib_ring
    _ = (RR f hm).add (RR f hm).zero ((RR f hm).neg (cl f hm x)) := by rw [h]
    _ = (RR f hm).neg (cl f hm x) := by lib_ring

theorem small_val (n : Nat) (hd : degZ f = n + 1) (x : T) (hx : ∀ i, cf x.1 (i + (n + 1)) = 0) : (cl f hm x).1 = x :=
  pr_small f hm x (fun i => by rw [hd]; exact hx i)

theorem cst_small (n : Nat) (c : Int) (i : Nat) : cf (cst c).1 (i + (n + 1)) = 0 :=
  (cf_nz [c] (i + (n + 1))).trans (cf_nil (i + n))

theorem zero_val (n : Nat) (hd : degZ f = n + 1) : (RR f hm).zero.1 = polyR.zero := small_val f hm n hd polyR.zero (fun _ => cf0 _)

theorem cst_ne (n : Nat) (hd : degZ f = n + 1) (c : Int) (hc : c ≠ 0) : cl f hm (cst c) ≠ (RR f hm).zero := fun h =>
  have e : cst c = polyR.zero :=
    (small_val f hm n hd _ (cst_small n c)).symm.trans ((congrArg Subtype.val h).trans (zero_val f hm n hd))
  hc ((cf_nz [c] 0).symm.trans ((congrArg (fun t : T => cf t.1 0) e).trans (cf0 0)))

theorem one_ne (n : Nat) (hd : degZ f = n + 1) : (RR f hm).one ≠ (RR f hm).zero := cst_ne f hm n hd 1 (fun h => zero_ne_one' h.symm)

end

end NFCl

#print axioms NFCl.E
#print axioms NFCl.RR
#print axioms NFCl.cl
#print axioms NFCl.madd
#print axioms NFCl.mmul
#print axioms NFCl.mpw
#print axioms NFCl.mkF
#print axioms NFCl.mneg
#print axioms NFCl.small_val
#print axioms NFCl.cst_small
#print axioms NFCl.zero_val
#print axioms NFCl.cst_ne
#print axioms NFCl.one_ne
