/-
  lang/ShiftRoots — the product of shifted split blocks (LGL P2d-0, T4, roots of the shifted norm). Over a
  commutative ring L with a zero test let Q_(k,j) (k < n, j ≤ d + 1) be chains Q_(k,j) = (x − β_(k,j)) Q_(k,j+1),
  Q_(k,d+1) = 1, with Q_(k,0)'(β_(k,j)) units, and a_k ∈ L. Put P_k(x) = Q_(k,0)(x − a_k) (Horner composition) and
  γ = the flattened family β_(k,j) + a_k (lang/Flatten). If (β_(k,j) + a_k) − (β_(k',j') + a_k') is a unit for
  k ≠ k', then for Ψ = P_0 ⋯ P_(n−1) and D = (d + 1) n:
      Ψ(γ_i) = 0,   Ψ'(γ_i) a unit (i < D),                                          (sr_root, sr_der)
      the Vandermonde determinant of γ_0, …, γ_(D−1) is a unit,                     (sr_vand)
      Ψ is monic of degree D.                                                       (sr_monic)
    lin1_monic, shP, gam, ev_sh, der_sh, sr_root, sr_der, sr_vand, sr_monic
  Lean 4 core plus lang/ProdDer, lang/CompMonic, lang/NormSepA, lang/RootDiff; proofs by hand (lib_ring),
  no axioms.
-/
import lang.ProdDer
import lang.CompMonic
import lang.NormSepA
import lang.RootDiff

namespace ShiftRoots

open DetChain DetN
open LibPoly (ev)
open LibPolyComp (compP ev_comp)
open Found.Mot57 (Ext ext_symm)
open Found.Mot60 (ZTest PolT mk polRing ext_mk)
open HenselPoly (derivP)
open LinFacM (lin)
open MulMat (colsF)
open NormDvd (pw)
open NormProd (prodT)
open SplitUnit (Unit)
open MonicD (MonicD dsum monic_ext prod_monic)
open Flatten (flat flat_dec)

section
variable {B : Type} (L : CRing B)

theorem lin1_monic (c : B) : MonicD L [c, L.one] 1 :=
  ⟨rfl, fun i hi => by
    cases i with
    | zero => exact absurd hi (Nat.not_lt_zero _)
    | succ i =>
      cases i with
      | zero => exact absurd hi (Nat.lt_irrefl 1)
      | succ _ => rfl⟩

variable (ZB : ZTest L)

/-- P_k(x) = Q_(k,0)(x − a_k). -/
def shP (a : Nat → B) (Q : Nat → Nat → List B) (k : Nat) : PolT L ZB :=
  mk L ZB (compP L [L.neg (a k), L.one] (Q k 0))

/-- the shifted roots, flattened. -/
def gam (β : Nat → Nat → B) (a : Nat → B) (d n i : Nat) : B :=
  flat (fun k j => L.add (β k j) (a k)) (d + 1) n i

theorem ev_sh (c z : B) (p : List B) :
    ev L (mk L ZB (compP L [L.neg c, L.one] p)).1 z = ev L p (L.add z (L.neg c)) := by
  have e : ev L [L.neg c, L.one] z = L.add z (L.neg c) := by
    show L.add (L.neg c) (L.mul z (L.add L.one (L.mul z L.zero))) = L.add z (L.neg c)
    lib_ring
  rw [RootScale.ev_ext L z _ _ (ext_mk L ZB _), ev_comp, e]

theorem der_sh (c z : B) (p : List B) :
    ev L (derivP L (mk L ZB (compP L [L.neg c, L.one] p)).1) z = ev L (derivP L p) (L.add z (L.neg c)) := by
  have e : ev L [L.neg c, L.one] z = L.add z (L.neg c) := by
    show L.add (L.neg c) (L.mul z (L.add L.one (L.mul z L.zero))) = L.add z (L.neg c)
    lib_ring
  rw [DerivEv.der_ext L z _ _ (ext_mk L ZB _), DerMul.der_shift, e]

theorem back (x c : B) : L.add (L.add x c) (L.neg c) = x := by lib_ring

/-- **the shifted roots are roots of the product.** -/
theorem sr_root (n d : Nat) (β : Nat → Nat → B) (Q : Nat → Nat → List B) (a : Nat → B)
    (hc : ∀ k, k < n → ∀ j, j < d + 1 → Ext L (lin L (β k j) (Q k (j + 1))) (Q k j))
    (i : Nat) (hi : i < dsum (d + 1) n) :
    ev L (prodT (polRing L ZB) n (shP L ZB a Q)).1 (gam L β a d n i) = L.zero := by
  cases flat_dec (d + 1) n (fun k j => L.add (β k j) (a k)) i hi with
  | intro k hk => cases hk with
    | intro j hj =>
      have hf : gam L β a d n i = L.add (β k j) (a k) := hj.2.2.2
      rw [hf, ProdDer.prod_ev]
      exact ProdDer.prodT_zero L n _ k hj.1 (by
        show ev L (mk L ZB (compP L [L.neg (a k), L.one] (Q k 0))).1 (L.add (β k j) (a k)) = L.zero
        rw [ev_sh, back]
        exact ChainSep.root_zero L (β k) (Q k) (d + 1) (hc k hj.1) j hj.2.1)

/-- **the derivative of the product is a unit at the shifted roots.** -/
theorem sr_der (n d : Nat) (β : Nat → Nat → B) (Q : Nat → Nat → List B) (a : Nat → B)
    (hc : ∀ k, k < n → ∀ j, j < d + 1 → Ext L (lin L (β k j) (Q k (j + 1))) (Q k j))
    (he : ∀ k, k < n → Ext L (Q k (d + 1)) [L.one])
    (hdk : ∀ k, k < n → ∀ j, j < d + 1 → Unit L (ev L (derivP L (Q k 0)) (β k j)))
    (hx : ∀ k k' j j', k < n → k' < n → j < d + 1 → j' < d + 1 → k ≠ k' →
      Unit L (L.add (L.add (β k j) (a k)) (L.neg (L.add (β k' j') (a k')))))
    (i : Nat) (hi : i < dsum (d + 1) n) :
    Unit L (ev L (derivP L (prodT (polRing L ZB) n (shP L ZB a Q)).1) (gam L β a d n i)) := by
  cases flat_dec (d + 1) n (fun k j => L.add (β k j) (a k)) i hi with
  | intro k hk => cases hk with
    | intro j hj =>
      have hf : gam L β a d n i = L.add (β k j) (a k) := hj.2.2.2
      rw [hf]
      refine ProdDer.prod_der L ZB _ n (shP L ZB a Q) k hj.1 ?_ ?_ ?_
      · show ev L (mk L ZB (compP L [L.neg (a k), L.one] (Q k 0))).1 (L.add (β k j) (a k)) = L.zero
        rw [ev_sh, back]
        exact ChainSep.root_zero L (β k) (Q k) (d + 1) (hc k hj.1) j hj.2.1
      · show Unit L (ev L (derivP L (mk L ZB (compP L [L.neg (a k), L.one] (Q k 0))).1) (L.add (β k j) (a k)))
        rw [der_sh, back]
        exact hdk k hj.1 j hj.2.1
      · intro k' hk' hne
        show Unit L (ev L (mk L ZB (compP L [L.neg (a k'), L.one] (Q k' 0))).1 (L.add (β k j) (a k)))
        rw [ev_sh, SplitLast.chain_ev L (β k') (Q k') (d + 1) (hc k' hk') (he k' hk') _ (d + 1) 0 (Nat.zero_add _)]
        exact SplitLast.prodS_unit L _ (β k') (d + 1) 0 (fun j' hj' => by
          rw [Nat.zero_add]
          have e : L.add (L.add (L.add (β k j) (a k)) (L.neg (a k'))) (L.neg (β k' j'))
              = L.add (L.add (β k j) (a k)) (L.neg (L.add (β k' j') (a k'))) := by lib_ring
          rw [e]
          exact hx k k' j j' hj.1 hk' hj.2.1 hj' (fun h => hne h.symm))

/-- **the Vandermonde determinant of the shifted roots is a unit.** -/
theorem sr_vand (n d : Nat) (β : Nat → Nat → B) (Q : Nat → Nat → List B) (a : Nat → B)
    (hc : ∀ k, k < n → ∀ j, j < d + 1 → Ext L (lin L (β k j) (Q k (j + 1))) (Q k j))
    (hdk : ∀ k, k < n → ∀ j, j < d + 1 → Unit L (ev L (derivP L (Q k 0)) (β k j)))
    (hx : ∀ k k' j j', k < n → k' < n → j < d + 1 → j' < d + 1 → k ≠ k' →
      Unit L (L.add (L.add (β k j) (a k)) (L.neg (L.add (β k' j') (a k'))))) :
    Unit L (det L (dsum (d + 1) n) (colsF (fun i j => pw L (gam L β a d n i) j) (dsum (d + 1) n))) :=
  ProdDer.vand_diff L (dsum (d + 1) n) (gam L β a d n) (fun i l hil hl => by
    cases flat_dec (d + 1) n (fun k j => L.add (β k j) (a k)) i (Nat.lt_trans hil hl) with
    | intro k hk => cases hk with
      | intro j hj => cases flat_dec (d + 1) n (fun k j => L.add (β k j) (a k)) l hl with
        | intro k' hk' => cases hk' with
          | intro j' hj' =>
            have hfi : gam L β a d n i = L.add (β k j) (a k) := hj.2.2.2
            have hfl : gam L β a d n l = L.add (β k' j') (a k') := hj'.2.2.2
            rw [hfi, hfl]
            cases Nat.decEq k' k with
            | isFalse hne => exact hx k' k j' j hj'.1 hj.1 hj'.2.1 hj.2.1 hne
            | isTrue hkk =>
              have hjj : j ≠ j' := fun e0 => by
                have hil' : i = l := by
                  rw [hj.2.2.1, hj'.2.2.1, e0, hkk]
                rw [hil'] at hil
                exact Nat.lt_irrefl l hil
              have e : L.add (L.add (β k' j') (a k')) (L.neg (L.add (β k j) (a k)))
                  = L.add (β k j') (L.neg (β k j)) := by
                rw [hkk]
                lib_ring
              rw [e]
              exact RootDiff.diff_unit L (β k) (Q k) (d + 1) (hc k hj.1) (hdk k hj.1) j j' hj.2.1
                hj'.2.1 hjj)

/-- **the product is monic of degree (d + 1) n.** -/
theorem sr_monic (n d : Nat) (β : Nat → Nat → B) (Q : Nat → Nat → List B) (a : Nat → B)
    (hc : ∀ k, k < n → ∀ j, j < d + 1 → Ext L (lin L (β k j) (Q k (j + 1))) (Q k j))
    (he : ∀ k, k < n → Ext L (Q k (d + 1)) [L.one]) :
    MonicD L (prodT (polRing L ZB) n (shP L ZB a Q)).1 (dsum (d + 1) n) :=
  prod_monic L ZB (d + 1) n (shP L ZB a Q) (fun k hk => monic_ext L _ _ (d + 1) (ext_symm L _ _ (ext_mk L ZB _))
    (CompMonic.comp_monic L [L.neg (a k), L.one] (lin1_monic L _) (d + 1) (Q k 0)
      (NormSepA.chain_monic L (β k) (Q k) (d + 1) (hc k hk) (he k hk) (d + 1) 0 (Nat.zero_add _))))
end

end ShiftRoots

#print axioms ShiftRoots.lin1_monic
#print axioms ShiftRoots.shP
#print axioms ShiftRoots.gam
#print axioms ShiftRoots.ev_sh
#print axioms ShiftRoots.der_sh
#print axioms ShiftRoots.back
#print axioms ShiftRoots.sr_root
#print axioms ShiftRoots.sr_der
#print axioms ShiftRoots.sr_vand
#print axioms ShiftRoots.sr_monic
