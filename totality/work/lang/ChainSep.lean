/-
  lang/ChainSep — separability from a split chain with unit root differences (LGL P2d-0, T4, the shifted norm).
  For a chain Q_i = (x − γ_i) Q_(i+1) (i < D) with Q_D = 1 over a commutative ring and γ_k − γ_i a unit for all
  i ≠ k < D:
      Q_0(γ_k) = 0,   Q_0'(γ_k) = Π_(i<k)(γ_k − γ_i) Π_(k<i<D)(γ_k − γ_i) is a unit,              (der_unit)
      the Vandermonde determinant of γ_0, …, γ_(D−1) is a unit.                                  (vand_unit)
  If moreover Q_0 = φ(h ++ [1]) for a ring map φ : K → B from a field with a zero test, 1 ≠ 0 in B and D = |h|,
  then h ++ [1] is separable: A N + u N' = 1 (chain_sep, via lang/SepCrit).
    prodK_of, der_unit, root_zero, vand_unit, chain_sep
  Lean 4 core plus lang/SepCrit, lang/SplitLast, lang/Flatten; proofs by hand (lib_ring), no axioms.
-/
import lang.SepCrit
import lang.SplitLast
import lang.Flatten

namespace ChainSep

open DetChain DetN
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (Ext)
open Found.Mot60 (PolT mk polRing)
open PolQuotZ (Gm)
open MulMat (colsF)
open NormDvd (pw)
open ResEuclid (FieldT)
open HenselPoly (derivP)
open LinFacM (lin)
open SplitUnit (Unit prodK unit_mul)
open NormSplit (pick pick_prop pick_eq colsF_congr)

section chain
variable {R : Type} (K : CRing R)

/-- a product of unit differences is a unit. -/
theorem prodK_of (b : Nat → R) (k : Nat) : ∀ (d i : Nat), (∀ j, j < d → Unit K (K.add (b k) (K.neg (b (i + j))))) →
    Unit K (prodK K b k i d)
  | 0, _, _ => ⟨K.one, K.one_mul _⟩
  | d + 1, i, h => unit_mul K _ _ (h 0 (Nat.zero_lt_succ d)) (prodK_of b k d (i + 1) (fun j hj => by
      have e := h (j + 1) (Nat.succ_lt_succ hj)
      rw [← SplitUnit.add_one_comm i j] at e
      exact e))

variable (γ : Nat → R) (Q : Nat → List R) (D : Nat)

/-- the roots of the chain. -/
theorem root_zero (hQ : ∀ i, i < D → Ext K (lin K (γ i) (Q (i + 1))) (Q i)) (k : Nat) (hk : k < D) : ev K (Q 0) (γ k) = K.zero :=
  (SepUnit.chainB K γ Q D hQ k hk k 0 (Nat.zero_add k)).1

/-- **the derivative at each root is a unit.** -/
theorem der_unit (hQ : ∀ i, i < D → Ext K (lin K (γ i) (Q (i + 1))) (Q i)) (hD : Ext K (Q D) [K.one])
    (hdiff : ∀ i k, i < D → k < D → i ≠ k → Unit K (K.add (γ k) (K.neg (γ i))))
    (k : Nat) (hk : k < D) : Unit K (ev K (derivP K (Q 0)) (γ k)) := by
  have hc := (SepUnit.chainB K γ Q D hQ k hk k 0 (Nat.zero_add k)).2
  rw [hc]
  have e : ev K (derivP K (Q k)) (γ k) = ev K (Q (k + 1)) (γ k) := by
    rw [← DerivEv.der_ext K (γ k) _ _ (hQ k hk), DerivEv.der_lin, K.add_neg, zero_mul' K]
    lib_ring
  have hle : k + 1 ≤ D := hk
  cases Flatten.le_ex (k + 1) D hle with
  | intro d hd =>
    rw [e, SplitLast.chain_ev K γ Q D hQ hD (γ k) d (k + 1) hd.symm]
    refine unit_mul K _ _ (prodK_of K γ k k 0 (fun j hj => by
      rw [Nat.zero_add]
      exact hdiff j k (Nat.lt_trans hj hk) hk (Nat.ne_of_lt hj))) ?_
    exact SplitLast.prodS_unit K (γ k) γ d (k + 1) (fun j hj => by
      have hlt : k + 1 + j < D := by
        rw [hd]
        exact Nat.add_lt_add_left hj (k + 1)
      have hgt : k < k + 1 + j := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right (k + 1) j)
      exact hdiff (k + 1 + j) k hlt hk (fun e2 => by
        rw [e2] at hgt
        exact Nat.lt_irrefl k hgt))

/-- **the Vandermonde determinant of the roots is a unit.** -/
theorem vand_unit (hQ : ∀ i, i < D → Ext K (lin K (γ i) (Q (i + 1))) (Q i)) (hD : Ext K (Q D) [K.one])
    (hdiff : ∀ i k, i < D → k < D → i ≠ k → Unit K (K.add (γ k) (K.neg (γ i)))) : Unit K (det K D (colsF (fun k j => pw K (γ k) j) D)) :=
  SepUnit.vand_unitB K γ Q D hQ D (Nat.le_refl D) (fun k hk => der_unit K γ Q D hQ hD hdiff k hk)
end chain

/-- **a polynomial whose image splits with unit root differences is separable.** -/
theorem chain_sep {S B : Type} (K : CRing S) (F : FieldT K) (h : List S) (m' : Nat) (hm : h.length = m' + 1)
    (L : CRing B) (φ : RHom K L) (h10 : L.one = L.zero → False) (γ : Nat → B) (Q : Nat → List B)
    (hQ : ∀ i, i < h.length → Ext L (lin L (γ i) (Q (i + 1))) (Q i)) (hD : Ext L (Q h.length) [L.one])
    (h0 : Ext L (Q 0) ((h ++ [K.one]).map φ.f))
    (hdiff : ∀ i k, i < h.length → k < h.length → i ≠ k → Unit L (L.add (γ k) (L.neg (γ i)))) :
    Exists fun A : PolT K F.Z => Exists fun u : PolT K F.Z =>
      (polRing K F.Z).add ((polRing K F.Z).mul A (Gm K F.Z h))
        ((polRing K F.Z).mul u (mk K F.Z (derivP K (h ++ [K.one])))) = (polRing K F.Z).one := by
  have hpos : 0 < h.length := by
    rw [hm]
    exact Nat.zero_lt_succ m'
  have ec : colsF (fun a j => pw L (pick γ h.length a (Nat.decLt a h.length)) j) h.length
      = colsF (fun k j => pw L (γ k) j) h.length :=
    colsF_congr h.length _ _ (fun k hk => by
      show (fun j => pw L (pick γ h.length k (Nat.decLt k h.length)) j) = fun j => pw L (γ k) j
      rw [pick_eq γ h.length k hk])
  refine SepCrit.sep_crit K F h m' hm L φ h10 (fun a => pick γ h.length a (Nat.decLt a h.length))
    (fun a => pick_prop (fun z => ev L ((h ++ [K.one]).map φ.f) z = L.zero) γ h.length a
      (fun i hi => (RootScale.ev_ext L (γ i) _ _ h0).symm.trans (root_zero L γ Q h.length hQ i hi)) hpos _)
    ?_ ?_
  · show Unit L (det L h.length (colsF (fun a j => pw L (pick γ h.length a (Nat.decLt a h.length)) j) h.length))
    rw [ec]
    exact vand_unit L γ Q h.length hQ hD hdiff
  · intro a ha
    show Unit L (ev L (derivP L ((h ++ [K.one]).map φ.f)) (pick γ h.length a (Nat.decLt a h.length)))
    rw [pick_eq γ h.length a ha, ← DerivEv.der_ext L (γ a) _ _ h0]
    exact der_unit L γ Q h.length hQ hD hdiff a ha

end ChainSep

#print axioms ChainSep.prodK_of
#print axioms ChainSep.root_zero
#print axioms ChainSep.der_unit
#print axioms ChainSep.vand_unit
#print axioms ChainSep.chain_sep
