/-
  lang/SplitLast — the end of the splitting chains (LGL P2d-0, T4). In the universal splitting ring with fuel
  n = deg G the last quotient is Q_n = [1] (split_last); after splitting several polynomials the last quotient of
  block k is 1 (sl_last). A chain Q_i = (x − b_i) Q_(i+1) ending in 1 evaluates to a product:
      Q_i(z) = Π_(j<d) (z − b_(i+j))   (i + d = D, Q_D = 1).                                    (chain_ev)
  Also lib/Poly's addP, mulP agree with Mot58's addR, mulR (addP_eq, mulP_eq).
    split_last, sl_last, prodS, chain_ev, prodS_unit, addP_eq, mulP_eq
  Lean 4 core plus lang/SplitList; proofs by hand (lib_ring), no axioms.
-/
import lang.SplitList

namespace SplitLast

open DetChain
open LibPoly (ev addP mulC mulP)
open Found.Mot55 (RHom)
open Found.Mot57 (Ext ext_refl ext_symm ext_trans)
open Found.Mot58 (addR scal mulR)
open Found.Mot60 (ZTest)
open LinFacM (lin qm)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open SplitRing (SR)
open SplitList (SL)
open SplitUnit (Unit unit_mul)

/-- **the last quotient of the universal splitting ring is 1.** -/
theorem split_last : ∀ (n : Nat) (S : Type) (KS : CRing S) (Z : ZTest KS) (h : List S), h.length = n →
    (SR n S KS Z h).Q n = [(SR n S KS Z h).L.one]
  | 0, _, _, _, [], _ => rfl
  | 0, _, _, _, _ :: _, hl => nomatch hl
  | _ + 1, _, _, _, [], hl => nomatch hl
  | n + 1, _, KS, Z, h0 :: hs, hl =>
    split_last n (QT KS Z (h0 :: hs)) (qRing KS Z (h0 :: hs)) (QuotZT.qTestZ KS Z (h0 :: hs))
      (qm (qRing KS Z (h0 :: hs)) (theta KS Z (h0 :: hs)) (hs.map (iota KS Z (h0 :: hs)).f))
      ((LinFacM.len_qm _ _ _).trans ((DetN.len_map' _ hs).trans (Nat.succ.inj hl)))

/-- **the last quotient of each block is 1.** -/
theorem sl_last : ∀ (n : Nat) (S : Type) (KS : CRing S) (Z : ZTest KS) (ps : Nat → List S) (k : Nat), k < n →
    Ext (SL n S KS Z ps).L ((SL n S KS Z ps).Q k (ps k).length) [(SL n S KS Z ps).L.one]
  | 0, _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, S, KS, Z, ps, 0, _ => by
    show Ext _ (((SR (ps 0).length S KS Z (ps 0)).Q (ps 0).length).map
      (SL n (SR (ps 0).length S KS Z (ps 0)).T (SR (ps 0).length S KS Z (ps 0)).L
        (SR (ps 0).length S KS Z (ps 0)).Z (fun k => (ps (k + 1)).map (SR (ps 0).length S KS Z (ps 0)).φ.f)).φ.f) _
    rw [split_last (ps 0).length S KS Z (ps 0) rfl]
    exact Found.Mot58.cons_congr _ _ _ _ _ (SL n (SR (ps 0).length S KS Z (ps 0)).T (SR (ps 0).length S KS Z (ps 0)).L
        (SR (ps 0).length S KS Z (ps 0)).Z (fun k => (ps (k + 1)).map (SR (ps 0).length S KS Z (ps 0)).φ.f)).φ.one
      (ext_refl _ _)
  | n + 1, S, KS, Z, ps, k + 1, hk => by
    have ih := sl_last n (SR (ps 0).length S KS Z (ps 0)).T (SR (ps 0).length S KS Z (ps 0)).L
      (SR (ps 0).length S KS Z (ps 0)).Z (fun k => (ps (k + 1)).map (SR (ps 0).length S KS Z (ps 0)).φ.f) k
      (Nat.lt_of_succ_lt_succ hk)
    rw [DetN.len_map'] at ih
    exact ih

section chain
variable {R : Type} (K : CRing R)

/-- Π_(j<d) (z − b_(i+j)). -/
def prodS (z : R) (b : Nat → R) : Nat → Nat → R
  | _, 0 => K.one
  | i, d + 1 => K.mul (K.add z (K.neg (b i))) (prodS z b (i + 1) d)

/-- **a chain ending in 1 evaluates to the product of the linear factors.** -/
theorem chain_ev (b : Nat → R) (Q : Nat → List R) (D : Nat) (hQ : ∀ i, i < D → Ext K (lin K (b i) (Q (i + 1))) (Q i))
    (hD : Ext K (Q D) [K.one]) (z : R) : ∀ (d i : Nat), i + d = D → ev K (Q i) z = prodS K z b i d
  | 0, i, h => by
    have h' : i = D := h
    subst h'
    rw [RootScale.ev_ext K z _ _ hD]
    show K.add K.one (K.mul z K.zero) = K.one
    lib_ring
  | d + 1, i, h => by
    have hi : i < D := by
      rw [← h]
      exact Nat.lt_succ_of_le (Nat.le_add_right i d)
    rw [← RootScale.ev_ext K z _ _ (hQ i hi), SplitUnit.ev_lin,
      chain_ev b Q D hQ hD z d (i + 1) ((SplitUnit.add_one_comm i d).trans h)]
    rfl

theorem prodS_unit (z : R) (b : Nat → R) : ∀ (d i : Nat), (∀ j, j < d → Unit K (K.add z (K.neg (b (i + j))))) →
    Unit K (prodS K z b i d)
  | 0, _, _ => ⟨K.one, K.one_mul _⟩
  | d + 1, i, h => unit_mul K _ _ (h 0 (Nat.zero_lt_succ d)) (prodS_unit z b d (i + 1) (fun j hj => by
      have e := h (j + 1) (Nat.succ_lt_succ hj)
      rw [← SplitUnit.add_one_comm i j] at e
      exact e))

theorem addP_eq : ∀ p q : List R, addP K p q = addR K p q
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: p, b :: q => congrArg (List.cons (K.add a b)) (addP_eq p q)

theorem mulP_eq (q : List R) : ∀ p : List R, mulP K p q = mulR K p q
  | [] => rfl
  | a :: p => by
    show addP K (mulC K a q) (K.zero :: mulP K p q) = addR K (scal K a q) (K.zero :: mulR K p q)
    rw [addP_eq, mulP_eq q p]
    rfl
end chain

end SplitLast

#print axioms SplitLast.split_last
#print axioms SplitLast.sl_last
#print axioms SplitLast.prodS
#print axioms SplitLast.chain_ev
#print axioms SplitLast.prodS_unit
#print axioms SplitLast.addP_eq
#print axioms SplitLast.mulP_eq
