/-
  lang/SplitList — splitting several monic polynomials in turn (LGL P2d-0, T4, good shift). Given a ring S with a
  zero test and monic polynomials p_k ++ [1] (k < n), split p_0 (lang/SplitRing, fuel deg p_0), map the rest to the
  new ring and recurse. The result is a ring B with a structure map φ : S → B, a norm-down for φ
  (lang/NormDown), roots b_(k,j) and quotient chains Q_(k,j) with, for k < n and j < deg p_k,
      Q_(k,0) = φ(p_k ++ [1]),   Q_(k,j) = (x − b_(k,j)) Q_(k,j+1)   (coefficientwise).        (sl_q0, sl_chain)
    OutL, SL, map_chain, sl_q0, sl_chain
  Lean 4 core plus lang/NormDown and lang/SepUnit; proofs by hand, no axioms.
-/
import lang.NormDown
import lang.SepUnit

namespace SplitList

open DetChain
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (Ext ext_refl ext_symm ext_trans)
open Found.Mot60 (ZTest)
open FactorRoot (map_ext)
open LinFacM (lin)
open SplitRing (SR idH compH map_lin map_comp_ext split_q0 split_chain)
open NormDown (ND ndId ndComp ndSR)

/-- the output of splitting several polynomials. -/
structure OutL {S : Type} (KS : CRing S) where
  T : Type
  L : CRing T
  Z : ZTest L
  φ : RHom KS L
  nd : ND KS L φ
  b : Nat → Nat → T
  Q : Nat → Nat → List T

/-- **split p_0, …, p_(n−1) in turn.** -/
def SL : (n : Nat) → (S : Type) → (KS : CRing S) → ZTest KS → (Nat → List S) → OutL KS
  | 0, S, KS, Z, _ => ⟨S, KS, Z, idH KS, ndId KS, fun _ _ => KS.zero, fun _ _ => [KS.one]⟩
  | n + 1, S, KS, Z, ps =>
    let r := SR (ps 0).length S KS Z (ps 0)
    let rest := SL n r.T r.L r.Z (fun k => (ps (k + 1)).map r.φ.f)
    ⟨rest.T, rest.L, rest.Z, compH rest.φ r.φ,
      ndComp (ndSR (ps 0).length S KS Z (ps 0) (Nat.le_refl _)) rest.nd,
      fun k j => match k with
        | 0 => rest.φ.f (r.b j)
        | k + 1 => rest.b k j,
      fun k j => match k with
        | 0 => (r.Q j).map rest.φ.f
        | k + 1 => rest.Q k j⟩

/-- a chain link survives a ring map. -/
theorem map_chain {A B : Type} (KA : CRing A) (KB : CRing B) (ψ : RHom KA KB) (b : A) (q q' : List A)
    (h : Ext KA (lin KA b q) q') : Ext KB (lin KB (ψ.f b) (q.map ψ.f)) (q'.map ψ.f) :=
  ext_trans _ _ _ _ (ext_symm _ _ _ (map_lin KA KB ψ b q)) (map_ext KA KB ψ _ _ h)

/-- **Q_(k,0) = φ(p_k ++ [1]).** -/
theorem sl_q0 : ∀ (n : Nat) (S : Type) (KS : CRing S) (Z : ZTest KS) (ps : Nat → List S) (k : Nat), k < n →
    Ext (SL n S KS Z ps).L ((SL n S KS Z ps).Q k 0) ((ps k ++ [KS.one]).map (SL n S KS Z ps).φ.f)
  | 0, _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, S, KS, Z, ps, 0, _ =>
    ext_trans _ _ _ _
      (map_ext _ _ (SL n (SR (ps 0).length S KS Z (ps 0)).T (SR (ps 0).length S KS Z (ps 0)).L
          (SR (ps 0).length S KS Z (ps 0)).Z (fun k => (ps (k + 1)).map (SR (ps 0).length S KS Z (ps 0)).φ.f)).φ
        _ _ (split_q0 (ps 0).length S KS Z (ps 0)))
      (map_comp_ext KS _ (SR (ps 0).length S KS Z (ps 0)).φ _ _ _)
  | n + 1, S, KS, Z, ps, k + 1, hk => by
    have ih := sl_q0 n (SR (ps 0).length S KS Z (ps 0)).T (SR (ps 0).length S KS Z (ps 0)).L
      (SR (ps 0).length S KS Z (ps 0)).Z (fun k => (ps (k + 1)).map (SR (ps 0).length S KS Z (ps 0)).φ.f) k
      (Nat.lt_of_succ_lt_succ hk)
    rw [← QuotMap.map_G KS (SR (ps 0).length S KS Z (ps 0)).L (SR (ps 0).length S KS Z (ps 0)).φ (ps (k + 1))] at ih
    exact ext_trans _ _ _ _ ih (map_comp_ext KS _ (SR (ps 0).length S KS Z (ps 0)).φ _ _ _)

/-- **the chains**: Q_(k,j) = (x − b_(k,j)) Q_(k,j+1) for k < n, j < deg p_k. -/
theorem sl_chain : ∀ (n : Nat) (S : Type) (KS : CRing S) (Z : ZTest KS) (ps : Nat → List S) (k : Nat), k < n →
    ∀ j, j < (ps k).length →
    Ext (SL n S KS Z ps).L (lin (SL n S KS Z ps).L ((SL n S KS Z ps).b k j) ((SL n S KS Z ps).Q k (j + 1)))
      ((SL n S KS Z ps).Q k j)
  | 0, _, _, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, S, KS, Z, ps, 0, _, j, hj =>
    map_chain _ _ (SL n (SR (ps 0).length S KS Z (ps 0)).T (SR (ps 0).length S KS Z (ps 0)).L
        (SR (ps 0).length S KS Z (ps 0)).Z (fun k => (ps (k + 1)).map (SR (ps 0).length S KS Z (ps 0)).φ.f)).φ
      _ _ _ (split_chain (ps 0).length S KS Z (ps 0) (Nat.le_refl _) j hj)
  | n + 1, S, KS, Z, ps, k + 1, hk, j, hj =>
    sl_chain n (SR (ps 0).length S KS Z (ps 0)).T (SR (ps 0).length S KS Z (ps 0)).L
      (SR (ps 0).length S KS Z (ps 0)).Z (fun k => (ps (k + 1)).map (SR (ps 0).length S KS Z (ps 0)).φ.f) k
      (Nat.lt_of_succ_lt_succ hk) j (Nat.lt_of_lt_of_le hj (Nat.le_of_eq (DetN.len_map' _ _).symm))

end SplitList

#print axioms SplitList.SL
#print axioms SplitList.map_chain
#print axioms SplitList.sl_q0
#print axioms SplitList.sl_chain
