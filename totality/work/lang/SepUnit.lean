/-
  lang/SepUnit — a separable monic polynomial has unit derivatives at the roots of its splitting ring
  (LGL P2d-0, T4). For a ring map φ : S → T, the formal derivative commutes with φ (derivP_map); if
  a G + c G' = 1 over S and φ(G)(b) = 0 then φ(G)'(b) is a unit (sep_unit, inverse c(b)). The chain of
  lang/SplitUnit is restated for a chain known only below a bound N (chainB, vand_unitB), and on the
  universal splitting ring of lang/SplitRing (fuel n ≤ deg G) the Vandermonde determinant of the roots
  b_0, …, b_(n−1) is a unit when G is separable.                                                  (split_unit)
    derivP_map, sep_unit, lt_of_add, chainB, vand_unitB, split_unit
  Lean 4 core plus lang/SplitRing, lang/SplitUnit, lang/FactorRoot, lang/CompMap; proofs by hand (lib_ring),
  no axioms.
-/
import lang.SplitRing
import lang.SplitUnit
import lang.FactorRoot
import lang.CompMap

namespace SepUnit

open DetChain DetN
open LibPoly (ev addP)
open Found.Mot55 (RHom)
open Found.Mot57 (Ext)
open Found.Mot58 (addR mulR)
open Found.Mot60 (ZTest)
open HenselPoly (derivP)
open LinFacM (lin)
open MulMat (colsF)
open NormDvd (pw)
open RootScale (ev_ext ev_addR ev_mulR)
open SplitUnit (Unit prodK prodK_unit prodE_unit diag_unit ev_lin)
open SplitRing (SR split_q0 split_chain)
open VandN (NP np_ev vand_det)

section maps
variable {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L)

/-- the formal derivative commutes with a ring map. -/
theorem derivP_map : ∀ p : List S, derivP L (p.map φ.f) = (derivP K p).map φ.f
  | [] => rfl
  | _ :: p => by
    show addP L (p.map φ.f) (L.zero :: derivP L (p.map φ.f)) = (addP K p (K.zero :: derivP K p)).map φ.f
    rw [CompMap.map_addP K L φ, derivP_map p]
    show _ = addP L (p.map φ.f) (φ.f K.zero :: (derivP K p).map φ.f)
    rw [φ.zero]

/-- **a G + c G' = 1 and φ(G)(b) = 0 give φ(G)'(b) a unit.** -/
theorem sep_unit (G a c : List S) (hB : Ext K (addR K (mulR K a G) (mulR K c (derivP K G))) [K.one])
    (b : T) (hG : ev L (G.map φ.f) b = L.zero) : Unit L (ev L (derivP L (G.map φ.f)) b) := by
  have e := ev_ext L b _ _ (FactorRoot.map_ext K L φ _ _ hB)
  rw [ev_ext L b _ _ (FactorRoot.map_addR K L φ _ _), ev_addR,
    ev_ext L b _ _ (FactorRoot.map_mulR K L φ G a), ev_mulR,
    ev_ext L b _ _ (FactorRoot.map_mulR K L φ (derivP K G) c), ev_mulR, hG] at e
  have e2 : ev L ([K.one].map φ.f) b = L.one := by
    show L.add (φ.f K.one) (L.mul b L.zero) = L.one
    rw [φ.one]
    lib_ring
  rw [e2] at e
  refine ⟨ev L (c.map φ.f) b, ?_⟩
  rw [derivP_map K L φ G, ← e]
  lib_ring
end maps

section chain
variable {R : Type} (K : CRing R) (b : Nat → R) (Q : Nat → List R)

theorem lt_of_add (i d k N : Nat) (h : i + d = k) (hk : k < N) : i < N :=
  Nat.lt_of_le_of_lt (Nat.le_add_right i d) (by rw [h]; exact hk)

/-- the chain of lang/SplitUnit for a chain known below N. -/
theorem chainB (N : Nat) (hQ : ∀ i, i < N → Ext K (lin K (b i) (Q (i + 1))) (Q i)) (k : Nat) (hk : k < N) :
    ∀ (d i : Nat), i + d = k →
    ev K (Q i) (b k) = K.zero ∧
      ev K (derivP K (Q i)) (b k) = K.mul (prodK K b k i d) (ev K (derivP K (Q k)) (b k))
  | 0, i, hik => by
    have hik' : i = k := hik
    subst hik'
    refine ⟨?_, (K.one_mul _).symm⟩
    rw [← ev_ext K (b i) _ _ (hQ i hk), ev_lin, K.add_neg, zero_mul' K]
  | d + 1, i, hik => by
    have ih := chainB N hQ k hk d (i + 1) ((SplitUnit.add_one_comm i d).trans hik)
    have hi := lt_of_add i (d + 1) k N hik hk
    have e0 : ev K (Q i) (b k) = K.mul (K.add (b k) (K.neg (b i))) (ev K (Q (i + 1)) (b k)) := by
      rw [← ev_ext K (b k) _ _ (hQ i hi), ev_lin]
    have e1 : ev K (derivP K (Q i)) (b k) = K.add (ev K (Q (i + 1)) (b k))
        (K.mul (K.add (b k) (K.neg (b i))) (ev K (derivP K (Q (i + 1))) (b k))) := by
      rw [← DerivEv.der_ext K (b k) _ _ (hQ i hi), DerivEv.der_lin]
    refine ⟨?_, ?_⟩
    · rw [e0, ih.1, mul_zero K]
    · rw [e1, ih.1, ih.2, K.zero_add]
      show _ = K.mul (K.mul (K.add (b k) (K.neg (b i))) (prodK K b k (i + 1) d)) _
      lib_ring

/-- unit derivatives at the roots make the Vandermonde determinant a unit (bounded chain). -/
theorem vand_unitB (N : Nat) (hQ : ∀ i, i < N → Ext K (lin K (b i) (Q (i + 1))) (Q i)) (t : Nat) (ht : t ≤ N)
    (hu : ∀ k, k < t → Unit K (ev K (derivP K (Q 0)) (b k))) :
    Unit K (det K t (colsF (fun k j => pw K (b k) j) t)) := by
  rw [vand_det]
  exact diag_unit K t _ (fun l hl => by
    show Unit K (ev K (NP K b l) (b l))
    rw [np_ev]
    exact prodE_unit K b l l (fun i hi => by
      have hc := (chainB K b Q N hQ l (Nat.lt_of_lt_of_le hl ht) l 0 (Nat.zero_add l)).2
      have hP : Unit K (prodK K b l 0 l) := by
        have hu' := hu l hl
        rw [hc] at hu'
        exact SplitUnit.unit_mul_l K _ _ hu'
      have e := prodK_unit K b l l 0 hP i hi
      rw [Nat.zero_add] at e
      exact e))
end chain

/-- **in the universal splitting ring of a separable monic G the Vandermonde determinant of the roots is a
unit.** -/
theorem split_unit (n : Nat) (S : Type) (KS : CRing S) (Z : ZTest KS) (h : List S) (hn : n ≤ h.length)
    (a c : List S)
    (hB : Ext KS (addR KS (mulR KS a (h ++ [KS.one])) (mulR KS c (derivP KS (h ++ [KS.one])))) [KS.one]) :
    Unit (SR n S KS Z h).L
      (det (SR n S KS Z h).L n (colsF (fun k j => pw (SR n S KS Z h).L ((SR n S KS Z h).b k) j) n)) :=
  vand_unitB (SR n S KS Z h).L (SR n S KS Z h).b (SR n S KS Z h).Q n (split_chain n S KS Z h hn) n
    (Nat.le_refl n) (fun k hk => by
      have q0 := split_q0 n S KS Z h
      rw [DerivEv.der_ext (SR n S KS Z h).L ((SR n S KS Z h).b k) _ _ q0]
      exact sep_unit KS (SR n S KS Z h).L (SR n S KS Z h).φ (h ++ [KS.one]) a c hB ((SR n S KS Z h).b k)
        ((ev_ext (SR n S KS Z h).L ((SR n S KS Z h).b k) _ _ q0).symm.trans
          (chainB (SR n S KS Z h).L (SR n S KS Z h).b (SR n S KS Z h).Q n (split_chain n S KS Z h hn) k hk
            k 0 (Nat.zero_add k)).1))

end SepUnit

#print axioms SepUnit.derivP_map
#print axioms SepUnit.sep_unit
#print axioms SepUnit.lt_of_add
#print axioms SepUnit.chainB
#print axioms SepUnit.vand_unitB
#print axioms SepUnit.split_unit
