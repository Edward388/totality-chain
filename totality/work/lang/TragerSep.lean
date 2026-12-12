/-
  lang/TragerSep — a separable shifted Trager norm exists (LGL P2d-0, T4, Tr18). Let K be a field with a zero
  test and no zero divisors, 1 ≠ 0, G = h ++ [1] (h = h0 :: hs) separable (a G + c G' = 1 coefficientwise),
  K0 = K[y]/(G), g ∈ K0[x] monic of degree d + 1 and separable, and suppose K has arbitrarily long lists of
  pairwise distinct nonzero elements. Then for some s ∈ K the norm N_s = N(g(x − s θ)) (lang/TragerAbs) is monic
  of degree (d + 1) deg G and separable:
      N_s = h' ++ [1],   A N_s + u N_s' = 1.                                                       (trager_sep)
  Construction: the universal splitting ring of G (lang/SplitRing, roots b_k: lang/NormSplit), the conjugates
  σ_k(g) split in turn (lang/SplitList), the norm-down of the tower (lang/NormDown), a good x from
  lang/ShiftProd for u = b_k − b_k', δ = β_(k,j) − β_(k',j'), and s = 1/x.
    unit_map, R1, bS, sig, psL, R2, ndT, trager_sep
  Lean 4 core plus lang/TragerAbs, lang/ShiftProd, lang/SplitList; proofs by hand (lib_ring), no axioms.
-/
import lang.TragerAbs
import lang.ShiftProd
import lang.SplitList

namespace TragerSep

open DetChain DetN
open LibPoly (ev Dist)
open Found.Mot55 (RHom)
open Found.Mot57 (Ext ext_symm ext_trans)
open Found.Mot58 (addR mulR)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (qRing Gm)
open ResEuclid (FieldT)
open HenselPoly (derivP)
open SplitUnit (Unit unit_mul)
open MonicD (MonicD firstN monic_split len_firstN dsum)
open QuotEval (sigH)
open FactorRoot (map_ext)
open SplitRing (SR compH split_q0 split_chain)
open SplitList (SL)
open NormDown (ND ndComp ndSR)
open TragerAbs (Nsh aSh)

theorem unit_map {A C : Type} {KA : CRing A} {KC : CRing C} (ψ : RHom KA KC) (x : A) (h : Unit KA x) :
    Unit KC (ψ.f x) := by
  cases h with
  | intro w hw => exact ⟨ψ.f w, by rw [← ψ.mul, hw, ψ.one]⟩

section
variable {S : Type} (K : CRing S) (F : FieldT K) (h0 : S) (hs : List S)

/-- the splitting ring of G. -/
def R1 : SplitRing.Out K := SR (h0 :: hs).length S K F.Z (h0 :: hs)

/-- its roots b_k (all k). -/
def bS : Nat → (R1 K F h0 hs).T := NormSplit.rootsS S K F.Z h0 hs

/-- the conjugates σ_k : K0 → L1. -/
def sig (k : Nat) : RHom (qRing K F.Z (h0 :: hs)) (R1 K F h0 hs).L :=
  sigH K F.Z (R1 K F h0 hs).L (R1 K F h0 hs).φ (h0 :: hs) (bS K F h0 hs k) (NormSplit.roots_root S K F.Z h0 hs k)

variable (g : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))) (d : Nat)

/-- the lower coefficients of σ_k(g). -/
def psL (k : Nat) : List (R1 K F h0 hs).T := firstN (R1 K F h0 hs).L (g.1.map (sig K F h0 hs k).f) (d + 1)

/-- the conjugates split in turn. -/
def R2 : SplitList.OutL (R1 K F h0 hs).L :=
  SL (h0 :: hs).length (R1 K F h0 hs).T (R1 K F h0 hs).L (R1 K F h0 hs).Z (psL K F h0 hs g d)

/-- the norm-down of the tower. -/
def ndT : ND K (R2 K F h0 hs g d).L (compH (R2 K F h0 hs g d).φ (R1 K F h0 hs).φ) :=
  ndComp (ndSR (h0 :: hs).length S K F.Z (h0 :: hs) (Nat.le_refl _)) (R2 K F h0 hs g d).nd
end

/-- **for a separable G and a separable monic g over K0 some shifted Trager norm is separable.** -/
theorem trager_sep {S : Type} (K : CRing S) (F : FieldT K) (hK : NoZD K) (h10 : K.one = K.zero → False)
    (h0 : S) (hs : List S) (aG cG : List S)
    (hB : Ext K (addR K (mulR K aG ((h0 :: hs) ++ [K.one])) (mulR K cG (derivP K ((h0 :: hs) ++ [K.one]))))
      [K.one])
    (g : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))) (d : Nat)
    (hg : MonicD (qRing K F.Z (h0 :: hs)) g.1 (d + 1))
    (Ag ug : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)))
    (hsep : (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).add
        ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul Ag
          (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) g.1))
        ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul ug
          (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) (derivP (qRing K F.Z (h0 :: hs)) g.1)))
      = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).one)
    (hlist : ∀ M : Nat, Exists fun l : List S => Dist l ∧ M < l.length ∧ ∀ x, x ∈ l → F.Z.isZ x = false) :
    Exists fun s : S =>
      Nsh K F (h0 :: hs) g s = Gm K F.Z (firstN K (Nsh K F (h0 :: hs) g s).1 (dsum (d + 1) (h0 :: hs).length)) ∧
      Exists fun A : PolT K F.Z => Exists fun u : PolT K F.Z =>
        (polRing K F.Z).add ((polRing K F.Z).mul A
            (Gm K F.Z (firstN K (Nsh K F (h0 :: hs) g s).1 (dsum (d + 1) (h0 :: hs).length))))
          ((polRing K F.Z).mul u (mk K F.Z (derivP K
            (firstN K (Nsh K F (h0 :: hs) g s).1 (dsum (d + 1) (h0 :: hs).length) ++ [K.one]))))
          = (polRing K F.Z).one := by
  -- lengths of the split blocks
  have hl : ∀ k, (psL K F h0 hs g d k).length = d + 1 := fun k =>
    len_firstN (R1 K F h0 hs).L (d + 1) _
  -- 1 ≠ 0 at the top
  have h10' : (R2 K F h0 hs g d).L.one = (R2 K F h0 hs g d).L.zero → False :=
    NormDown.nd_nontriv K (R2 K F h0 hs g d).L _ (ndT K F h0 hs g d) h10
  -- unit derivatives of G at its roots, hence unit root differences
  have huR : ∀ k, k < (h0 :: hs).length → Unit (R1 K F h0 hs).L
      (ev (R1 K F h0 hs).L (derivP (R1 K F h0 hs).L ((R1 K F h0 hs).Q 0)) ((R1 K F h0 hs).b k)) := fun k hk => by
    have q0 : Ext (R1 K F h0 hs).L ((R1 K F h0 hs).Q 0) (((h0 :: hs) ++ [K.one]).map (R1 K F h0 hs).φ.f) :=
      split_q0 (h0 :: hs).length S K F.Z (h0 :: hs)
    rw [DerivEv.der_ext (R1 K F h0 hs).L ((R1 K F h0 hs).b k) _ _ q0]
    exact SepUnit.sep_unit K (R1 K F h0 hs).L (R1 K F h0 hs).φ ((h0 :: hs) ++ [K.one]) aG cG hB ((R1 K F h0 hs).b k)
      ((RootScale.ev_ext (R1 K F h0 hs).L ((R1 K F h0 hs).b k) _ _ q0).symm.trans
        (SepUnit.chainB (R1 K F h0 hs).L (R1 K F h0 hs).b (R1 K F h0 hs).Q (h0 :: hs).length
          (split_chain (h0 :: hs).length S K F.Z (h0 :: hs) (Nat.le_refl _)) k hk k 0 (Nat.zero_add k)).1)
  have hu : ∀ k k', k < (h0 :: hs).length → k' < (h0 :: hs).length → k ≠ k' →
      Unit (R2 K F h0 hs g d).L ((R2 K F h0 hs g d).L.add ((R2 K F h0 hs g d).φ.f (bS K F h0 hs k))
        ((R2 K F h0 hs g d).L.neg ((R2 K F h0 hs g d).φ.f (bS K F h0 hs k')))) := fun k k' hk hk' hne => by
    rw [← (R2 K F h0 hs g d).φ.neg, ← (R2 K F h0 hs g d).φ.add]
    refine unit_map (R2 K F h0 hs g d).φ _ ?_
    show Unit (R1 K F h0 hs).L ((R1 K F h0 hs).L.add
      (NormSplit.pick (R1 K F h0 hs).b (h0 :: hs).length k (Nat.decLt k (h0 :: hs).length))
      ((R1 K F h0 hs).L.neg (NormSplit.pick (R1 K F h0 hs).b (h0 :: hs).length k' (Nat.decLt k' (h0 :: hs).length))))
    rw [NormSplit.pick_eq _ _ k hk, NormSplit.pick_eq _ _ k' hk']
    exact RootDiff.diff_unit (R1 K F h0 hs).L (R1 K F h0 hs).b (R1 K F h0 hs).Q (h0 :: hs).length
      (split_chain (h0 :: hs).length S K F.Z (h0 :: hs) (Nat.le_refl _)) huR k' k hk' hk (fun e => hne e.symm)
  -- a good x and s = 1/x
  cases ShiftProd.shift_good K F hK h10 (R2 K F h0 hs g d).L _ (ndT K F h0 hs g d) (h0 :: hs).length (d + 1)
      (fun k k' => (R2 K F h0 hs g d).L.add ((R2 K F h0 hs g d).φ.f (bS K F h0 hs k))
        ((R2 K F h0 hs g d).L.neg ((R2 K F h0 hs g d).φ.f (bS K F h0 hs k'))))
      (fun k j k' j' => (R2 K F h0 hs g d).L.add ((R2 K F h0 hs g d).b k j)
        ((R2 K F h0 hs g d).L.neg ((R2 K F h0 hs g d).b k' j'))) hu with
  | intro M hM => cases hlist M with
    | intro l hlst => cases hM l hlst.1 hlst.2.1 with
      | intro x hx =>
        have hz := hlst.2.2 x hx.1
        have htw : (R2 K F h0 hs g d).L.mul ((R2 K F h0 hs g d).φ.f ((R1 K F h0 hs).φ.f (F.inv x)))
            ((compH (R2 K F h0 hs g d).φ (R1 K F h0 hs).φ).f x) = (R2 K F h0 hs g d).L.one := by
          show (R2 K F h0 hs g d).L.mul ((compH (R2 K F h0 hs g d).φ (R1 K F h0 hs).φ).f (F.inv x))
            ((compH (R2 K F h0 hs g d).φ (R1 K F h0 hs).φ).f x) = _
          rw [← (compH (R2 K F h0 hs g d).φ (R1 K F h0 hs).φ).mul, F.inv_mul x hz,
            (compH (R2 K F h0 hs g d).φ (R1 K F h0 hs).φ).one]
        refine ⟨F.inv x, TragerAbs.trager_abs K F (h0 :: hs) hs.length rfl g d Ag ug hsep (F.inv x)
          (R1 K F h0 hs).L (R1 K F h0 hs).Z (R1 K F h0 hs).φ (bS K F h0 hs) (NormSplit.roots_root S K F.Z h0 hs)
          (NormSplit.roots_unit S K F.Z h0 hs aG cG hB)
          (R2 K F h0 hs g d).L (R2 K F h0 hs g d).Z (R2 K F h0 hs g d).φ h10'
          (R2 K F h0 hs g d).b (R2 K F h0 hs g d).Q ?_ ?_ ?_ ?_⟩
        · intro k hk j hj
          exact SplitList.sl_chain (h0 :: hs).length (R1 K F h0 hs).T (R1 K F h0 hs).L (R1 K F h0 hs).Z
            (psL K F h0 hs g d) k hk j (Nat.lt_of_lt_of_le hj (Nat.le_of_eq (hl k).symm))
        · intro k hk
          have e := SplitLast.sl_last (h0 :: hs).length (R1 K F h0 hs).T (R1 K F h0 hs).L (R1 K F h0 hs).Z
            (psL K F h0 hs g d) k hk
          rw [hl k] at e
          exact e
        · intro k hk
          exact ext_trans _ _ _ _ (SplitList.sl_q0 (h0 :: hs).length (R1 K F h0 hs).T (R1 K F h0 hs).L
              (R1 K F h0 hs).Z (psL K F h0 hs g d) k hk)
            (map_ext (R1 K F h0 hs).L (R2 K F h0 hs g d).L (R2 K F h0 hs g d).φ _ _
              (ext_symm _ _ _ (monic_split (R1 K F h0 hs).L (d + 1) (g.1.map (sig K F h0 hs k).f)
                (CompMonic.map_monic (qRing K F.Z (h0 :: hs)) (R1 K F h0 hs).L (sig K F h0 hs k) g.1 (d + 1) hg))))
        · intro k k' j j' hk hk' hj hj' hne
          have hP := hx.2 k k' j j' hk hk' hj hj' hne
          show Unit (R2 K F h0 hs g d).L ((R2 K F h0 hs g d).L.add ((R2 K F h0 hs g d).L.add
              ((R2 K F h0 hs g d).b k j) ((R2 K F h0 hs g d).L.mul
                ((R2 K F h0 hs g d).φ.f ((R1 K F h0 hs).φ.f (F.inv x))) ((R2 K F h0 hs g d).φ.f (bS K F h0 hs k))))
            ((R2 K F h0 hs g d).L.neg ((R2 K F h0 hs g d).L.add ((R2 K F h0 hs g d).b k' j')
              ((R2 K F h0 hs g d).L.mul ((R2 K F h0 hs g d).φ.f ((R1 K F h0 hs).φ.f (F.inv x)))
                ((R2 K F h0 hs g d).φ.f (bS K F h0 hs k'))))))
          have e1 : ∀ t w U D : (R2 K F h0 hs g d).T, (R2 K F h0 hs g d).L.mul t ((R2 K F h0 hs g d).L.add U
              ((R2 K F h0 hs g d).L.mul w D))
              = (R2 K F h0 hs g d).L.add ((R2 K F h0 hs g d).L.mul t U)
                ((R2 K F h0 hs g d).L.mul ((R2 K F h0 hs g d).L.mul t w) D) := fun t w U D => by lib_ring
          have e2 : ∀ t bk bk' βk βk' : (R2 K F h0 hs g d).T,
              (R2 K F h0 hs g d).L.add ((R2 K F h0 hs g d).L.add βk ((R2 K F h0 hs g d).L.mul t bk))
                ((R2 K F h0 hs g d).L.neg ((R2 K F h0 hs g d).L.add βk' ((R2 K F h0 hs g d).L.mul t bk')))
              = (R2 K F h0 hs g d).L.add ((R2 K F h0 hs g d).L.mul t ((R2 K F h0 hs g d).L.add bk
                  ((R2 K F h0 hs g d).L.neg bk')))
                ((R2 K F h0 hs g d).L.mul (R2 K F h0 hs g d).L.one
                  ((R2 K F h0 hs g d).L.add βk ((R2 K F h0 hs g d).L.neg βk'))) := fun t bk bk' βk βk' => by lib_ring
          rw [e2, ← htw, ← e1]
          exact unit_mul _ _ _ ⟨_, htw⟩ hP

end TragerSep

#print axioms TragerSep.unit_map
#print axioms TragerSep.R1
#print axioms TragerSep.bS
#print axioms TragerSep.sig
#print axioms TragerSep.psL
#print axioms TragerSep.R2
#print axioms TragerSep.ndT
#print axioms TragerSep.trager_sep
