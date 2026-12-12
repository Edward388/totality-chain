/-
  lang/TragerAbs — the shifted Trager norm is separable, given the splitting data (LGL P2d-0, T4, Tr18).
  Let K be a field with a zero test, G = h ++ [1] of degree m = |h| ≥ 1, K0 = K[y]/(G) with θ the class of y,
  g ∈ K0[x] monic of degree d + 1 and separable (A g + u g' = 1), s ∈ K, and
      g_s(x) = g(x − s θ),   N_s = N_(K0[x]/K[x])(g_s)  (lang/NormAbs on lang/PolCoord).        (gsh, Nsh)
  Suppose φ1 : K → L1 has roots b_k (k < m) of φ1(G) with a unit Vandermonde determinant, φ2 : L1 → L2 with
  1 ≠ 0 in L2, and in L2 the conjugates φ2 σ_k(g) split as chains with roots β_(k,j) (j ≤ d) such that, with
  a_k = φ2(φ1(s) b_k), every (β_(k,j) + a_k) − (β_(k',j') + a_k') with k ≠ k' is a unit. Then N_s is monic of
  degree (d + 1) m and separable:
      N_s = h' ++ [1],   A N_s + u N_s' = 1   (h' = the lower coefficients of N_s).           (trager_abs)
  Proof: φ(N_s) = Π_k φ2 σ_k(g_s) = Π_k Q_(k,0)(x − a_k) (lang/NormPolSplit, lang/ShiftPoly), then
  lang/ShiftRoots and the criterion lang/SepCrit.
    sep_of_roots, map_map', prodT_hom, prodT_congr, aSh, gsh, Nsh, factor_eq, trager_abs
  Lean 4 core plus lang/ShiftRoots, lang/ShiftPoly, lang/NormPolSplit, lang/SplitRing; proofs by hand, no axioms.
-/
import lang.ShiftRoots
import lang.ShiftPoly
import lang.NormPolSplit

namespace TragerAbs

open DetChain DetN
open LibPoly (ev)
open LibPolyComp (compP)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_refl ext_symm ext_trans)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open PolQuotZ (QT qRing Gm)
open AdjRootZ (iota theta)
open MulMat (colsF)
open NormDvd (pw)
open ResEuclid (FieldT)
open HenselPoly (derivP)
open LinFacM (lin)
open SplitUnit (Unit)
open NormProd (prodT)
open NormSplit (pick pick_prop pick_eq colsF_congr)
open MonicD (MonicD firstN monic_split len_firstN dsum monic_ext)
open QuotEval (sigH)
open QuotMap (polMapH)
open FactorRoot (map_ext)
open SplitRing (compH)

/-- **separability from roots with a unit Vandermonde determinant and unit derivatives.** -/
theorem sep_of_roots {S B : Type} (K : CRing S) (F : FieldT K) (h : List S) (m' : Nat) (hm : h.length = m' + 1)
    (L : CRing B) (φ : RHom K L) (h10 : L.one = L.zero → False) (γ : Nat → B)
    (hr : ∀ i, i < h.length → ev L ((h ++ [K.one]).map φ.f) (γ i) = L.zero)
    (hV : Unit L (det L h.length (colsF (fun i j => pw L (γ i) j) h.length)))
    (hD : ∀ i, i < h.length → Unit L (ev L (derivP L ((h ++ [K.one]).map φ.f)) (γ i))) :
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
    (fun a => pick_prop (fun z => ev L ((h ++ [K.one]).map φ.f) z = L.zero) γ h.length a hr hpos _) ?_ ?_
  · show Unit L (det L h.length (colsF (fun a j => pw L (pick γ h.length a (Nat.decLt a h.length)) j) h.length))
    rw [ec]
    exact hV
  · intro a ha
    show Unit L (ev L (derivP L ((h ++ [K.one]).map φ.f)) (pick γ h.length a (Nat.decLt a h.length)))
    rw [pick_eq γ h.length a ha]
    exact hD a ha

theorem map_map' {X Y W : Type} (f : X → Y) (g : Y → W) : ∀ l : List X, (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | a :: l => congrArg (List.cons (g (f a))) (map_map' f g l)

/-- a ring map carries products to products. -/
theorem prodT_hom {A C : Type} {KA : CRing A} {KC : CRing C} (ψ : RHom KA KC) :
    ∀ (n : Nat) (c : Nat → A), ψ.f (prodT KA n c) = prodT KC n (fun k => ψ.f (c k))
  | 0, _ => ψ.one
  | n + 1, c => (ψ.mul _ _).trans (congrArg (KC.mul (ψ.f (c 0))) (prodT_hom ψ n (fun k => c (k + 1))))

theorem prodT_congr {T : Type} (L : CRing T) : ∀ (n : Nat) (c c' : Nat → T), (∀ k, k < n → c k = c' k) →
    prodT L n c = prodT L n c'
  | 0, _, _, _ => rfl
  | n + 1, c, c', h => by
    show L.mul (c 0) (prodT L n (fun k => c (k + 1))) = L.mul (c' 0) (prodT L n (fun k => c' (k + 1)))
    rw [h 0 (Nat.zero_lt_succ n), prodT_congr L n _ _ (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))]

/-- a_k = φ2(φ1(s) b_k). -/
def aSh {S B1 B2 : Type} {K : CRing S} (L1 : CRing B1) (L2 : CRing B2) (φ1 : RHom K L1) (φ2 : RHom L1 L2) (s : S)
    (b : Nat → B1) (k : Nat) : B2 :=
  L2.mul (φ2.f (φ1.f s)) (φ2.f (b k))

/-- g_s(x) = g(x − s θ). -/
def gsh {S : Type} (K : CRing S) (F : FieldT K) (h : List S) (g : PolT (qRing K F.Z h) (QuotZT.qTestZ K F.Z h))
    (s : S) : PolT (qRing K F.Z h) (QuotZT.qTestZ K F.Z h) :=
  mk (qRing K F.Z h) (QuotZT.qTestZ K F.Z h) (compP (qRing K F.Z h)
    [(qRing K F.Z h).neg ((qRing K F.Z h).mul ((iota K F.Z h).f s) (theta K F.Z h)), (qRing K F.Z h).one] g.1)

/-- N_s = N(g_s). -/
def Nsh {S : Type} (K : CRing S) (F : FieldT K) (h : List S) (g : PolT (qRing K F.Z h) (QuotZT.qTestZ K F.Z h))
    (s : S) : PolT K F.Z :=
  NormAbs.normA (PolCoord.polCS K F.Z h (QuotZT.qTestZ K F.Z h)) (gsh K F h g s)

/-- **each conjugate of g_s, pushed to L2, is the shifted chain head.** -/
theorem factor_eq {S B1 B2 : Type} (K : CRing S) (F : FieldT K) (h : List S)
    (g : PolT (qRing K F.Z h) (QuotZT.qTestZ K F.Z h)) (s : S)
    (L1 : CRing B1) (Z1 : ZTest L1) (φ1 : RHom K L1) (b : Nat → B1)
    (hb : ∀ k, ev L1 ((h ++ [K.one]).map φ1.f) (b k) = L1.zero)
    (L2 : CRing B2) (Z2 : ZTest L2) (φ2 : RHom L1 L2) (Q : Nat → Nat → List B2) (k : Nat)
    (h0 : Ext L2 (Q k 0) ((g.1.map (sigH K F.Z L1 φ1 h (b k) (hb k)).f).map φ2.f)) :
    (polMapH L1 Z1 L2 Z2 φ2).f ((polMapH (qRing K F.Z h) (QuotZT.qTestZ K F.Z h) L1 Z1
        (sigH K F.Z L1 φ1 h (b k) (hb k))).f (gsh K F h g s))
      = ShiftRoots.shP L2 Z2 (aSh L1 L2 φ1 φ2 s b) Q k := by
  have e1 : ((compP (qRing K F.Z h)
      [(qRing K F.Z h).neg ((qRing K F.Z h).mul ((iota K F.Z h).f s) (theta K F.Z h)), (qRing K F.Z h).one]
        g.1).map (sigH K F.Z L1 φ1 h (b k) (hb k)).f).map φ2.f
      = compP L2 [L2.neg (aSh L1 L2 φ1 φ2 s b k), L2.one]
          ((g.1.map (sigH K F.Z L1 φ1 h (b k) (hb k)).f).map φ2.f) := by
    rw [ShiftPoly.map_shift, ShiftPoly.sig_shift, ShiftPoly.map_shift, φ2.mul]
    rfl
  show mk L2 Z2 ((mk L1 Z1 ((gsh K F h g s).1.map (sigH K F.Z L1 φ1 h (b k) (hb k)).f)).1.map φ2.f)
    = mk L2 Z2 (compP L2 [L2.neg (aSh L1 L2 φ1 φ2 s b k), L2.one] (Q k 0))
  exact mk_eq L2 Z2 _ _
    (ext_trans L2 _ _ _ (map_ext L1 L2 φ2 _ _ (ext_mk L1 Z1 _))
      (ext_trans L2 _ _ _ (map_ext L1 L2 φ2 _ _ (map_ext (qRing K F.Z h) L1 (sigH K F.Z L1 φ1 h (b k) (hb k)) _ _
          (ext_mk (qRing K F.Z h) (QuotZT.qTestZ K F.Z h) _)))
        (ext_trans L2 _ _ _ (fun i => congrArg (fun l => coef L2 l i) e1)
          (ShiftPoly.comp_congr L2 _ _ _ (ext_symm L2 _ _ h0)))))

/-- **the shifted Trager norm is separable (abstract form).** -/
theorem trager_abs {S B1 B2 : Type} (K : CRing S) (F : FieldT K) (h : List S) (m' : Nat) (hm : h.length = m' + 1)
    (g : PolT (qRing K F.Z h) (QuotZT.qTestZ K F.Z h)) (d : Nat)
    (Ag ug : PolT (qRing K F.Z h) (QuotZT.qTestZ K F.Z h))
    (hsep : (polRing (qRing K F.Z h) (QuotZT.qTestZ K F.Z h)).add
        ((polRing (qRing K F.Z h) (QuotZT.qTestZ K F.Z h)).mul Ag (mk (qRing K F.Z h) (QuotZT.qTestZ K F.Z h) g.1))
        ((polRing (qRing K F.Z h) (QuotZT.qTestZ K F.Z h)).mul ug
          (mk (qRing K F.Z h) (QuotZT.qTestZ K F.Z h) (derivP (qRing K F.Z h) g.1)))
      = (polRing (qRing K F.Z h) (QuotZT.qTestZ K F.Z h)).one)
    (s : S)
    (L1 : CRing B1) (Z1 : ZTest L1) (φ1 : RHom K L1) (b : Nat → B1)
    (hb : ∀ k, ev L1 ((h ++ [K.one]).map φ1.f) (b k) = L1.zero)
    (hV : Unit L1 (det L1 h.length (colsF (fun k j => pw L1 (b k) j) h.length)))
    (L2 : CRing B2) (Z2 : ZTest L2) (φ2 : RHom L1 L2) (h10 : L2.one = L2.zero → False)
    (β : Nat → Nat → B2) (Q : Nat → Nat → List B2)
    (hc : ∀ k, k < h.length → ∀ j, j < d + 1 → Ext L2 (lin L2 (β k j) (Q k (j + 1))) (Q k j))
    (he : ∀ k, k < h.length → Ext L2 (Q k (d + 1)) [L2.one])
    (h0 : ∀ k, k < h.length → Ext L2 (Q k 0) ((g.1.map (sigH K F.Z L1 φ1 h (b k) (hb k)).f).map φ2.f))
    (hx : ∀ k k' j j', k < h.length → k' < h.length → j < d + 1 → j' < d + 1 → k ≠ k' →
      Unit L2 (L2.add (L2.add (β k j) (aSh L1 L2 φ1 φ2 s b k))
        (L2.neg (L2.add (β k' j') (aSh L1 L2 φ1 φ2 s b k'))))) :
    Nsh K F h g s = Gm K F.Z (firstN K (Nsh K F h g s).1 (dsum (d + 1) h.length)) ∧
    Exists fun A : PolT K F.Z => Exists fun u : PolT K F.Z =>
      (polRing K F.Z).add ((polRing K F.Z).mul A (Gm K F.Z (firstN K (Nsh K F h g s).1 (dsum (d + 1) h.length))))
        ((polRing K F.Z).mul u (mk K F.Z (derivP K (firstN K (Nsh K F h g s).1 (dsum (d + 1) h.length) ++ [K.one]))))
        = (polRing K F.Z).one := by
  -- unit derivatives of the blocks
  have hdk : ∀ k, k < h.length → ∀ j, j < d + 1 → Unit L2 (ev L2 (derivP L2 (Q k 0)) (β k j)) := fun k hk j hj => by
    have hr0 := ChainSep.root_zero L2 (β k) (Q k) (d + 1) (hc k hk) j hj
    rw [RootScale.ev_ext L2 (β k j) _ _ (h0 k hk), map_map'] at hr0
    rw [DerivEv.der_ext L2 (β k j) _ _ (h0 k hk), map_map']
    exact ShiftPoly.sep_map (qRing K F.Z h) (QuotZT.qTestZ K F.Z h) g.1 Ag ug hsep L2
      (compH φ2 (sigH K F.Z L1 φ1 h (b k) (hb k))) (β k j) hr0
  -- φ(N_s) is the product of the shifted chain heads
  have enp : (polMapH K F.Z L1 Z1 φ1).f (Nsh K F h g s) = prodT (polRing L1 Z1) h.length (fun k =>
      (polMapH (qRing K F.Z h) (QuotZT.qTestZ K F.Z h) L1 Z1 (sigH K F.Z L1 φ1 h (b k) (hb k))).f (gsh K F h g s)) :=
    NormPolSplit.norm_pol_split K F.Z L1 Z1 φ1 h b hb hV (gsh K F h g s)
  have hprod : Ext L2 ((Nsh K F h g s).1.map (compH φ2 φ1).f)
      (prodT (polRing L2 Z2) h.length (ShiftRoots.shP L2 Z2 (aSh L1 L2 φ1 φ2 s b) Q)).1 := by
    have em : (Nsh K F h g s).1.map (compH φ2 φ1).f = ((Nsh K F h g s).1.map φ1.f).map φ2.f :=
      (map_map' φ1.f φ2.f _).symm
    rw [em]
    refine ext_trans L2 _ _ _ (map_ext L1 L2 φ2 _ _ (ext_symm L1 _ _ (ext_mk L1 Z1 ((Nsh K F h g s).1.map φ1.f)))) ?_
    show Ext L2 (((polMapH K F.Z L1 Z1 φ1).f (Nsh K F h g s)).1.map φ2.f) _
    rw [enp]
    refine ext_trans L2 _ _ _ (ext_symm L2 _ _ (ext_mk L2 Z2 _)) ?_
    show Ext L2 ((polMapH L1 Z1 L2 Z2 φ2).f (prodT (polRing L1 Z1) h.length (fun k =>
      (polMapH (qRing K F.Z h) (QuotZT.qTestZ K F.Z h) L1 Z1 (sigH K F.Z L1 φ1 h (b k) (hb k))).f (gsh K F h g s)))).1 _
    rw [prodT_hom (polMapH L1 Z1 L2 Z2 φ2),
      prodT_congr (polRing L2 Z2) h.length _ (ShiftRoots.shP L2 Z2 (aSh L1 L2 φ1 φ2 s b) Q)
        (fun k hk => factor_eq K F h g s L1 Z1 φ1 b hb L2 Z2 φ2 Q k (h0 k hk))]
    exact ext_refl L2 _
  -- monic of degree D
  have hΨ := ShiftRoots.sr_monic L2 Z2 h.length d β Q (aSh L1 L2 φ1 φ2 s b) hc he
  have hNm : MonicD K (Nsh K F h g s).1 (dsum (d + 1) h.length) :=
    NormSepA.monic_refl K F L2 (compH φ2 φ1) h10 _ _ (monic_ext L2 _ _ _ (ext_symm L2 _ _ hprod) hΨ)
  have hs := monic_split K _ (Nsh K F h g s).1 hNm
  have hl := len_firstN K (dsum (d + 1) h.length) (Nsh K F h g s).1
  have hl' : (firstN K (Nsh K F h g s).1 (dsum (d + 1) h.length)).length = (d + dsum (d + 1) m') + 1 := by
    rw [hl, hm]
    exact Nat.succ_add d (dsum (d + 1) m')
  have hev : ∀ z, ev L2 ((firstN K (Nsh K F h g s).1 (dsum (d + 1) h.length) ++ [K.one]).map (compH φ2 φ1).f) z
      = ev L2 (prodT (polRing L2 Z2) h.length (ShiftRoots.shP L2 Z2 (aSh L1 L2 φ1 φ2 s b) Q)).1 z := fun z =>
    RootScale.ev_ext L2 z _ _ (ext_trans L2 _ _ _ (map_ext K L2 (compH φ2 φ1) _ _ (ext_symm K _ _ hs)) hprod)
  have hder : ∀ z, ev L2 (derivP L2 ((firstN K (Nsh K F h g s).1 (dsum (d + 1) h.length) ++ [K.one]).map
      (compH φ2 φ1).f)) z
      = ev L2 (derivP L2 (prodT (polRing L2 Z2) h.length (ShiftRoots.shP L2 Z2 (aSh L1 L2 φ1 φ2 s b) Q)).1) z :=
    fun z => DerivEv.der_ext L2 z _ _ (ext_trans L2 _ _ _ (map_ext K L2 (compH φ2 φ1) _ _ (ext_symm K _ _ hs)) hprod)
  refine ⟨(mk_val K F.Z (Nsh K F h g s)).symm.trans (mk_eq K F.Z _ _ hs), ?_⟩
  refine sep_of_roots K F (firstN K (Nsh K F h g s).1 (dsum (d + 1) h.length)) (d + dsum (d + 1) m') hl' L2
    (compH φ2 φ1) h10 (ShiftRoots.gam L2 β (aSh L1 L2 φ1 φ2 s b) d h.length) ?_ ?_ ?_
  · intro i hi
    rw [hl] at hi
    rw [hev]
    exact ShiftRoots.sr_root L2 Z2 h.length d β Q (aSh L1 L2 φ1 φ2 s b) hc i hi
  · rw [hl]
    exact ShiftRoots.sr_vand L2 h.length d β Q (aSh L1 L2 φ1 φ2 s b) hc hdk hx
  · intro i hi
    rw [hl] at hi
    rw [hder]
    exact ShiftRoots.sr_der L2 Z2 h.length d β Q (aSh L1 L2 φ1 φ2 s b) hc he hdk hx i hi

end TragerAbs

#print axioms TragerAbs.sep_of_roots
#print axioms TragerAbs.map_map'
#print axioms TragerAbs.prodT_hom
#print axioms TragerAbs.prodT_congr
#print axioms TragerAbs.aSh
#print axioms TragerAbs.gsh
#print axioms TragerAbs.Nsh
#print axioms TragerAbs.factor_eq
#print axioms TragerAbs.trager_abs
