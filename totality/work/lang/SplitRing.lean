/-
  lang/SplitRing — the universal splitting ring of a monic polynomial (LGL P2d-0, T4). For a ring S with a zero
  test and G = h ++ [1] of degree n = h.length, adjoin a root θ (S1 = S[y]/(G), lang/PolQuotZ, zero test
  lang/QuotZT), divide G by x − θ (lang/LinFacM: G = (x − θ) G1, G1 monic of degree n − 1) and repeat on G1 over
  S1. No factorisation is needed. The result (fuel n) is a ring B with a ring map φ : S → B, roots b_0, …, b_(n−1)
  and lists Q_0 = φ(G), Q_1, …, with
      Q_i = (x − b_i) Q_(i+1)   (coefficientwise, i < n).                                       (split_chain)
    Out, compH, idH, SR, map_lin, lin_congr, ext_addz, map_comp_ext, map_id_ext, split_q0, step0, split_chain
  Lean 4 core plus lang/QuotZT, lang/LinFacM, lang/QuotMap; proofs by hand (lib_ring), no axioms.
-/
import lang.QuotZT
import lang.LinFacM
import lang.QuotMap

namespace SplitRing

open DetChain
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_refl ext_symm ext_trans)
open Found.Mot58 (addR scal coef_add coef_scal add_congr scal_congr cons_congr)
open Found.Mot60 (ZTest)
open FactorRoot (coef_mapH map_ext)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta theta_root)
open LinFacM (lin qm Qt qt_eq qt_spec)

/-- the output: a ring with a map from S, roots and the chain of quotients. -/
structure Out {S : Type} (KS : CRing S) where
  T : Type
  L : CRing T
  Z : ZTest L
  φ : RHom KS L
  b : Nat → T
  Q : Nat → List T

/-- composition of ring maps. -/
def compH {A B C : Type} {KA : CRing A} {KB : CRing B} {KC : CRing C} (ψ : RHom KB KC) (φ : RHom KA KB) :
    RHom KA KC where
  f a := ψ.f (φ.f a)
  add a b := (congrArg ψ.f (φ.add a b)).trans (ψ.add _ _)
  mul a b := (congrArg ψ.f (φ.mul a b)).trans (ψ.mul _ _)
  neg a := (congrArg ψ.f (φ.neg a)).trans (ψ.neg _)
  zero := (congrArg ψ.f φ.zero).trans ψ.zero
  one := (congrArg ψ.f φ.one).trans ψ.one

/-- the identity ring map. -/
def idH {A : Type} (KA : CRing A) : RHom KA KA where
  f a := a
  add _ _ := rfl
  mul _ _ := rfl
  neg _ := rfl
  zero := rfl
  one := rfl

/-- **the splitting ring** with fuel n. -/
def SR : Nat → (S : Type) → (KS : CRing S) → ZTest KS → List S → Out KS
  | 0, S, KS, Z, h => ⟨S, KS, Z, idH KS, fun _ => KS.zero, fun _ => h ++ [KS.one]⟩
  | _ + 1, S, KS, Z, [] => ⟨S, KS, Z, idH KS, fun _ => KS.zero, fun _ => [KS.one]⟩
  | n + 1, _, KS, Z, h0 :: hs =>
    let r := SR n (QT KS Z (h0 :: hs)) (qRing KS Z (h0 :: hs)) (QuotZT.qTestZ KS Z (h0 :: hs))
      (qm (qRing KS Z (h0 :: hs)) (theta KS Z (h0 :: hs)) (hs.map (iota KS Z (h0 :: hs)).f))
    ⟨r.T, r.L, r.Z, compH r.φ (iota KS Z (h0 :: hs)),
      fun i => match i with
        | 0 => r.φ.f (theta KS Z (h0 :: hs))
        | i + 1 => r.b i,
      fun i => match i with
        | 0 => ((h0 :: hs) ++ [KS.one]).map (compH r.φ (iota KS Z (h0 :: hs))).f
        | i + 1 => r.Q i⟩

section lemmas
variable {A B : Type} (KA : CRing A) (KB : CRing B) (ψ : RHom KA KB)

/-- (x − r) q mapped is (x − ψ r)(ψ q). -/
theorem map_lin (r : A) (q : List A) : Ext KB ((lin KA r q).map ψ.f) (lin KB (ψ.f r) (q.map ψ.f)) := fun i => by
  rw [coef_mapH KA KB ψ]
  show ψ.f (coef KA (addR KA (KA.zero :: q) (scal KA (KA.neg r) q)) i)
    = coef KB (addR KB (KB.zero :: q.map ψ.f) (scal KB (KB.neg (ψ.f r)) (q.map ψ.f))) i
  rw [coef_add, coef_add, coef_scal, coef_scal, ψ.add, ψ.mul, ψ.neg, coef_mapH KA KB ψ q i]
  cases i with
  | zero =>
    show KB.add (ψ.f KA.zero) _ = KB.add KB.zero _
    rw [ψ.zero]
  | succ j =>
    show KB.add (ψ.f (coef KA q j)) _ = KB.add (coef KB (q.map ψ.f) j) _
    rw [coef_mapH KA KB ψ q j]

theorem lin_congr (r : A) (p q : List A) (h : Ext KA p q) : Ext KA (lin KA r p) (lin KA r q) :=
  add_congr KA _ _ _ _ (cons_congr KA _ _ _ _ rfl h) (scal_congr KA _ _ _ _ rfl h)

/-- adding a zero constant changes nothing. -/
theorem ext_addz (p : List A) (c : A) (hc : c = KA.zero) : Ext KA (addR KA p [c]) p := fun i => by
  rw [coef_add]
  cases i with
  | zero =>
    show KA.add (coef KA p 0) c = coef KA p 0
    rw [hc, KA.add_comm, KA.zero_add]
  | succ j =>
    show KA.add (coef KA p (j + 1)) KA.zero = coef KA p (j + 1)
    rw [KA.add_comm, KA.zero_add]

theorem map_comp_ext {C : Type} (KC : CRing C) (ρ : RHom KB KC) (l : List A) :
    Ext KC ((l.map ψ.f).map ρ.f) (l.map (compH ρ ψ).f) := fun i => by
  rw [coef_mapH KB KC ρ, coef_mapH KA KB ψ, coef_mapH KA KC (compH ρ ψ)]
  rfl
end lemmas

theorem map_id_ext {A : Type} (KA : CRing A) (l : List A) : Ext KA (l.map (idH KA).f) l := fun i => by
  rw [coef_mapH KA KA (idH KA)]
  rfl

/-- **Q_0 = φ(G).** -/
theorem split_q0 : ∀ (n : Nat) (S : Type) (KS : CRing S) (Z : ZTest KS) (h : List S),
    Ext (SR n S KS Z h).L ((SR n S KS Z h).Q 0) ((h ++ [KS.one]).map (SR n S KS Z h).φ.f)
  | 0, _, KS, _, _ => ext_symm KS _ _ (map_id_ext KS _)
  | _ + 1, _, KS, _, [] => ext_symm KS _ _ (map_id_ext KS _)
  | _ + 1, _, _, _, _ :: _ => ext_refl _ _

/-- the first link of the chain, in general form. -/
theorem step0 {S S1 T : Type} (KS : CRing S) (K1 : CRing S1) (L : CRing T) (ι : RHom KS K1) (ρ : RHom K1 L)
    (θ : S1) (h0 : S) (hs : List S) (Q0 : List T)
    (hG : ev K1 (ι.f h0 :: (hs.map ι.f ++ [K1.one])) θ = K1.zero)
    (eG : ((h0 :: hs) ++ [KS.one]).map ι.f = ι.f h0 :: (hs.map ι.f ++ [K1.one]))
    (q0 : Ext L Q0 ((qm K1 θ (hs.map ι.f) ++ [K1.one]).map ρ.f)) :
    Ext L (lin L (ρ.f θ) Q0) (((h0 :: hs) ++ [KS.one]).map (compH ρ ι).f) := by
  have hq : Ext K1 (lin K1 θ (Qt K1 θ (hs.map ι.f))) (ι.f h0 :: (hs.map ι.f ++ [K1.one])) :=
    ext_trans _ _ _ _ (ext_symm _ _ _ (ext_addz K1 _ _ hG)) (qt_spec K1 θ (hs.map ι.f) (ι.f h0))
  have eQ : (Qt K1 θ (hs.map ι.f)).map ρ.f = (qm K1 θ (hs.map ι.f) ++ [K1.one]).map ρ.f :=
    congrArg (List.map ρ.f) (qt_eq K1 θ (hs.map ι.f))
  have E2 : Ext L (lin L (ρ.f θ) ((qm K1 θ (hs.map ι.f) ++ [K1.one]).map ρ.f))
      ((lin K1 θ (Qt K1 θ (hs.map ι.f))).map ρ.f) := by
    rw [← eQ]
    exact ext_symm _ _ _ (map_lin K1 L ρ θ (Qt K1 θ (hs.map ι.f)))
  have E4 : Ext L ((ι.f h0 :: (hs.map ι.f ++ [K1.one])).map ρ.f) (((h0 :: hs) ++ [KS.one]).map (compH ρ ι).f) := by
    rw [← eG]
    exact map_comp_ext KS K1 ι L ρ _
  exact ext_trans _ _ _ _ (lin_congr L (ρ.f θ) _ _ q0)
    (ext_trans _ _ _ _ E2 (ext_trans _ _ _ _ (map_ext K1 L ρ _ _ hq) E4))

/-- **the chain**: Q_i = (x − b_i) Q_(i+1) for i < n (n ≤ deg G). -/
theorem split_chain : ∀ (n : Nat) (S : Type) (KS : CRing S) (Z : ZTest KS) (h : List S), n ≤ h.length →
    ∀ i, i < n → Ext (SR n S KS Z h).L
      (lin (SR n S KS Z h).L ((SR n S KS Z h).b i) ((SR n S KS Z h).Q (i + 1))) ((SR n S KS Z h).Q i)
  | 0, _, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, _, _, _, [], hn, _, _ => absurd hn (Nat.not_succ_le_zero _)
  | n + 1, S, KS, Z, h0 :: hs, hn, i, hi => by
    have hlen : n ≤ (qm (qRing KS Z (h0 :: hs)) (theta KS Z (h0 :: hs)) (hs.map (iota KS Z (h0 :: hs)).f)).length :=
      Nat.le_trans (Nat.le_of_succ_le_succ hn)
        (Nat.le_of_eq ((DetN.len_map' _ hs).symm.trans (LinFacM.len_qm _ _ _).symm))
    cases i with
    | succ j =>
      exact split_chain n (QT KS Z (h0 :: hs)) (qRing KS Z (h0 :: hs)) (QuotZT.qTestZ KS Z (h0 :: hs))
        (qm (qRing KS Z (h0 :: hs)) (theta KS Z (h0 :: hs)) (hs.map (iota KS Z (h0 :: hs)).f)) hlen j
        (Nat.lt_of_succ_lt_succ hi)
    | zero =>
      have hG : ev (qRing KS Z (h0 :: hs)) ((iota KS Z (h0 :: hs)).f h0 ::
          (hs.map (iota KS Z (h0 :: hs)).f ++ [(qRing KS Z (h0 :: hs)).one])) (theta KS Z (h0 :: hs))
          = (qRing KS Z (h0 :: hs)).zero := by
        have e := theta_root KS Z (h0 :: hs)
        rw [QuotMap.map_G KS (qRing KS Z (h0 :: hs)) (iota KS Z (h0 :: hs)) (h0 :: hs)] at e
        exact e
      exact step0 KS (qRing KS Z (h0 :: hs)) _ (iota KS Z (h0 :: hs)) _ (theta KS Z (h0 :: hs)) h0 hs _ hG
        (QuotMap.map_G KS (qRing KS Z (h0 :: hs)) (iota KS Z (h0 :: hs)) (h0 :: hs))
        (split_q0 n (QT KS Z (h0 :: hs)) (qRing KS Z (h0 :: hs)) (QuotZT.qTestZ KS Z (h0 :: hs))
          (qm (qRing KS Z (h0 :: hs)) (theta KS Z (h0 :: hs)) (hs.map (iota KS Z (h0 :: hs)).f)))

end SplitRing

#print axioms SplitRing.compH
#print axioms SplitRing.idH
#print axioms SplitRing.SR
#print axioms SplitRing.map_lin
#print axioms SplitRing.lin_congr
#print axioms SplitRing.ext_addz
#print axioms SplitRing.map_comp_ext
#print axioms SplitRing.map_id_ext
#print axioms SplitRing.split_q0
#print axioms SplitRing.step0
#print axioms SplitRing.split_chain
