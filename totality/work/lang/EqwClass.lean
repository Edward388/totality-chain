/-
  lang/EqwClass — congruences modulo (G, m) give identities in the layer ℤ[y]/(G) (LGL P2d-0, T4, Tr23f-3g, K7c,
  MG9c-8d1), the converse of lang/ClassEqW.class_eqw. For G = g ++ [1] and M > 0:
      EqW G M x []  ⇒  x̄ = ι(M) ȳ                                                              (eqw_class)
      EqW G M a b   ⇒  ā = b̄ + ι(M) ȳ                                                          (eqw_sub)
  The quotient y is computed, not chosen: from x − G u ≡ 0 coefficientwise modulo M, y is the coefficientwise
  division of x − G u by M (lib/RatBase.divI). So the layer root sequence of lang/RootSeqLayer (stated as EqW
  congruences) can be read back as ring identities, the input of lang/HqMap.rel_transfer and lang/ConjSeq.
    coef_map, eqw_class, eqw_sub
  Lean 4 core plus lang/LayerDiv; proofs by hand (lib_ring), no axioms.
-/
import lang.LayerDiv
import lib.RingTac

namespace EqwClass

open DetChain LibRing
open LibInt (intR i_mul_comm)
open LibRat (absN absM divI divI_mul)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR negR scal mulR coef_add coef_neg coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_val mk_eq ext_mk)
open HenselDeg (mk_add mk_mul mk_scal)
open PolQuotZ (QT qRing qred qred_eq)
open AdjRootZ (iota qred_mul)
open LocDich (intZT)
open NumField (cf addZ negZ mulZ)

theorem coef_map (f : Int → Int) (hf : f 0 = 0) : ∀ (l : List Int) (i : Nat), coef intR (l.map f) i = f (coef intR l i)
  | [], _ => hf.symm
  | _ :: _, 0 => rfl
  | _ :: l, j + 1 => coef_map f hf l j

/-- **a congruence x ≡ 0 modulo (G, M) is an identity x̄ = ι(M) ȳ in ℤ[y]/(G).** -/
theorem eqw_class (g x : List Int) (M : Nat) (hM : 0 < M)
    (h : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) x []) :
    Exists fun y : PolT intR intZT => qred intR intZT g (mk intR intZT x)
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat M)) (qred intR intZT g y) := by
  obtain ⟨u, hu⟩ := h
  have hdv : ∀ i, M ∣ absN (coef intR (addR intR x (negR intR (mulR intR (g ++ [intR.one]) u))) i) := by
    intro i
    obtain ⟨k, hk⟩ := hu i
    rw [show negZ ([] : List Int) = [] from rfl, ClassEqW.addZ_nil, KronMap.cf_eq, KronMap.cf_eq, KronMap.mulZ_eq] at hk
    have e : coef intR (addR intR x (negR intR (mulR intR (g ++ [intR.one]) u))) i = k * Int.ofNat M := by
      rw [coef_add, coef_neg]
      exact hk.trans (i_mul_comm _ _)
    rw [e, absM]
    exact ⟨absN k, Nat.mul_comm _ _⟩
  refine ⟨mk intR intZT ((addR intR x (negR intR (mulR intR (g ++ [intR.one]) u))).map (fun c => divI c M)), ?_⟩
  have hx : mk intR intZT x = (polRing intR intZT).add
      ((polRing intR intZT).mul (mk intR intZT u) (mk intR intZT (g ++ [intR.one])))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat M])
        (mk intR intZT ((addR intR x (negR intR (mulR intR (g ++ [intR.one]) u))).map (fun c => divI c M)))) := by
    rw [← mk_scal, ← mk_mul, ← mk_add]
    apply mk_eq
    intro i
    have e3 : coef intR ((addR intR x (negR intR (mulR intR (g ++ [intR.one]) u))).map (fun c => divI c M)) i
        = divI (coef intR (addR intR x (negR intR (mulR intR (g ++ [intR.one]) u))) i) M :=
      coef_map (fun c => divI c M) rfl _ i
    rw [coef_add, coef_scal, e3, Found.Mot59.mul_comm' intR u (g ++ [intR.one]) i]
    have e1 := divI_mul (coef intR (addR intR x (negR intR (mulR intR (g ++ [intR.one]) u))) i) M hM (hdv i)
    have e2 : intR.mul (Int.ofNat M) (divI (coef intR (addR intR x (negR intR (mulR intR (g ++ [intR.one]) u))) i) M)
        = coef intR (addR intR x (negR intR (mulR intR (g ++ [intR.one]) u))) i :=
      (i_mul_comm _ _).trans e1.symm
    rw [e2, coef_add, coef_neg]
    lib_ring
  have hc := qred_eq intR intZT g _ _ (PolQuot.cg_symm _ _ _ _ (PolQuot.cg_of_spec _ _ _ _ _ hx))
  rw [hc, qred_mul]
  all_goals rfl

/-- **a congruence a ≡ b modulo (G, M) is an identity ā = b̄ + ι(M) ȳ in ℤ[y]/(G).** -/
theorem eqw_sub (g a b : List Int) (M : Nat) (hM : 0 < M)
    (h : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) a b) :
    Exists fun y : PolT intR intZT => qred intR intZT g (mk intR intZT a)
      = (qRing intR intZT g).add (qred intR intZT g (mk intR intZT b))
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat M)) (qred intR intZT g y)) := by
  obtain ⟨u, hu⟩ := h
  have h' : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) (addZ a (negZ b)) [] := by
    refine ⟨u, fun i => ?_⟩
    rw [show negZ ([] : List Int) = [] from rfl, ClassEqW.addZ_nil]
    exact hu i
  obtain ⟨y, hy⟩ := eqw_class g (addZ a (negZ b)) M hM h'
  refine ⟨y, ?_⟩
  rw [RootSeqLayer.qred_sub] at hy
  have e : qred intR intZT g (mk intR intZT a) = (qRing intR intZT g).add (qred intR intZT g (mk intR intZT b))
      (sub (qRing intR intZT g) (qred intR intZT g (mk intR intZT a)) (qred intR intZT g (mk intR intZT b))) := by
    lib_ring
  rw [hy] at e
  exact e

end EqwClass

#print axioms EqwClass.coef_map
#print axioms EqwClass.eqw_class
#print axioms EqwClass.eqw_sub
