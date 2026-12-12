/-
  lang/QuotHom — ring maps out of K[y]/(G) and out of fields (LGL P2d-0, T4, Tr21b: toward the primitive element).
  With θ = y mod G and ι : K → K[y]/(G):
      a = Σ ι(a_i) θ^i  (as ev of the representative)                                             (q_repr)
      two ring maps agreeing on ι(K) and on θ are equal                                           (hom_ext)
      a ring map whose image contains ι(K) and θ is onto                                          (surj_of_gen)
      a ring map from a field to a ring with 1 ≠ 0 is injective                                   (inj_of_field)
    map_congr', q_repr, hom_ext, surj_of_gen, inj_of_field
  Lean 4 core plus lang/QuotEval, lang/SplitField and lang/KronUniq; proofs by hand (lib_ring), no axioms.
-/
import lang.QuotEval
import lang.SplitField
import lang.KronUniq

namespace QuotHom

open DetChain
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT mk polRing mk_val)
open ResEuclid (FieldT)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota theta)

theorem map_congr' {A B : Type} (f g : A → B) (h : ∀ a, f a = g a) : ∀ l : List A, l.map f = l.map g
  | [] => rfl
  | a :: l => by
    show f a :: l.map f = g a :: l.map g
    rw [h a, map_congr' f g h l]

section
variable {S : Type} (K : CRing S) (Z : ZTest K) (h : List S)

/-- **every class is a polynomial in θ over ι(K).** -/
theorem q_repr (a : QT K Z h) : a = ev (qRing K Z h) (a.1.1.map (iota K Z h).f) (theta K Z h) :=
  ((PolQuotZ.cg_val K Z h a a.1 (PolQuot.cg_refl _ _ a.1)).symm.trans
    (congrArg (qred K Z h) (mk_val K Z a.1).symm)).trans (AdjRootZ.ev_class K Z h a.1.1).symm

/-- **ring maps out of K[y]/(G) are determined by K and θ.** -/
theorem hom_ext {B : Type} (L : CRing B) (σ τ : RHom (qRing K Z h) L)
    (hK : ∀ c, σ.f ((iota K Z h).f c) = τ.f ((iota K Z h).f c)) (hθ : σ.f (theta K Z h) = τ.f (theta K Z h))
    (a : QT K Z h) : σ.f a = τ.f a := by
  have e := q_repr K Z h a
  have hs := KronUniq.ev_map (qRing K Z h) L σ.f σ.add σ.mul σ.zero (a.1.1.map (iota K Z h).f) (theta K Z h)
  have ht := KronUniq.ev_map (qRing K Z h) L τ.f τ.add τ.mul τ.zero (a.1.1.map (iota K Z h).f) (theta K Z h)
  rw [SplitField.map_map', hθ] at hs
  rw [SplitField.map_map'] at ht
  rw [map_congr' _ _ hK] at hs
  rw [e, ← hs, ← ht]

/-- **a ring map whose image contains ι(K) and θ is onto.** -/
theorem surj_of_gen {A : Type} (M : CRing A) (ψ : RHom M (qRing K Z h))
    (hK : ∀ c, Exists fun m : A => ψ.f m = (iota K Z h).f c) (hθ : Exists fun m : A => ψ.f m = theta K Z h) :
    ∀ a : QT K Z h, Exists fun m : A => ψ.f m = a := by
  have hev : ∀ p : List S, Exists fun m : A => ψ.f m = ev (qRing K Z h) (p.map (iota K Z h).f) (theta K Z h) := by
    intro p
    induction p with
    | nil => exact ⟨M.zero, ψ.zero⟩
    | cons c p ih =>
      obtain ⟨mc, hc⟩ := hK c
      obtain ⟨mt, ht⟩ := hθ
      obtain ⟨mp, hp⟩ := ih
      refine ⟨M.add mc (M.mul mt mp), ?_⟩
      show ψ.f (M.add mc (M.mul mt mp)) = (qRing K Z h).add ((iota K Z h).f c)
        ((qRing K Z h).mul (theta K Z h) (ev (qRing K Z h) (p.map (iota K Z h).f) (theta K Z h)))
      rw [ψ.add, ψ.mul, hc, ht, hp]
  intro a
  obtain ⟨m, hm⟩ := hev a.1.1
  exact ⟨m, hm.trans (q_repr K Z h a).symm⟩

end

/-- **a ring map out of a field is injective.** -/
theorem inj_of_field {A B : Type} (M : CRing A) (FM : FieldT M) (L : CRing B) (h10 : L.one = L.zero → False)
    (ψ : RHom M L) (x y : A) (hxy : ψ.f x = ψ.f y) : x = y := by
  cases hz : FM.Z.isZ (M.add x (M.neg y)) with
  | true =>
    have e := FM.Z.sound _ hz
    have e2 : x = M.add (M.add x (M.neg y)) y := by lib_ring
    rw [e2, e]
    lib_ring
  | false =>
    exfalso
    have e := congrArg ψ.f (FM.inv_mul _ hz)
    rw [ψ.mul, ψ.add, ψ.neg, hxy, ψ.one] at e
    apply h10
    rw [← e]
    lib_ring

end QuotHom

#print axioms QuotHom.map_congr'
#print axioms QuotHom.q_repr
#print axioms QuotHom.hom_ext
#print axioms QuotHom.surj_of_gen
#print axioms QuotHom.inj_of_field
