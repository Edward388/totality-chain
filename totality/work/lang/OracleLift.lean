/-
  lang/OracleLift — the factor oracle passes to a simple extension (LGL P2d-0, T4, Tr19d). For a field K with a
  zero test, FacOr K says that every separable monic list of degree ≥ 1 has an irreducible monic factor of degree
  ≥ 1. For G = (h0 :: hs) ++ [1] separable and irreducible over K and K0 = K[y]/(G) (lang/QuotField):
      1 ≠ 0 in K0,  K0 has no zero divisors,  K0 has long lists of distinct nonzero elements,  (k0_nontriv, k0_nozd,
                                                                                                  k0_list)
      FacOr K  ⇒  FacOr K0.                                                                        (fac_lift)
    FacOr, k0_nontriv, field_nozd, mem_map', len_mapL, dist_map, k0_list, fac_lift
  Lean 4 core plus lang/TragerFac, lang/DerivCoef and lang/NormSepA; proofs by hand (lib_ring), no axioms.
-/
import lang.TragerFac
import lang.DerivCoef

namespace OracleLift

open DetChain
open LibPoly (Dist)
open Found.Mot55 (RHom)
open Found.Mot57 (Ext ext_symm)
open Found.Mot58 (addR mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open PolQuotZ (qRing)
open ResEuclid (FieldT)
open HenselPoly (derivP)
open HenselDeg (mk_add mk_mul)
open MonicD (MonicD monic_ext)
open QuotEval (sigH)
open SplitRing (SR)

/-- **the factor oracle**: every separable monic list of degree ≥ 1 has an irreducible monic factor. -/
def FacOr {S : Type} (K : CRing S) (F : FieldT K) : Prop :=
  ∀ (l : List S) (e : Nat), MonicD K l (e + 1) → ∀ A u : List S,
    Ext K (addR K (mulR K A l) (mulR K u (derivP K l))) [K.one] →
    Exists fun H : PolT K F.Z => Exists fun e' : Nat =>
      MonicD K H.1 (e' + 1) ∧ LibIrrDomain.Irr (polRing K F.Z) H ∧ LibIrrDomain.Dvd' (polRing K F.Z) H (mk K F.Z l)

/-- **1 ≠ 0 in K0.** -/
theorem k0_nontriv {S : Type} (K : CRing S) (Z : ZTest K) (h10 : K.one = K.zero → False) (h0 : S) (hs : List S) :
    (qRing K Z (h0 :: hs)).one = (qRing K Z (h0 :: hs)).zero → False := fun h1 => by
  have σ := sigH K Z (SR (h0 :: hs).length S K Z (h0 :: hs)).L (SR (h0 :: hs).length S K Z (h0 :: hs)).φ
    (h0 :: hs) (NormSplit.rootsS S K Z h0 hs 0) (NormSplit.roots_root S K Z h0 hs 0)
  exact NormDown.nd_nontriv K _ _ (NormDown.ndSR (h0 :: hs).length S K Z (h0 :: hs) (Nat.le_refl _)) h10
    (σ.one.symm.trans ((congrArg σ.f h1).trans σ.zero))

/-- **a field has no zero divisors.** -/
theorem field_nozd {T : Type} (L : CRing T) (FL : FieldT L) : NoZD L := fun a b hab => by
  cases ha : FL.Z.isZ a with
  | true => exact Or.inl (FL.Z.sound a ha)
  | false =>
    refine Or.inr ?_
    have e : b = L.mul (L.mul (FL.inv a) a) b := by rw [FL.inv_mul a ha, L.one_mul]
    rw [e, L.mul_assoc, hab]
    lib_ring

theorem mem_map' {A B : Type} (f : A → B) (b : B) : ∀ l : List A, b ∈ l.map f → Exists fun x => x ∈ l ∧ f x = b
  | [], h => nomatch h
  | a :: l, h => by
    have h2 : b ∈ f a :: l.map f := h
    cases h2 with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨x, hx, e⟩ := mem_map' f b l h'
      exact ⟨x, List.Mem.tail _ hx, e⟩

theorem len_mapL {A B : Type} (f : A → B) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_mapL f l)

/-- an injective map keeps a list distinct. -/
theorem dist_map {A B : Type} (f : A → B) (hf : ∀ x y, f x = f y → x = y) : ∀ l : List A, Dist l → Dist (l.map f)
  | [], _ => True.intro
  | a :: l, hd => by
    have hd' : (∀ b, b ∈ l → b ≠ a) ∧ Dist l := hd
    show (∀ b, b ∈ l.map f → b ≠ f a) ∧ Dist (l.map f)
    refine ⟨fun b hb e => ?_, dist_map f hf l hd'.2⟩
    obtain ⟨x, hx, ex⟩ := mem_map' f b l hb
    exact hd'.1 x hx (hf x a (ex.trans e))

/-- **long lists of distinct nonzero elements of K0, from those of K.** -/
theorem k0_list {S : Type} (K : CRing S) (F : FieldT K) (h10 : K.one = K.zero → False) (h0 : S) (hs : List S)
    (hlist : ∀ M : Nat, Exists fun l : List S => Dist l ∧ M < l.length ∧ ∀ x, x ∈ l → F.Z.isZ x = false) :
    ∀ M : Nat, Exists fun l : List (PolQuotZ.QT K F.Z (h0 :: hs)) => Dist l ∧ M < l.length ∧
      ∀ x, x ∈ l → (QuotZT.qTestZ K F.Z (h0 :: hs)).isZ x = false := fun M => by
  obtain ⟨l, hd, hM, hz⟩ := hlist M
  have hinj : ∀ x y, (AdjRootZ.iota K F.Z (h0 :: hs)).f x = (AdjRootZ.iota K F.Z (h0 :: hs)).f y → x = y :=
    NormSepA.phi_inj K F _ (AdjRootZ.iota K F.Z (h0 :: hs)) (k0_nontriv K F.Z h10 h0 hs)
  refine ⟨l.map (AdjRootZ.iota K F.Z (h0 :: hs)).f, dist_map _ hinj l hd, ?_, fun y hy => ?_⟩
  · rw [len_mapL]
    exact hM
  · obtain ⟨x, hx, ex⟩ := mem_map' _ y l hy
    cases hb : (QuotZT.qTestZ K F.Z (h0 :: hs)).isZ y with
    | false => rfl
    | true =>
      have e0 := (QuotZT.qTestZ K F.Z (h0 :: hs)).sound y hb
      rw [← ex, ← (AdjRootZ.iota K F.Z (h0 :: hs)).zero] at e0
      have e1 := hinj _ _ e0
      have e2 := hz x hx
      rw [e1, F.Z.zero] at e2
      exact Bool.noConfusion e2

/-- **the factor oracle passes from K to K0 = K[y]/(G).** -/
theorem fac_lift {S : Type} (K : CRing S) (F : FieldT K) (hK : NoZD K) (h10 : K.one = K.zero → False)
    (h0 : S) (hs : List S) (aG cG : List S)
    (hB : Ext K (addR K (mulR K aG ((h0 :: hs) ++ [K.one])) (mulR K cG (derivP K ((h0 :: hs) ++ [K.one]))))
      [K.one])
    (hI : ResField.Irr K F (h0 :: hs))
    (hlist : ∀ M : Nat, Exists fun l : List S => Dist l ∧ M < l.length ∧ ∀ x, x ∈ l → F.Z.isZ x = false)
    (hfac : FacOr K F) :
    FacOr (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) := by
  intro l e hl A u hAu
  have hsep : (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).add
      ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul
        (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) A)
        (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))
          (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) l).1))
      ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul
        (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) u)
        (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))
          (derivP (qRing K F.Z (h0 :: hs)) (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) l).1)))
      = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).one := by
    rw [mk_val, DerivCoef.mk_deriv, ← mk_mul, ← mk_mul, ← mk_add]
    exact mk_eq _ _ _ _ hAu
  exact TragerFac.trager_fac K F hK h10 h0 hs aG cG hB hI hlist hfac
    (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) l) e
    (monic_ext _ _ _ _ (ext_symm _ _ _ (ext_mk _ _ l)) hl) _ _ hsep

end OracleLift

#print axioms OracleLift.FacOr
#print axioms OracleLift.k0_nontriv
#print axioms OracleLift.field_nozd
#print axioms OracleLift.mem_map'
#print axioms OracleLift.len_mapL
#print axioms OracleLift.dist_map
#print axioms OracleLift.k0_list
#print axioms OracleLift.fac_lift
