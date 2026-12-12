/-
  lang/SepIrr — an irreducible polynomial with a nonzero top derivative coefficient is separable (LGL P2d-0, T4,
  Tr19c). Over a field K with a zero test, for G = (h0 :: hs) ++ [1] (monic of degree n = |hs| + 1):
      coef (G′) i = 0 for i ≥ n,                                                               (der_top_zero)
  and if G is irreducible (lib/IrrDomain) and the coefficient of G′ at n − 1 is nonzero (n · 1 ≠ 0, e.g.
  characteristic 0), then G is separable:
      ∃ a c, a G + c G′ = 1 coefficientwise;                                                    (sep_of_irr)
  G ∣ G′ is impossible by comparing the top coefficients (lang/NormCoprime.top_mul). Also the two forms of
  irreducibility agree:  LibIrrDomain.Irr (G) ⇒ ResField.Irr (G).                               (irr_res)
    der_top_zero, len_app1, monicG, sep_of_irr, irr_res
  Lean 4 core plus lang/MonicNorm and lang/ShiftPoly; proofs by hand (lib_ring), no axioms.
-/
import lang.MonicNorm
import lang.ShiftPoly
import lang.ResField

namespace SepIrr

open DetChain
open LibPoly (addP)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (addR mulR coef_add mul_congr_l mul_congr_r)
open Found.Mot60 (PolT mk polRing mk_val ext_mk)
open ResEuclid (FieldT topNZ topNZ_none topNZ_some)
open HenselPoly (derivP)
open MonicD (MonicD)

variable {R : Type} (K : CRing R)

/-- **the coefficients of (c :: q)′ vanish from index |q| on.** -/
theorem der_top_zero : ∀ (q : List R) (c : R) (i : Nat), q.length ≤ i → coef K (derivP K (c :: q)) i = K.zero
  | [], _, i, _ => by
    show coef K (addP K [] [K.zero]) i = K.zero
    match i with
    | 0 => rfl
    | _ + 1 => rfl
  | c' :: q, _, i, hi => by
    show coef K (addP K (c' :: q) (K.zero :: derivP K (c' :: q))) i = K.zero
    rw [SplitLast.addP_eq, coef_add, PolQuot.coef_len K (c' :: q) i hi]
    match i, hi with
    | 0, h => exact absurd h (Nat.not_succ_le_zero _)
    | j + 1, h =>
      show K.add K.zero (coef K (derivP K (c' :: q)) j) = K.zero
      rw [der_top_zero q c' j (Nat.le_of_succ_le_succ h)]
      lib_ring

theorem len_app1 (c : R) : ∀ l : List R, (l ++ [c]).length = l.length + 1
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_app1 c l)

theorem monicG (h0 : R) (hs : List R) : MonicD K ((h0 :: hs) ++ [K.one]) (hs.length + 1) :=
  ⟨NormCoprime.coef_app_len K K.one (h0 :: hs), NormCoprime.coef_app_gt K K.one (h0 :: hs)⟩

/-- **irreducible with a nonzero top derivative coefficient ⇒ separable.** -/
theorem sep_of_irr (F : FieldT K) (h0 : R) (hs : List R)
    (hirr : LibIrrDomain.Irr (polRing K F.Z) (mk K F.Z ((h0 :: hs) ++ [K.one])))
    (htop : F.Z.isZ (coef K (derivP K ((h0 :: hs) ++ [K.one])) hs.length) = false) :
    Exists fun a : List R => Exists fun c : List R =>
      Ext K (addR K (mulR K a ((h0 :: hs) ++ [K.one])) (mulR K c (derivP K ((h0 :: hs) ++ [K.one])))) [K.one] := by
  have hz : ∀ i, hs.length + 1 ≤ i → coef K (derivP K ((h0 :: hs) ++ [K.one])) i = K.zero := fun i hi =>
    der_top_zero K (hs ++ [K.one]) h0 i (by
      show (hs ++ [K.one]).length ≤ i
      rw [len_app1]
      exact hi)
  cases LibIrrDomain.irr_split_pol K F ((h0 :: hs) ++ [K.one]).length (derivP K ((h0 :: hs) ++ [K.one]))
      ((h0 :: hs) ++ [K.one]) (Nat.le_refl _) hirr with
  | inr hb =>
    obtain ⟨x, y, hxy⟩ := hb
    refine ⟨y.1, x.1, ShiftPoly.bez_ext K F.Z _ y x ?_⟩
    rw [← hxy]
    lib_ring
  | inl hd =>
    apply False.elim
    obtain ⟨s, hs'⟩ := hd
    -- coefficients of G′ through G s
    have ec : ∀ i, coef K (derivP K ((h0 :: hs) ++ [K.one])) i
        = coef K (mulR K ((h0 :: hs) ++ [K.one]) s.1) i := fun i =>
      ((ext_mk K F.Z _ i).symm.trans (congrArg (fun P : PolT K F.Z => coef K P.1 i) hs')).trans
        ((ext_mk K F.Z (mulR K (mk K F.Z ((h0 :: hs) ++ [K.one])).1 s.1) i).trans
          (mul_congr_l K s.1 _ _ (ext_mk K F.Z ((h0 :: hs) ++ [K.one])) i))
    cases ht : topNZ K F s.1 with
    | none =>
      have e0 : coef K (derivP K ((h0 :: hs) ++ [K.one])) hs.length = K.zero :=
        (ec hs.length).trans ((mul_congr_r K _ _ (topNZ_none K F s.1 ht) _ hs.length).trans
          ((Found.Mot59.mul_comm' K _ [] hs.length).trans
            (Found.Mot58.mul_zero_l K _ [] (fun _ => rfl) hs.length)))
      rw [e0, F.Z.zero] at htop
      exact Bool.noConfusion htop
    | some bc =>
      have ts := topNZ_some K F s.1 bc ht
      have htm := NormCoprime.top_mul K (bc.1 ++ [bc.2]) bc.1.length (NormCoprime.coef_app_gt K bc.2 bc.1)
        (hs.length + 1) _ (monicG K h0 hs)
      rw [NormCoprime.coef_app_len] at htm
      have e1 : bc.2 = K.zero := by
        rw [← htm, ← mul_congr_r K _ _ ts.2.1 _ (hs.length + 1 + bc.1.length), ← ec]
        exact hz _ (Nat.le_add_right _ _)
      have h2 := ts.1
      rw [e1, F.Z.zero] at h2
      exact Bool.noConfusion h2

/-- **the two forms of irreducibility.** -/
theorem irr_res (F : FieldT K) (h : List R) (hirr : LibIrrDomain.Irr (polRing K F.Z) (mk K F.Z (h ++ [K.one]))) :
    ResField.Irr K F h := fun e s hes => hirr e s hes.symm

end SepIrr

#print axioms SepIrr.der_top_zero
#print axioms SepIrr.len_app1
#print axioms SepIrr.monicG
#print axioms SepIrr.sep_of_irr
#print axioms SepIrr.irr_res
