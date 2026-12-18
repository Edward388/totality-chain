/-
  lang/DedApprox — Dedekind's layer condition survives a change of the layer polynomial modulo ℓ² (LGL P2d-0, T4,
  K7c, MG9d-3c-3h: the step from a local generator β to a global approximation θ). Let ℓ = j + 2 and φ = p ++ [1].
  Division by the monic φ is ℤ-linear on remainders: if F′ = F + ℓ D in ℤ[y], then
      rem(F′) = rem(F) + ℓ rem(D)          coefficientwise                                    (rem_shift)
  since both sides have fewer than deg φ coefficients and differ by a multiple of φ (lang/PolQuotZ.uniq). Hence the
  remainder test of lang/LayerM sees no difference: if every coefficient of rem(F′) is ≡ 0 (mod ℓ) so is every
  coefficient of rem(F) (allT_shift). So if G = φ^(e′+1) + ℓ F satisfies the layer hypotheses (ConjBothU.LayH)
  with F short, and G′ = G + ℓ² D (with F + ℓ D short for G′), then G′ = φ^(e′+1) + ℓ (F + ℓ D) satisfies them as well
  (ded_approx).
    len_scal, len_addR, solve_r, rem_mk, rem_short, rem_shift, coef_of_allT, allT_shift, ded_approx
  Lean 4 core plus lang/ConjBothU, lang/LayerU, lang/FpPoly; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.ConjBothU
import lang.LayerU
import lang.FpPoly
import lib.RingTac
import lib.IntRing

namespace DedApprox

open DetChain LibRing
open LibInt (intR)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (addR negR scal mulR coef_add coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk mk_val)
open HenselDeg (mk_add mk_mul mk_scal)
open PolQuotZ (QT qRing qred red_short Gm)
open LocDich (intZT)

theorem len_scal (c : Int) : ∀ l : List Int, (scal intR c l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_scal c l)

theorem len_addR : ∀ a b : List Int, a.length = b.length → (addR intR a b).length = a.length
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: a, _ :: b, h => congrArg Nat.succ (len_addR a b (Nat.succ.inj h))

theorem solve_r {S : Type} (P : CRing S) (x a b : S) (h : x = P.add a b) : b = P.add x (P.neg a) := by
  rw [h]; lib_ring

/-- a polynomial is quotient times φ plus remainder, in polRing. -/
theorem rem_mk (p a : List Int) :
    mk intR intZT a = (polRing intR intZT).add
      ((polRing intR intZT).mul (mk intR intZT (MonicDiv.divM intR p a).1) (mk intR intZT (p ++ [intR.one])))
      (mk intR intZT (MonicDiv.divM intR p a).2) := by
  rw [← mk_mul, ← mk_add]
  exact mk_eq intR intZT _ _ (MonicDiv.divM_ext intR p a)

theorem rem_short (p a : List Int) : (mk intR intZT (MonicDiv.divM intR p a).2).1.length ≤ p.length :=
  Nat.le_trans (PolQuot.len_trim _ _) (Nat.le_of_eq (MonicDiv.divM_len intR p a))

/-- **remainders are ℤ-linear: rem(F + ℓ D) = rem(F) + ℓ rem(D).** -/
theorem rem_shift (p F F' D : List Int) (c : Int)
    (hFD : mk intR intZT F' = (polRing intR intZT).add (mk intR intZT F)
      ((polRing intR intZT).mul (mk intR intZT [c]) (mk intR intZT D))) :
    Ext intR (MonicDiv.divM intR p F').2 (addR intR (MonicDiv.divM intR p F).2 (scal intR c (MonicDiv.divM intR p D).2)) := by
  have hW : (mk intR intZT (addR intR (MonicDiv.divM intR p F).2 (scal intR c (MonicDiv.divM intR p D).2))).1.length
      ≤ p.length :=
    Nat.le_trans (PolQuot.len_trim _ _) (Nat.le_of_eq ((len_addR _ _ ((MonicDiv.divM_len intR p F).trans
      ((len_scal c _).trans (MonicDiv.divM_len intR p D)).symm)).trans (MonicDiv.divM_len intR p F)))
  have hz := PolQuotZ.uniq intR intZT p
    ((polRing intR intZT).add (mk intR intZT (MonicDiv.divM intR p F').2)
      ((polRing intR intZT).neg (mk intR intZT (addR intR (MonicDiv.divM intR p F).2 (scal intR c (MonicDiv.divM intR p D).2)))))
    ((polRing intR intZT).add (mk intR intZT (MonicDiv.divM intR p F).1)
      ((polRing intR intZT).add ((polRing intR intZT).neg (mk intR intZT (MonicDiv.divM intR p F').1))
        ((polRing intR intZT).mul (mk intR intZT [c]) (mk intR intZT (MonicDiv.divM intR p D).1))))
    (PolQuotZ.short_sub intR intZT p _ _ (rem_short p F') hW) (by
      rw [mk_add, mk_scal, solve_r _ _ _ _ (rem_mk p F'), solve_r _ _ _ _ (rem_mk p F), solve_r _ _ _ _ (rem_mk p D), hFD]
      show _ = (polRing intR intZT).mul _ (mk intR intZT (p ++ [intR.one]))
      lib_ring)
  have he := PolQuot.eq_of_diff (polRing intR intZT) _ _ hz
  have e1 : Ext intR (MonicDiv.divM intR p F').2 (mk intR intZT (MonicDiv.divM intR p F').2).1 :=
    ext_symm intR _ _ (ext_mk intR intZT _)
  rw [he] at e1
  exact ext_trans intR _ _ _ e1 (ext_mk intR intZT _)

/-- every coefficient of a list passing the test is ≡ 0. -/
theorem coef_of_allT (j : Nat) : ∀ l : List Int, LayerM.allT j l = true → ∀ i, IrrEx.redI j (coef intR l i) = 0
  | [], _, _ => rfl
  | _ :: _, h, 0 => LayerM.beq0 _ (LayerM.and_l _ _ h)
  | _ :: l, h, i + 1 => coef_of_allT j l (LayerM.and_r _ _ h) i

/-- **the remainder test does not see a change of F by ℓ D.** -/
theorem allT_shift (j : Nat) (p F F' D : List Int)
    (hFD : mk intR intZT F' = (polRing intR intZT).add (mk intR intZT F)
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT D)))
    (h : LayerM.allT j (MonicDiv.divM intR p F').2 = true) : LayerM.allT j (MonicDiv.divM intR p F).2 = true := by
  have hs := rem_shift p F F' D (Int.ofNat (j + 1 + 1)) hFD
  refine LayerU.allT_of j _ (fun i => ?_)
  obtain ⟨t, ht⟩ := RedZl.rs j (coef intR (MonicDiv.divM intR p F').2 i)
  have h0 : IrrEx.redI j (coef intR (MonicDiv.divM intR p F').2 i) = 0 := coef_of_allT j _ h i
  rw [h0] at ht
  have hc : coef intR (MonicDiv.divM intR p F').2 i
      = coef intR (MonicDiv.divM intR p F).2 i + Int.ofNat (j + 1 + 1) * coef intR (MonicDiv.divM intR p D).2 i := by
    rw [hs i, coef_add, coef_scal]
    rfl
  have e : coef intR (MonicDiv.divM intR p F).2 i
      = Int.ofNat 0 + Int.ofNat (j + 1 + 1) * (t - coef intR (MonicDiv.divM intR p D).2 i) := by
    have e1 : coef intR (MonicDiv.divM intR p F).2 i
        = coef intR (MonicDiv.divM intR p F').2 i - Int.ofNat (j + 1 + 1) * coef intR (MonicDiv.divM intR p D).2 i := by
      rw [hc]; lib_int
    rw [e1, ht]; lib_int
  exact (FpPoly.red_congr j _ _ _ e).trans rfl

/-- **Dedekind's layer condition survives G ↦ G + ℓ² D.** -/
theorem ded_approx (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g0 : Int) (gs p F : List Int)
    (e' : Nat) (hL : ConjBothU.LayH j hpr g0 gs p F e') (hlen : F.length ≤ (g0 :: gs).length)
    (g0' : Int) (gs' D F' : List Int)
    (hG' : Gm intR intZT (g0' :: gs') = (polRing intR intZT).add (Gm intR intZT (g0 :: gs))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)])
        ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT D))))
    (hF' : mk intR intZT F' = (polRing intR intZT).add (mk intR intZT F)
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT D)))
    (hlen' : F'.length ≤ (g0' :: gs').length) : ConjBothU.LayH j hpr g0' gs' p F' e' := by
  refine ⟨hL.1, ?_, ?_⟩
  · rw [hG', hL.2.1, hF']
    lib_ring
  · have hX : (qred intR intZT (g0' :: gs') (mk intR intZT F')).1.1 = (mk intR intZT F').1 :=
      congrArg Subtype.val (red_short intR intZT (g0' :: gs') (mk intR intZT F') (Nat.le_trans (PolQuot.len_trim _ _) hlen'))
    have hX0 : (qred intR intZT (g0 :: gs) (mk intR intZT F)).1.1 = (mk intR intZT F).1 :=
      congrArg Subtype.val (red_short intR intZT (g0 :: gs) (mk intR intZT F) (Nat.le_trans (PolQuot.len_trim _ _) hlen))
    have h0 : LayerM.allT j (MonicDiv.divM intR p (mk intR intZT F).1).2 = false := by
      have h2 : LayerM.allT j (MonicDiv.divM intR p (qred intR intZT (g0 :: gs) (mk intR intZT F)).1.1).2 = false :=
        hL.2.2
      rw [hX0] at h2
      exact h2
    show LayerM.allT j (MonicDiv.divM intR p (qred intR intZT (g0' :: gs') (mk intR intZT F')).1.1).2 = false
    rw [hX]
    cases hb : LayerM.allT j (MonicDiv.divM intR p (mk intR intZT F').1).2 with
    | false => rfl
    | true =>
      have ht := allT_shift j p (mk intR intZT F).1 (mk intR intZT F').1 (mk intR intZT D).1
        (by rw [mk_val, mk_val, mk_val]; exact hF') hb
      rw [h0] at ht
      exact Bool.noConfusion ht

end DedApprox

#print axioms DedApprox.len_scal
#print axioms DedApprox.len_addR
#print axioms DedApprox.solve_r
#print axioms DedApprox.rem_mk
#print axioms DedApprox.rem_short
#print axioms DedApprox.rem_shift
#print axioms DedApprox.coef_of_allT
#print axioms DedApprox.allT_shift
#print axioms DedApprox.ded_approx
