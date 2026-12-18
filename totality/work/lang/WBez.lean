/-
  lang/WBez — the hypotheses hBw and hR of lang/WRootPick.w_roots from the local factorization (LGL P2d-0, T4, K7c,
  MG9d-3c-3h, toward Tower.galois). If H = w b + M_n e′ (lang/LocFirst.Concl, M_n = ℓ^(2δ+1) ℓ^n by
  LocFirst.mn_eq) and H has the Bézout identity A H + B H′ = ℓ^δ w_d + ℓ^(2δ+1) E (LocFirst.HB), then the factor
  w has one with the same constant (w_bez, lang/FacDerBez.fac_der_bez). If the exponent of the root bound is
  2δ + 1 + r, the root bound is ℓ^(2δ+1) times a natural number (root_bound).
    w_bez, root_bound
  Lean 4 core plus lang/LocFirst, lang/FacDerBez; proofs by hand, no axioms.
-/
import lang.LocFirst
import lang.FacDerBez

namespace WBez

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (PolT mk polRing mk_val)
open LocDich (intZT)
open LocFirst (Mn HB)

/-- **the factor w of H = w b + M_n e′ inherits the Bézout identity of H.** -/
theorem w_bez (l' δ wd n : Nat) (H w A B E : List Int) (b e1 : PolT intR intZT)
    (hH : mk intR intZT H = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT w) b)
      ((polRing intR intZT).mul (mk intR intZT [Mn l' δ n]) e1))
    (hB : HB l' δ wd H A B E) :
    Exists fun A1 : List Int => Exists fun B1 : List Int => Exists fun E1 : List Int => HB l' δ wd w A1 B1 E1 :=
  FacDerBez.fac_der_bez intR intZT H w b.1 e1.1 A B E (Int.ofNat ((l' + 1 + 1) ^ (δ + δ + 1)))
    (pw intR (Int.ofNat (l' + 1 + 1)) n) (Int.ofNat ((l' + 1 + 1) ^ δ * wd))
    (by
      rw [mk_val, mk_val, LocFirst.mn_eq]
      exact hH)
    hB

/-- **a root bound with exponent 2δ + 1 + r is a multiple of ℓ^(2δ+1).** -/
theorem root_bound (L δ X r : Nat) (hX : X = δ + δ + 1 + r) :
    Exists fun t : Nat => L ^ X = L ^ (δ + δ + 1) * t :=
  ⟨L ^ r, by rw [hX]; exact LocDich.pow_add' L (δ + δ + 1) r⟩

end WBez

#print axioms WBez.w_bez
#print axioms WBez.root_bound
