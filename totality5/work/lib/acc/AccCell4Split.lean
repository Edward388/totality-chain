/-
  lib/acc/AccCell4Split.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the case split for one
  instance, without excluded middle. With the parameters of scan_wit_ampK (field gfF (t2+1), q = (k m + 1) 2^(t+1),
  witness length n = 2^w, threshold 2^(t2+1) 2^t2 + 2^e), the hall hypothesis for L′ and the numeric conditions of
  easy_boundL, the finite search easyB decides: either x has an easy witness (a formula f with moduli ≤ Mh, depth
  ≤ dd + 2, nesting < Fb, code length < B and V x (tabA w f) = true), or both conclusions of scan_wit_ampK hold for
  every witness y0 of x (cell4_split).
    hq_gf, cell4_split
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccL5Bridge
import lib.acc.AccAmpWitK

namespace LibAccCell4Split
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccScanTab LibAccAmpScan LibAccAmpG LibAccAmpGF LibAccTailParam LibAccAmpGFP3 LibAccAdvEasy LibAccFieldTable
open LibKumTower LibAccAmpWitK LibAccEncLenA LibAccLEncT LibAccEasyL LibAccNoEasy LibAccEasyDec LibAccEncGBit

theorem hq_gf (m t t2 : Nat) (ht2 : t2 + 1 = (k m + 1) * 2 ^ t) :
    2 ^ ((k m + 1) * 2 ^ (t + 1)) = 2 * ((gfF (t2 + 1)).els.length * 2 ^ t2) := by
  rw [gf_size (t2 + 1) (Nat.succ_le_succ (Nat.zero_le t2)), q_split (k m + 1) t t2 ht2, pw_add, pw_add]
  show 2 ^ (t2 + 1) * 2 ^ t2 * (1 * 2) = _
  generalize 2 ^ (t2 + 1) = a; generalize 2 ^ t2 = b; lib_nat

/-- **The case split for one instance.** -/
theorem cell4_split (V : List Bool → List Bool → Bool) (x y0 : List Bool)
    (m t kk M d Mm : Nat) (D : AF) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm D)
    (w t2 μ e : Nat) (ht2 : t2 + 1 = (k m + 1) * 2 ^ t) (hme : μ + e = (t2 + 1) + t2)
    (hn : 2 * 2 ^ w * (2 ^ μ * 2 ^ μ) ≤ 2 ^ (t2 + 1)) (hy : y0.length = 2 ^ w) (hV : V x y0 = true)
    (hd : 2 ^ ((k m + 1) * 2 ^ (t + 1)) * 2 ^ M * 2 ^ e ≤ d)
    (Mh S L dd Fb B : Nat) (hFb : 2 * (S + L + L + L) ≤ Fb) (hB : (w + Mh + 5) * (2 * (S + L + L + L)) ≤ B)
    (hall : ∀ (G : AF) (A : List Nat) (bs : List Bool), ∃ C : AF,
      ModLe Mh C ∧ szA C ≤ S ∧ LibAccRestrict.lvA C ≤ L ∧ dpA C ≤ dd ∧
      ∀ j, j < 2 ^ w → evA (asgB (preT t2 (gfF (t2 + 1)).els.length (2 ^ (t2 + 1))
        (tabL (addI (gfF (t2 + 1))) (gfF (t2 + 1)).els.length) (tabL (mulI (gfF (t2 + 1))) (gfF (t2 + 1)).els.length)
        (enc (gfF (t2 + 1)) (gfF (t2 + 1)).K.zero) (enc (gfF (t2 + 1)) (gfF (t2 + 1)).K.one)
        (tabA ((k m + 1) * 2 ^ (t + 1)) G) (2 ^ (t2 + 1) * 2 ^ t2 + 2 ^ e) A bs ++ getW (cube w) j)) C =
          LBody (gfF (t2 + 1)) t2 ((k m + 1) * 2 ^ (t + 1)) w G (2 ^ (t2 + 1) * 2 ^ t2 + 2 ^ e) A bs (getW (cube w) j)) :
    (∃ f : AF, ModLe Mh f ∧ dpA f ≤ dd + 2 ∧ mzP f < Fb ∧ (encAP f []).length < B ∧ V x (tabA w f) = true) ∨
    (let fT := lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG (gfF (t2 + 1)) t2 y0)
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD fT (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      scanB (nwD fT (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true)) := by
  cases h : easyB V x w Mh dd Fb B with
  | true => exact Or.inl (easyB_true V x w Mh dd Fb B h)
  | false =>
    exact Or.inr (scan_wit_ampK V x y0 m t kk M d Mm D hp hT hM hD (2 ^ w) t2 μ e ht2 hme hn hy hV
      (no_easy_adv (gfF (t2 + 1)) V t2 w ((k m + 1) * 2 ^ (t + 1)) (Wsc m t kk D) Mm (2 ^ (t2 + 1) * 2 ^ t2 + 2 ^ e) x
        (hq_gf m t t2 ht2) Mh S L dd Fb B hFb hB hall (easyB_false V x w Mh dd Fb B h)) hd)

end LibAccCell4Split

#print axioms LibAccCell4Split.hq_gf
#print axioms LibAccCell4Split.cell4_split
