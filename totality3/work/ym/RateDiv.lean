/-
  ym/RateDiv — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the step in β may shrink with the box, as long as the steps add up.
    Su st J n   st(J + 8) + st(J + 16) + ... + st(J + 8 n)
    Div st G    from every J on these sums reach G
    RateDiv     for every G there are steps st k ≥ 0 with Div st G and K such that for k ≥ K, β' ≤ G and β' ≤ β ≤ β' + st k, a loss at
                most 1.01 on the box k at β' is a loss at most 1.017 at β (open)
    climb       with these steps the box J + 8 n closes for all β ≤ min(G, Su st J n)
    div_all     **RateDiv gives a closing box for all β ≤ G, for every G**;  one_div: hence OneCell
    div_loc     **RateLoc of ym/RateLoc gives RateDiv**, so RateDiv asks for less
  ym/BoxOpen proves the step condition with st k of the size of 16^(−k), for which the sums stay bounded.  The step may shrink
  polynomially in log(side), not in the side: st k of the size of 1/k would do (the sums then diverge; not proved here).
  Status: RateDiv is not proved here.  Lean 4 core only, no axioms.
-/
import ym.BoxOpen

namespace RateDiv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open YMChain (Pos)
open LossFall (Ls ls_mono)
open BandFall (ak ak_suc)
open BandReach (UOne late_ls one_of_ls)
open RateLoc (c17 b2_0 one_small')

def Su (st : Nat → Q) (J : Nat) : Nat → Q
  | 0 => ratR.zero
  | n + 1 => ratR.add (Su st J n) (st (J + 8 * n + 8))

def Div (st : Nat → Q) (G : Q) : Prop := ∀ J, ∃ n, ratO.le G (Su st J n)

/-- the step condition up to G -/
def Stp (st : Nat → Q) (K : Nat) (G : Q) : Prop := ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le (b2 g') G → ∀ k, K ≤ k →
  ratO.le (b2 g') (b2 g) → ratO.le (b2 g) (ratR.add (b2 g') (st k)) → Ls g' k (l 10100) → Ls g k (l 10170)

/-- **steps that add up (open)** -/
def RateDiv : Prop := ∀ G : Q, ratO.le ratR.zero G → ∃ (st : Nat → Q) (K : Nat), (∀ k, ratO.le ratR.zero (st k)) ∧ Div st G ∧ Stp st K G

theorem su_nn (st : Nat → Q) (h : ∀ k, ratO.le ratR.zero (st k)) (J : Nat) : ∀ n, ratO.le ratR.zero (Su st J n)
  | 0 => ratO.le_refl _
  | n + 1 => LimLe.add_nn _ _ (su_nn st h J n) (h _)

/-- the coupling with a given coupling parameter -/
theorem at_b (x : Q) (hx : ratO.le ratR.zero x) : ∃ g, ratO.le ratR.zero g ∧ b2 g = x := by
  have h0 : ratO.le ratR.zero (l 5000) := le_dec .z (.l 5000) (by decide +kernel)
  refine ⟨ratR.mul (l 5000) x, ratO.mul_nonneg _ _ h0 hx, ?_⟩
  refine Eq.trans (b := ratR.mul (ratR.add (l 5000) (l 5000)) x) ?_ ?_
  · show ratR.mul (ratR.mul (l 5000) x) (ratR.add ratR.one ratR.one) = _
    generalize l 5000 = h
    lib_ring
  · rw [ScaleStep.half]
    lib_ring

theorem climb (st : Nat → Q) (K J : Nat) (G : Q) (hs : ∀ k, ratO.le ratR.zero (st k)) (S : Stp st K G) (hJ : K ≤ J)
    (h0 : ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) ratR.zero → Ls g J (l 10170)) :
    ∀ n g, ratO.le ratR.zero g → ratO.le (b2 g) G → ratO.le (b2 g) (Su st J n) → Ls g (J + 8 * n) (l 10170)
  | 0, g, hg, _, hl => h0 g hg hl
  | n + 1, g, hg, hG, hl => by
    cases ratO.le_total (b2 g) (Su st J n) with
    | inl x => exact ls_mono g hg _ _ _ c17 (late_ls g hg _ (climb st K J G hs S hJ h0 n g hg hG x) (J + 8 * n + 7) (Nat.le_refl _))
    | inr x =>
      obtain ⟨g', hg', e⟩ := at_b (Su st J n) (su_nn st hs J n)
      have x' : ratO.le (b2 g') (b2 g) := by
        rw [e]
        exact x
      have f := climb st K J G hs S hJ h0 n g' hg' (ratO.le_trans _ _ _ x' hG) (R2aAbs.leq ratR ratO _ _ e)
      refine S g g' hg hg' (ratO.le_trans _ _ _ x' hG) (J + 8 * n + 8) (Nat.le_trans hJ (Nat.le_trans (Nat.le_add_right J (8 * n)) (Nat.le_add_right _ 8))) x' ?_
        (late_ls g' hg' _ f (J + 8 * n + 7) (Nat.le_refl _))
      rw [e]
      exact hl

/-- **a closing box for all β ≤ G** -/
theorem div_all (R : RateDiv) (G : Q) (hG : ratO.le ratR.zero G) : UOne G := by
  obtain ⟨st, K, hs, D, S⟩ := R G hG
  obtain ⟨G0, p0, j, h⟩ := one_small'
  obtain ⟨n, hn⟩ := D (j + 7 + K + 1)
  exact ⟨j + 7 + K + 1 + 8 * n, fun g hg hl => climb st K (j + 7 + K + 1) G hs S (Nat.le_succ_of_le (Nat.le_add_left K (j + 7)))
    (fun g hg hz => ls_mono g hg _ _ _ c17 (late_ls g hg j (h g hg (ratO.le_trans _ _ _ hz p0.1)) (j + 7 + K) (Nat.le_add_right _ _)))
    n g hg hl (ratO.le_trans _ _ _ hl hn)⟩

/-- **OneCell from steps that add up** -/
theorem one_div (R : RateDiv) : OneCell := fun g hg => by
  obtain ⟨j, h⟩ := div_all R (b2 g) (b2_nn g hg)
  obtain ⟨m, e, o⟩ := one_of_ls g j (h g hg (ratO.le_refl _))
  exact ⟨j + 2, m, e, o⟩

theorem su_const (a : Q) (J : Nat) : ∀ n, Su (fun _ => a) J n = ak a n
  | 0 => by
    show ratR.zero = ratR.mul ratR.zero a
    lib_ring
  | n + 1 => by
    rw [ak_suc, ← su_const a J n]
    rfl

/-- **a fixed step is a special case** -/
theorem div_loc (R : RateLoc.RateLoc) : RateDiv := fun G hG => by
  obtain ⟨a, K, ha, S⟩ := R G hG
  refine ⟨fun _ => a, K, fun _ => ha.1, fun J => ?_, fun g g' hg hg' hl k hk h1 h2 f => S g g' hg hg' hl h1 h2 k hk f⟩
  obtain ⟨n, hn⟩ := UpperRat.harchQ a G ha.1 ha.2
  refine ⟨n, ?_⟩
  rw [su_const]
  cases ratO.le_total (ak a n) G with
  | inl b => exact absurd b hn
  | inr b => exact b

end RateDiv

#print axioms RateDiv.climb
#print axioms RateDiv.div_all
#print axioms RateDiv.one_div
#print axioms RateDiv.div_loc
