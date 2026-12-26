/-
  ym/StepAny — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the closing box may grow by any amount in one step of β.
    StepAny     for every G there are a > 0, K and a function m such that for k ≥ K, β' ≤ G and β' ≤ β ≤ β' + a: a loss at most 1.01 on
                the box k at β' gives a loss at most 1.017 on the box m k at β (open)
    Jn          the boxes reached after n steps
    climb       the box Jn n closes for all β ≤ min(G, n a)
    any_all     **StepAny gives a closing box for all β ≤ G, for every G**;  one_any: hence OneCell
    any_iff     StepAny is equivalent to a closing box for all β ≤ G, for every G;  any_loc: RateLoc gives it with m k = k
  Against ym/RateState: if the step a lowers the energies above the ground state at most by a factor F(k), m k = k + log2 F(k) + 1 would
  do.  Any function m is allowed; what matters is that a does not depend on the box.
  Status: StepAny is not proved here.  Lean 4 core only, no axioms.
-/
import ym.RateDiv

namespace StepAny

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open YMChain (Pos)
open LossFall (Ls ls_mono)
open BandFall (ak ak_suc)
open BandReach (UOne late_ls one_of_ls)
open RateLoc (c17 one_small')
open RateDiv (at_b)

def Stm (a : Q) (K : Nat) (m : Nat → Nat) (G : Q) : Prop := ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le (b2 g') G →
  ratO.le (b2 g') (b2 g) → ratO.le (b2 g) (ratR.add (b2 g') a) → ∀ k, K ≤ k → Ls g' k (l 10100) → Ls g (m k) (l 10170)

/-- **one step of β, any larger box (open)** -/
def StepAny : Prop := ∀ G : Q, ratO.le ratR.zero G → ∃ (a : Q) (K : Nat) (m : Nat → Nat), Pos ratR ratO a ∧ Stm a K m G

/-- the boxes reached -/
def Jn (m : Nat → Nat) (J : Nat) : Nat → Nat
  | 0 => J
  | n + 1 => Jn m J n + 8 + (m (Jn m J n + 8) + 8)

theorem jn_ge (m : Nat → Nat) (J : Nat) : ∀ n, J ≤ Jn m J n
  | 0 => Nat.le_refl J
  | n + 1 => Nat.le_trans (jn_ge m J n) (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_add_right _ _))

/-- a closed box closes every box from eight doublings on -/
theorem from8 (g : Q) (hg : ratO.le ratR.zero g) (j i : Nat) (h : Ls g j (l 10170)) (hi : j + 8 ≤ i) : Ls g i (l 10100) := by
  obtain ⟨d, rfl⟩ := FallIff.ex_add (j + 8) i hi
  have t := late_ls g hg j h (j + 7 + d) (Nat.le_add_right _ _)
  have e : j + 7 + d + 1 = j + 8 + d := Nat.add_right_comm (j + 7) d 1
  rw [e] at t
  exact t

theorem climb (a G : Q) (K J : Nat) (m : Nat → Nat) (ha : Pos ratR ratO a) (S : Stm a K m G) (hJ : K ≤ J)
    (h0 : ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) ratR.zero → Ls g J (l 10170)) :
    ∀ n g, ratO.le ratR.zero g → ratO.le (b2 g) G → ratO.le (b2 g) (ak a n) → Ls g (Jn m J n) (l 10170)
  | 0, g, hg, _, hl => h0 g hg (ratO.le_trans _ _ _ hl (R2aAbs.leq ratR ratO _ _ (by
      show ratR.mul ratR.zero a = ratR.zero
      lib_ring)))
  | n + 1, g, hg, hG, hl => by
    cases ratO.le_total (b2 g) (ak a n) with
    | inl x => exact ls_mono g hg _ _ _ c17 (from8 g hg _ _ (climb a G K J m ha S hJ h0 n g hg hG x) (Nat.le_add_right _ _))
    | inr x =>
      obtain ⟨g', hg', e⟩ := at_b (ak a n) (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn n) ha.1)
      have x' : ratO.le (b2 g') (b2 g) := by
        rw [e]
        exact x
      have q := ratO.le_trans _ _ _ x' hG
      have f := from8 g' hg' _ _ (climb a G K J m ha S hJ h0 n g' hg' q (R2aAbs.leq ratR ratO _ _ e)) (Nat.le_refl _)
      have w : ratO.le (b2 g) (ratR.add (b2 g') a) := by
        rw [e, ← ak_suc]
        exact hl
      have r := S g g' hg hg' q x' w (Jn m J n + 8) (Nat.le_trans hJ (Nat.le_trans (jn_ge m J n) (Nat.le_add_right _ 8))) f
      exact ls_mono g hg _ _ _ c17 (from8 g hg _ _ r (Nat.le_add_left _ _))

/-- **a closing box for all β ≤ G** -/
theorem any_all (R : StepAny) (G : Q) (hG : ratO.le ratR.zero G) : UOne G := by
  obtain ⟨a, K, m, ha, S⟩ := R G hG
  obtain ⟨G0, p0, j, h⟩ := one_small'
  obtain ⟨n, hn⟩ := UpperRat.harchQ a G ha.1 ha.2
  have q : ratO.le G (ak a n) := by
    cases ratO.le_total (ak a n) G with
    | inl b => exact absurd b hn
    | inr b => exact b
  exact ⟨Jn m (j + 8 + K) n, fun g hg hl => climb a G K (j + 8 + K) m ha S (Nat.le_add_left K _)
    (fun g hg hz => ls_mono g hg _ _ _ c17 (from8 g hg j _ (h g hg (ratO.le_trans _ _ _ hz p0.1)) (Nat.le_add_right _ _))) n g hg hl (ratO.le_trans _ _ _ hl q)⟩

/-- **OneCell from one step to any larger box** -/
theorem one_any (R : StepAny) : OneCell := fun g hg => by
  obtain ⟨j, h⟩ := any_all R (b2 g) (b2_nn g hg)
  obtain ⟨n, e, o⟩ := one_of_ls g j (h g hg (ratO.le_refl _))
  exact ⟨j + 2, n, e, o⟩

theorem any_loc (R : RateLoc.RateLoc) : StepAny := fun G hG => by
  obtain ⟨a, K, ha, S⟩ := R G hG
  exact ⟨a, K, fun k => k, ha, S⟩

/-- **equivalence** -/
theorem any_iff : StepAny ↔ ∀ G, ratO.le ratR.zero G → UOne G := ⟨any_all, fun Z => any_loc (RateLoc.all_loc Z)⟩

end StepAny

#print axioms StepAny.from8
#print axioms StepAny.climb
#print axioms StepAny.any_all
#print axioms StepAny.one_any
#print axioms StepAny.any_iff
