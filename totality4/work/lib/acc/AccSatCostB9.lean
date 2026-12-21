/-
  lib/acc/AccSatCostB9.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  ninth piece of the counted build (AccSatCostB): the amplification polynomial amp1 q = 3q^2 − 2q^3 and its iterate ampI
  (AccFoldI) in the counted model of AccSatCostB7, with explicit recursive bounds on terms, widths and counts.
    wd_mulC, wd_app, wd_mulI, wd_scI    widths add under products: WdLe W r → WdLe W' s → WdLe (W + W') (mulI r s)
    amp1C, amp1_val, amp1_nT, amp1_wd, amp1_le
                                        amp1 q has a·a + a·a·a terms (a = nT q), width ≤ 3W, count ≤
                                        a·a·(W+2) + a·a·a·(2W+2) + 2a·a + a·a·a
    TA, WA, CA, ampC, amp_val, amp_le   ampI j q: terms ≤ TA j a, width ≤ WA j W, count ≤ CA j a W
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB8

namespace LibAccSatCostB9
open LibAccGateI LibAccSubstI LibAccFoldI LibAccSatCostB7 LibAccSatCostB8

theorem wd_app (W : Nat) : ∀ r s : List (Int × List Nat), WdLe W r → WdLe W s → WdLe W (r ++ s)
  | [], _, _, hs => hs
  | (_, _) :: r, s, ⟨h1, h2⟩, hs => ⟨h1, wd_app W r s h2 hs⟩

theorem len_app' : ∀ (a b : List Nat), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by show (a ++ b).length + 1 = a.length + 1 + b.length; rw [len_app' a b]; generalize a.length = x; lib_nat

theorem wd_mulC (c : Int) (ms : List Nat) (W W' : Nat) (hm : ms.length ≤ W) :
    ∀ s, WdLe W' s → WdLe (W + W') (mulC c ms s)
  | [], _ => trivial
  | (_, ns) :: s, ⟨h1, h2⟩ => ⟨by show (ms ++ ns).length ≤ W + W'; rw [len_app']; exact Nat.add_le_add hm h1,
      wd_mulC c ms W W' hm s h2⟩

theorem wd_mulI (W W' : Nat) : ∀ r s, WdLe W r → WdLe W' s → WdLe (W + W') (mulI r s)
  | [], _, _, _ => trivial
  | (c, ms) :: r, s, ⟨h1, h2⟩, hs => wd_app _ _ _ (wd_mulC c ms W W' h1 s hs) (wd_mulI W W' r s h2 hs)

theorem wd_scI (W : Nat) (a : Int) : ∀ r, WdLe W r → WdLe W (scI a r)
  | [], _ => trivial
  | (_, _) :: r, ⟨h1, h2⟩ => ⟨h1, wd_scI W a r h2⟩

theorem wd_mono : ∀ (W W' : Nat) (r : List (Int × List Nat)), W ≤ W' → WdLe W r → WdLe W' r
  | _, _, [], _, _ => trivial
  | W, W', (_, _) :: r, h, ⟨h1, h2⟩ => ⟨Nat.le_trans h1 h, wd_mono W W' r h h2⟩

/-- amp1 with its count: two products, two scalings, one copy. -/
def amp1C (q : PolI) : PolI × Nat :=
  (amp1 q, (mulIC q q).2 + (mulIC (mulI q q) q).2 + nT (mulI q q) + nT (mulI (mulI q q) q) +
    nT (scI 3 (mulI q q)))

theorem amp1_val (q : PolI) : (amp1C q).1 = amp1 q := rfl

theorem amp1_nT (q : PolI) : nT (amp1 q) = nT q * nT q + nT q * nT q * nT q := by
  show nT (scI 3 (mulI q q) ++ scI (-2) (mulI (mulI q q) q)) = _
  rw [nT_app, nT_scI, nT_scI, nT_mulI, nT_mulI, nT_mulI]

theorem amp1_wd (W : Nat) (q : PolI) (h : WdLe W q) : WdLe (W + W + W) (amp1 q) :=
  wd_app _ _ _ (wd_scI _ 3 _ (wd_mono (W + W) _ _ (Nat.le_add_right _ W) (wd_mulI W W q q h h)))
    (wd_scI _ (-2) _ (wd_mulI (W + W) W _ q (wd_mulI W W q q h h) h))

theorem amp1_le (W : Nat) (q : PolI) (h : WdLe W q) :
    (amp1C q).2 ≤ nT q * nT q * (W + 2) + nT q * nT q * nT q * (W + W + 2) +
      (2 * (nT q * nT q) + nT q * nT q * nT q) := by
  show (mulIC q q).2 + (mulIC (mulI q q) q).2 + nT (mulI q q) + nT (mulI (mulI q q) q) + nT (scI 3 (mulI q q)) ≤ _
  have h1 := mulI_le W q q h
  have h2 := mulI_le (W + W) (mulI q q) q (wd_mulI W W q q h h)
  rw [nT_mulI] at h2
  rw [nT_scI, nT_mulI, nT_mulI, nT_mulI]
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.le_refl _))
    (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_of_eq ?_)
  generalize nT q * nT q * (W + 2) = X
  generalize nT q * nT q * nT q * (W + W + 2) = Y
  generalize nT q = a
  lib_nat

/-- term, width and count bounds of ampI j. -/
def TA : Nat → Nat → Nat
  | 0, a => a
  | j + 1, a => TA j a * TA j a + TA j a * TA j a * TA j a
def WA : Nat → Nat → Nat
  | 0, W => W
  | j + 1, W => WA j W + WA j W + WA j W
def CA : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | j + 1, a, W => CA j a W + (TA j a * TA j a * (WA j W + 2) + TA j a * TA j a * TA j a * (WA j W + WA j W + 2) +
      (2 * (TA j a * TA j a) + TA j a * TA j a * TA j a))

def ampC : Nat → PolI → PolI × Nat
  | 0, q => (q, 0)
  | j + 1, q => (amp1 (ampC j q).1, (ampC j q).2 + (amp1C (ampC j q).1).2)

theorem amp_val : ∀ (j : Nat) (q : PolI), (ampC j q).1 = ampI j q
  | 0, _ => rfl
  | j + 1, q => by show amp1 (ampC j q).1 = amp1 (ampI j q); rw [amp_val j q]

theorem mono3 {a b : Nat} (h : a ≤ b) : a * a + a * a * a ≤ b * b + b * b * b :=
  Nat.add_le_add (Nat.mul_le_mul h h) (Nat.mul_le_mul (Nat.mul_le_mul h h) h)

/-- **Counted amplification.** -/
theorem amp_le (a W : Nat) : ∀ (j : Nat) (q : PolI), nT q ≤ a → WdLe W q →
    nT (ampI j q) ≤ TA j a ∧ WdLe (WA j W) (ampI j q) ∧ (ampC j q).2 ≤ CA j a W
  | 0, _, hn, hw => ⟨hn, hw, Nat.le_refl 0⟩
  | j + 1, q, hn, hw => by
    obtain ⟨h1, h2, h3⟩ := amp_le a W j q hn hw
    refine ⟨?_, ?_, ?_⟩
    · show nT (amp1 (ampI j q)) ≤ _
      rw [amp1_nT]; exact mono3 h1
    · exact amp1_wd _ _ h2
    · show (ampC j q).2 + (amp1C (ampC j q).1).2 ≤ _
      have h4 := amp1_le (WA j W) (ampC j q).1 (by rw [amp_val]; exact h2)
      refine Nat.add_le_add h3 (Nat.le_trans h4 ?_)
      rw [amp_val]
      generalize nT (ampI j q) = x at h1
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h1))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1)))
        (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h1)) (Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1))

end LibAccSatCostB9

#print axioms LibAccSatCostB9.wd_app
#print axioms LibAccSatCostB9.len_app'
#print axioms LibAccSatCostB9.wd_mulC
#print axioms LibAccSatCostB9.wd_mulI
#print axioms LibAccSatCostB9.wd_scI
#print axioms LibAccSatCostB9.wd_mono
#print axioms LibAccSatCostB9.amp1_val
#print axioms LibAccSatCostB9.amp1_nT
#print axioms LibAccSatCostB9.amp1_wd
#print axioms LibAccSatCostB9.amp1_le
#print axioms LibAccSatCostB9.amp_val
#print axioms LibAccSatCostB9.mono3
#print axioms LibAccSatCostB9.amp_le
