/-
  lib/acc/AccAssign.lean — T46 shared library, P vs NP cell 5' (round 754). **Assigning each pair to one gate.**
  For eligibility predicates P x y (which gates may receive the pair x, y) and gate weights w, win (P x y) w r g says
  that g is eligible and beats every other eligible gate (larger weight, ties to the smaller index). There is exactly
  one winner when some gate is eligible (win_exists, win_uniq, sum_win), so if every pair of distinct inputs has an
  eligible gate, the numbers of pairs won by the gates add up to n * n - n (part).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccClusterSep
namespace LibAccAssign
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind gsum_const)
open LibAccHashSum (gsum_swap)
open LibAccPairCount2 (sum_diag1)
open LibAccOneFacet (exB exB_t exB_f)
open LibAccTopPartners (exB_of)
open LibAccGateMerge (allN allN_spec andT)
open LibAccPeel (gsum_add2)

theorem allN_of (p : Nat → Bool) : ∀ k, (∀ j, j < k → p j = true) → allN p k = true
  | 0, _ => rfl
  | k + 1, h => by
    show (allN p k && p k) = true
    rw [allN_of p k (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]; rfl

/-- h does not beat g. -/
def nb (p : Nat → Bool) (w : Nat → Nat) (g h : Nat) : Bool :=
  !p h || Nat.blt (w h) (w g) || (Nat.beq (w h) (w g) && Nat.ble g h)

def win (p : Nat → Bool) (w : Nat → Nat) (r g : Nat) : Bool := p g && allN (nb p w g) r

theorem nb_spec (p : Nat → Bool) (w : Nat → Nat) (g h : Nat) (hn : nb p w g h = true) (ph : p h = true) :
    w h < w g ∨ (w h = w g ∧ g ≤ h) := by
  have h' : ((!p h || Nat.blt (w h) (w g)) || (Nat.beq (w h) (w g) && Nat.ble g h)) = true := hn
  rw [ph] at h'
  cases a : Nat.blt (w h) (w g)
  · rw [a] at h'
    have b := andT _ _ h'
    exact Or.inr ⟨LibMod.beq_true b.1, Nat.le_of_ble_eq_true b.2⟩
  · exact Or.inl (Nat.le_of_ble_eq_true a)

theorem nb_of (p : Nat → Bool) (w : Nat → Nat) (g h : Nat)
    (hc : p h = true → w h < w g ∨ (w h = w g ∧ g ≤ h)) : nb p w g h = true := by
  show ((!p h || Nat.blt (w h) (w g)) || (Nat.beq (w h) (w g) && Nat.ble g h)) = true
  cases ph : p h
  · rfl
  · cases hc ph with
    | inl l => rw [show Nat.blt (w h) (w g) = true from Nat.ble_eq_true_of_le l]; rfl
    | inr e => rw [e.1, LibMod.beq_self, Nat.ble_eq_true_of_le e.2]; cases Nat.blt (w g) (w g) <;> rfl

theorem win_spec (p : Nat → Bool) (w : Nat → Nat) (r g : Nat) (h : win p w r g = true) :
    p g = true ∧ ∀ k, k < r → p k = true → w k < w g ∨ (w k = w g ∧ g ≤ k) := by
  have a := andT _ _ h
  exact ⟨a.1, fun k hk pk => nb_spec p w g k (allN_spec _ r a.2 k hk) pk⟩

theorem win_of (p : Nat → Bool) (w : Nat → Nat) (r g : Nat) (pg : p g = true)
    (h : ∀ k, k < r → p k = true → w k < w g ∨ (w k = w g ∧ g ≤ k)) : win p w r g = true := by
  show (p g && allN (nb p w g) r) = true
  rw [pg, allN_of _ r (fun k hk => nb_of p w g k (h k hk))]; rfl

theorem win_uniq (p : Nat → Bool) (w : Nat → Nat) (r g h : Nat) (hg : g < r) (hh : h < r)
    (wg : win p w r g = true) (wh : win p w r h = true) : g = h := by
  have sg := win_spec p w r g wg
  have sh := win_spec p w r h wh
  cases sg.2 h hh sh.1 with
  | inl l1 =>
    cases sh.2 g hg sg.1 with
    | inl l2 => exact absurd (Nat.lt_trans l1 l2) (Nat.lt_irrefl _)
    | inr e2 => rw [e2.1] at l1; exact absurd l1 (Nat.lt_irrefl _)
  | inr e1 =>
    cases sh.2 g hg sg.1 with
    | inl l2 => rw [e1.1] at l2; exact absurd l2 (Nat.lt_irrefl _)
    | inr e2 => exact Nat.le_antisymm e1.2 e2.2

theorem win_exists (p : Nat → Bool) (w : Nat → Nat) : ∀ r, exB p r = true → ∃ g, g < r ∧ win p w r g = true
  | 0, h => Bool.noConfusion h
  | r + 1, h => by
    cases e : exB p r
    · have h' : (exB p r || p r) = true := h
      rw [e, Bool.false_or] at h'
      refine ⟨r, Nat.lt_succ_self r, win_of p w (r + 1) r h' (fun k hk pk => ?_)⟩
      cases Nat.lt_or_ge k r with
      | inl l => rw [exB_f p r e k l] at pk; exact Bool.noConfusion pk
      | inr g => exact Or.inr ⟨by rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) g], g⟩
    · obtain ⟨g0, hg0, w0⟩ := win_exists p w r e
      have s0 := win_spec p w r g0 w0
      cases c : (p r && Nat.blt (w g0) (w r))
      · refine ⟨g0, Nat.lt_succ_of_lt hg0, win_of p w (r + 1) g0 s0.1 (fun k hk pk => ?_)⟩
        cases Nat.lt_or_ge k r with
        | inl l => exact s0.2 k l pk
        | inr g =>
          have ek : k = r := Nat.le_antisymm (Nat.le_of_lt_succ hk) g
          rw [ek] at pk ⊢
          rw [pk, Bool.true_and] at c
          cases Nat.lt_or_ge (w r) (w g0) with
          | inl l => exact Or.inl l
          | inr ge =>
            cases Nat.lt_or_ge (w g0) (w r) with
            | inl l2 => rw [show Nat.blt (w g0) (w r) = true from Nat.ble_eq_true_of_le l2] at c; exact Bool.noConfusion c
            | inr ge2 => exact Or.inr ⟨Nat.le_antisymm ge2 ge, Nat.le_of_lt hg0⟩
      · have cc := andT _ _ c
        have lt : w g0 < w r := Nat.le_of_ble_eq_true cc.2
        refine ⟨r, Nat.lt_succ_self r, win_of p w (r + 1) r cc.1 (fun k hk pk => ?_)⟩
        cases Nat.lt_or_ge k r with
        | inl l =>
          left
          cases s0.2 k l pk with
          | inl l1 => exact Nat.lt_trans l1 lt
          | inr e1 => rw [e1.1]; exact lt
        | inr g => exact Or.inr ⟨by rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) g], g⟩

theorem sum_zero (f : Nat → Bool) : ∀ r, (∀ g, g < r → f g = false) → gsum (fun g => ind (f g)) r = 0
  | 0, _ => rfl
  | r + 1, h => by
    show gsum (fun g => ind (f g)) r + ind (f r) = 0
    rw [sum_zero f r (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r)]; rfl

theorem sum_one (f : Nat → Bool) (g0 : Nat) (h0 : f g0 = true) :
    ∀ r, g0 < r → (∀ g, g < r → f g = true → g = g0) → gsum (fun g => ind (f g)) r = 1
  | 0, h, _ => absurd h (Nat.not_lt_zero g0)
  | r + 1, h, hu => by
    show gsum (fun g => ind (f g)) r + ind (f r) = 1
    cases Nat.lt_or_ge g0 r with
    | inl l =>
      rw [sum_one f g0 h0 r l (fun g hg => hu g (Nat.lt_succ_of_lt hg))]
      cases e : f r
      · rfl
      · exact absurd (hu r (Nat.lt_succ_self r) e) (Nat.ne_of_gt l)
    | inr g =>
      have e : g0 = r := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [sum_zero f r (fun k hk => by
        cases a : f k
        · rfl
        · exact absurd (Eq.trans (hu k (Nat.lt_succ_of_lt hk) a) e) (Nat.ne_of_lt hk)), ← e, h0]
      rfl

/-- **Exactly one winner.** -/
theorem sum_win (p : Nat → Bool) (w : Nat → Nat) (r : Nat) (h : exB p r = true) :
    gsum (fun g => ind (win p w r g)) r = 1 := by
  obtain ⟨g0, hg0, w0⟩ := win_exists p w r h
  exact sum_one _ g0 w0 r hg0 (fun g hg wg => win_uniq p w r g g0 hg hg0 wg w0)

theorem pair_off (x n : Nat) (hx : x < n) : gsum (fun y => ind (!Nat.beq x y)) n + 1 = n := by
  have h := gsum_add2 (fun y => ind (!Nat.beq x y)) (fun y => ind (Nat.beq x y)) n
  rw [sum_diag1 x n hx] at h
  rw [← h, gsum_congr _ (fun _ => 1) n (fun y _ => by cases Nat.beq x y <;> rfl), gsum_const, Nat.mul_one]

/-- **The pairs won by the gates partition the off-diagonal pairs.** -/
theorem part (n r : Nat) (P : Nat → Nat → Nat → Bool) (w : Nat → Nat)
    (hcov : ∀ x y, x < n → y < n → x ≠ y → ∃ g, g < r ∧ P x y g = true) :
    n * n = n + gsum (fun g => gsum (fun x => gsum (fun y => ind (!Nat.beq x y && win (P x y) w r g)) n) n) r := by
  have inner : ∀ x y, x < n → y < n →
      gsum (fun g => ind (!Nat.beq x y && win (P x y) w r g)) r = ind (!Nat.beq x y) := by
    intro x y hx hy
    cases b : Nat.beq x y
    · obtain ⟨g, hg, pg⟩ := hcov x y hx hy (Nat.ne_of_beq_eq_false b)
      exact sum_win (P x y) w r (exB_of _ r g hg pg)
    · exact sum_zero _ r (fun _ _ => rfl)
  have s1 : gsum (fun g => gsum (fun x => gsum (fun y => ind (!Nat.beq x y && win (P x y) w r g)) n) n) r
      = gsum (fun x => gsum (fun g => gsum (fun y => ind (!Nat.beq x y && win (P x y) w r g)) n) r) n :=
    gsum_swap (fun g x => gsum (fun y => ind (!Nat.beq x y && win (P x y) w r g)) n) n r
  have s2 : gsum (fun x => gsum (fun g => gsum (fun y => ind (!Nat.beq x y && win (P x y) w r g)) n) r) n
      = gsum (fun x => gsum (fun y => ind (!Nat.beq x y)) n) n :=
    gsum_congr _ _ n (fun x hx => Eq.trans
      (gsum_swap (fun g y => ind (!Nat.beq x y && win (P x y) w r g)) n r)
      (gsum_congr _ _ n (fun y hy => inner x y hx hy)))
  have s3 : gsum (fun x => gsum (fun y => ind (!Nat.beq x y)) n) n + n = n * n := by
    have h := gsum_add2 (fun x => gsum (fun y => ind (!Nat.beq x y)) n) (fun _ => 1) n
    rw [gsum_const, Nat.mul_one] at h
    rw [← h, gsum_congr _ (fun _ => n) n (fun x hx => pair_off x n hx), gsum_const]
  rw [s1, s2, ← s3, Nat.add_comm]

end LibAccAssign

#print axioms LibAccAssign.allN_of
#print axioms LibAccAssign.nb
#print axioms LibAccAssign.win
#print axioms LibAccAssign.nb_spec
#print axioms LibAccAssign.nb_of
#print axioms LibAccAssign.win_spec
#print axioms LibAccAssign.win_of
#print axioms LibAccAssign.win_uniq
#print axioms LibAccAssign.win_exists
#print axioms LibAccAssign.sum_zero
#print axioms LibAccAssign.sum_one
#print axioms LibAccAssign.sum_win
#print axioms LibAccAssign.pair_off
#print axioms LibAccAssign.part
