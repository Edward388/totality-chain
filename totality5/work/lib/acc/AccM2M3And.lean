/-
  lib/acc/AccM2M3And.lean — T46 shared library, P vs NP cell 5' (round 924, MOD_2 o MOD_3 AND bound, part 3).
  **A MOD_2 of t MOD_3 gates that separates AND_m has 3^(m-1) <= t * 2 * 2^(m-1).** Gate g computes
  h g (md 3 (sum_i a g i * y_i)) (any weights, any table on Z_3); the top is the XOR of the gates (m2m3_and). Proof:
  for each J in {0,1,2}^m with J 0 = 0, the functional AccM3Lf.Lf J is 1 on the circuit (it is a constant XOR AND_m,
  sep_xor), so some gate has Lf J nonzero, and by AccM3Lf.gate_zeroB some j in {1, 2} has pw (J i) != pw (2 j a_i)
  for all i < m (cover). Counting with SJ (sum over such J): there are 3^(m-1) of them (SJ_const) and each (g, j)
  covers at most 2^(m-1) (SJ_avoid). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccM3Lf
import lib.acc.AccSubXorTop
import lib.acc.AccHashCnt
namespace LibAccM2M3And
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf
open LibMod (md)
open LibAccMod2Affine (sw sw_congr)
open LibAccSubXorTop (xsF)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccBlockRule (anyN any_false)

/-- Set coordinate i of J to v. -/
def updN (J : Nat → Nat) (i v : Nat) : Nat → Nat := fun x => cond (Nat.beq x i) v (J x)

/-- Sum of P over J with J 0 = 0, J 1 .. J k in {0,1,2}, J x = 0 beyond. -/
def SJ : Nat → ((Nat → Nat) → Nat) → Nat
  | 0, P => P (fun _ => 0)
  | k + 1, P => SJ k (fun J => P (updN J (k + 1) 0)) + SJ k (fun J => P (updN J (k + 1) 1))
      + SJ k (fun J => P (updN J (k + 1) 2))

theorem SJ_congr : ∀ (k : Nat) (P Q : (Nat → Nat) → Nat), (∀ J, P J = Q J) → SJ k P = SJ k Q
  | 0, P, Q, h => h _
  | k + 1, P, Q, h => by
    show SJ k (fun J => P (updN J (k + 1) 0)) + SJ k (fun J => P (updN J (k + 1) 1))
      + SJ k (fun J => P (updN J (k + 1) 2)) = SJ k (fun J => Q (updN J (k + 1) 0))
      + SJ k (fun J => Q (updN J (k + 1) 1)) + SJ k (fun J => Q (updN J (k + 1) 2))
    rw [SJ_congr k _ (fun J => Q (updN J (k + 1) 0)) (fun J => h _),
      SJ_congr k _ (fun J => Q (updN J (k + 1) 1)) (fun J => h _),
      SJ_congr k _ (fun J => Q (updN J (k + 1) 2)) (fun J => h _)]

theorem SJ_const (c : Nat) : ∀ k, SJ k (fun _ => c) = 3 ^ k * c
  | 0 => by show c = 1 * c; rw [Nat.one_mul]
  | k + 1 => by
    show SJ k (fun _ => c) + SJ k (fun _ => c) + SJ k (fun _ => c) = 3 ^ (k + 1) * c
    rw [SJ_const c k, Nat.pow_succ]
    generalize 3 ^ k = A
    lib_nat

theorem SJ_add : ∀ (k : Nat) (P Q : (Nat → Nat) → Nat), SJ k (fun J => P J + Q J) = SJ k P + SJ k Q
  | 0, _, _ => rfl
  | k + 1, P, Q => by
    show SJ k (fun J => P (updN J (k + 1) 0) + Q (updN J (k + 1) 0))
      + SJ k (fun J => P (updN J (k + 1) 1) + Q (updN J (k + 1) 1))
      + SJ k (fun J => P (updN J (k + 1) 2) + Q (updN J (k + 1) 2))
      = SJ k (fun J => P (updN J (k + 1) 0)) + SJ k (fun J => P (updN J (k + 1) 1))
        + SJ k (fun J => P (updN J (k + 1) 2)) + (SJ k (fun J => Q (updN J (k + 1) 0))
        + SJ k (fun J => Q (updN J (k + 1) 1)) + SJ k (fun J => Q (updN J (k + 1) 2)))
    rw [SJ_add k, SJ_add k, SJ_add k]
    generalize SJ k (fun J => P (updN J (k + 1) 0)) = a1
    generalize SJ k (fun J => P (updN J (k + 1) 1)) = a2
    generalize SJ k (fun J => P (updN J (k + 1) 2)) = a3
    generalize SJ k (fun J => Q (updN J (k + 1) 0)) = b1
    generalize SJ k (fun J => Q (updN J (k + 1) 1)) = b2
    generalize SJ k (fun J => Q (updN J (k + 1) 2)) = b3
    lib_nat

theorem SJ_gsum (k : Nat) (P : Nat → (Nat → Nat) → Nat) : ∀ t,
    SJ k (fun J => gsum (fun g => P g J) t) = gsum (fun g => SJ k (P g)) t
  | 0 => by
    show SJ k (fun _ => 0) = 0
    rw [SJ_const 0 k, Nat.mul_zero]
  | t + 1 => by
    show SJ k (fun J => gsum (fun g => P g J) t + P t J) = gsum (fun g => SJ k (P g)) t + SJ k (P t)
    rw [SJ_add k, SJ_gsum k P t]

/-- Good J: values below 3, J 0 = 0. -/
def Good (J : Nat → Nat) : Prop := (∀ i, J i < 3) ∧ J 0 = 0

theorem good_upd (J : Nat → Nat) (k v : Nat) (hv : v < 3) (hJ : Good J) : Good (updN J (k + 1) v) := by
  refine ⟨fun i => ?_, ?_⟩
  · show cond (Nat.beq i (k + 1)) v (J i) < 3
    cases Nat.beq i (k + 1)
    · exact hJ.1 i
    · exact hv
  · show cond (Nat.beq 0 (k + 1)) v (J 0) = 0
    exact hJ.2

theorem SJ_mono : ∀ (k : Nat) (P Q : (Nat → Nat) → Nat), (∀ J, Good J → P J ≤ Q J) → SJ k P ≤ SJ k Q
  | 0, P, Q, h => h _ ⟨fun _ => (Nat.succ_pos 2 : 0 < 3), rfl⟩
  | k + 1, P, Q, h => by
    have m : ∀ v, v < 3 → SJ k (fun J => P (updN J (k + 1) v)) ≤ SJ k (fun J => Q (updN J (k + 1) v)) :=
      fun v hv => SJ_mono k _ _ (fun J hJ => h _ (good_upd J k v hv hJ))
    exact Nat.add_le_add (Nat.add_le_add (m 0 (by decide)) (m 1 (by decide))) (m 2 (by decide))

/-- J avoids c on the first n coordinates. -/
def av (J : Nat → Nat) (c : Nat → F4) (n : Nat) : Bool := !anyN (fun i => beqF (pw (J i)) (c i)) n

theorem anyN_upd (J : Nat → Nat) (c : Nat → F4) (i v : Nat) : ∀ n, n ≤ i →
    anyN (fun x => beqF (pw (updN J i v x)) (c x)) n = anyN (fun x => beqF (pw (J x)) (c x)) n
  | 0, _ => rfl
  | n + 1, h => by
    show (anyN (fun x => beqF (pw (updN J i v x)) (c x)) n || beqF (pw (updN J i v n)) (c n))
      = (anyN (fun x => beqF (pw (J x)) (c x)) n || beqF (pw (J n)) (c n))
    have e : updN J i v n = J n := by
      show cond (Nat.beq n i) v (J n) = J n
      rw [LibAccMod2Affine.beq_ne (fun e => absurd h (by rw [e]; exact Nat.not_succ_le_self i))]
      rfl
    rw [anyN_upd J c i v n (Nat.le_of_succ_le h), e]

theorem av_step (J : Nat → Nat) (c : Nat → F4) (k v : Nat) :
    av (updN J (k + 1) v) c (k + 2) = (av J c (k + 1) && !beqF (pw v) (c (k + 1))) := by
  show (!(anyN (fun x => beqF (pw (updN J (k + 1) v x)) (c x)) (k + 1)
      || beqF (pw (updN J (k + 1) v (k + 1))) (c (k + 1))))
    = (!anyN (fun i => beqF (pw (J i)) (c i)) (k + 1) && !beqF (pw v) (c (k + 1)))
  have e : updN J (k + 1) v (k + 1) = v := by
    show cond (Nat.beq (k + 1) (k + 1)) v (J (k + 1)) = v
    rw [LibMod.beq_self]; rfl
  rw [anyN_upd J c (k + 1) v (k + 1) (Nat.le_refl _), e]
  cases anyN (fun i => beqF (pw (J i)) (c i)) (k + 1) <;> cases beqF (pw v) (c (k + 1)) <;> rfl

theorem ind_and (a b : Bool) : ind (a && b) = cond b (ind a) 0 := by cases a <;> cases b <;> rfl

theorem SJ_avoid (c : Nat → F4) (hc : ∀ i, c i = .o ∨ c i = .w ∨ c i = .w2) : ∀ k,
    SJ k (fun J => ind (av J c (k + 1))) ≤ 2 ^ k
  | 0 => by
    show ind (av (fun _ => 0) c 1) ≤ 1
    cases av (fun _ => 0) c 1 <;> decide
  | k + 1 => by
    have r : ∀ v, SJ k (fun J => ind (av (updN J (k + 1) v) c (k + 2)))
        = cond (!beqF (pw v) (c (k + 1))) (SJ k (fun J => ind (av J c (k + 1)))) 0 := fun v => by
      rw [SJ_congr k _ (fun J => cond (!beqF (pw v) (c (k + 1))) (ind (av J c (k + 1))) 0)
        (fun J => by rw [av_step, ind_and])]
      cases (!beqF (pw v) (c (k + 1)))
      · show SJ k (fun _ => 0) = 0
        rw [SJ_const 0 k, Nat.mul_zero]
      · rfl
    show SJ k (fun J => ind (av (updN J (k + 1) 0) c (k + 2))) + SJ k (fun J => ind (av (updN J (k + 1) 1) c (k + 2)))
      + SJ k (fun J => ind (av (updN J (k + 1) 2) c (k + 2))) ≤ 2 ^ (k + 1)
    rw [r, r, r, Nat.pow_succ]
    have ih := SJ_avoid c hc k
    generalize SJ k (fun J => ind (av J c (k + 1))) = A at ih ⊢
    have two : A + A ≤ 2 ^ k * 2 := by
      have := Nat.add_le_add ih ih
      exact Nat.le_trans this (by rw [Nat.mul_two]; exact Nat.le_refl _)
    match hc (k + 1) with
    | Or.inl e => rw [e]; exact Nat.le_trans (by show 0 + A + A ≤ A + A; rw [Nat.zero_add]; exact Nat.le_refl _) two
    | Or.inr (Or.inl e) => rw [e]; exact Nat.le_trans (by show A + 0 + A ≤ A + A; rw [Nat.add_zero]; exact Nat.le_refl _) two
    | Or.inr (Or.inr e) => rw [e]; exact two

/-- XOR of functions under the functional. -/
def sumF (v : Nat → F4) : Nat → F4
  | 0 => .z
  | t + 1 => add (sumF v t) (v t)

theorem Lf_xs (J : Nat → Nat) (m : Nat) (F : Nat → (Nat → Bool) → Bool) : ∀ t,
    Lf J m (xsF F t) = sumF (fun g => Lf J m (F g)) t
  | 0 => Lf_congr J m _ (fun _ => false) (fun _ => rfl) |>.trans (Lf_false J m)
  | t + 1 => by
    rw [Lf_congr J m (xsF F (t + 1)) (fun y => xor (xsF F t y) (F t y)) (fun _ => rfl), Lf_xor, Lf_xs J m F t]
    rfl

theorem sum_nz (v : Nat → F4) : ∀ t, sumF v t ≠ .z → ∃ g, g < t ∧ v g ≠ .z
  | 0, h => absurd rfl h
  | t + 1, h => by
    cases e : v t
    · have h' : sumF v t ≠ .z := fun e2 => h (by show add (sumF v t) (v t) = .z; rw [e2, e]; rfl)
      obtain ⟨g, hg, vg⟩ := sum_nz v t h'
      exact ⟨g, Nat.lt_succ_of_lt hg, vg⟩
    all_goals exact ⟨t, Nat.lt_succ_self t, by rw [e]; exact fun x => F4.noConfusion x⟩

theorem andB_true : ∀ (k : Nat) (y : Nat → Bool), andB k y = true → ∀ i, i < k → y i = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, y, h, i, hi => by
    have h' : (andB k y && y k) = true := h
    cases e1 : andB k y
    · rw [e1] at h'; exact absurd h' (fun x => Bool.noConfusion x)
    · rw [e1] at h'
      match Nat.lt_or_ge i k with
      | Or.inl l => exact andB_true k y e1 i l
      | Or.inr g =>
        have ei : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) g
        rw [ei]; exact h'

theorem xs_congr (F : Nat → (Nat → Bool) → Bool) (y y' : Nat → Bool) (h : ∀ g, F g y = F g y') :
    ∀ t, xsF F t y = xsF F t y'
  | 0 => rfl
  | t + 1 => by
    show xor (xsF F t y) (F t y) = xor (xsF F t y') (F t y')
    rw [xs_congr F y y' h t, h t]

/-- The circuit. -/
def circ (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (m t : Nat) (y : Nat → Bool) : Bool :=
  xsF (fun g y => h g (md 3 (sw (a g) y m))) t y

/-- A separating circuit is a constant XOR AND. -/
theorem sep_xor (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (m t : Nat)
    (hsep : ∀ y, andB m y = false → circ h a m t y ≠ circ h a m t (fun _ => true)) :
    ∀ y, circ h a m t y = xor (!circ h a m t (fun _ => true)) (andB m y) := by
  intro y
  cases e : andB m y
  · have hn := hsep y e
    cases e2 : circ h a m t (fun _ => true)
    · rw [e2] at hn
      cases e3 : circ h a m t y
      · exact absurd e3 hn
      · rfl
    · rw [e2] at hn
      cases e3 : circ h a m t y
      · rfl
      · exact absurd e3 hn
  · have all := andB_true m y e
    have c : circ h a m t y = circ h a m t (fun _ => true) :=
      xs_congr _ y (fun _ => true) (fun g => by
        show h g (md 3 (sw (a g) y m)) = h g (md 3 (sw (a g) (fun _ => true) m))
        rw [sw_congr (a g) y (fun _ => true) m (fun i hi => all i hi)]) t
    rw [c]
    cases circ h a m t (fun _ => true) <;> rfl

theorem any0 (g : Nat → Bool) (h0 : g 0 = true) : ∀ n, anyN g (n + 1) = true
  | 0 => by show (anyN g 0 || g 0) = true; rw [h0]; rfl
  | n + 1 => by
    show (anyN g (n + 1) || g (n + 1)) = true
    rw [any0 g h0 n]; rfl

theorem le_gsum (f : Nat → Nat) : ∀ t g, g < t → f g ≤ gsum f t
  | 0, g, hg => absurd hg (Nat.not_lt_zero g)
  | t + 1, g, hg => by
    show f g ≤ gsum f t + f t
    match Nat.lt_or_ge g t with
    | Or.inl l => exact Nat.le_trans (le_gsum f t g l) (Nat.le_add_right _ _)
    | Or.inr ge =>
      have e : g = t := Nat.le_antisymm (Nat.le_of_lt_succ hg) ge
      rw [e]; exact Nat.le_add_left _ _

/-- Each good J is avoided by some gate with j = 1 or j = 2. -/
theorem cover (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (k t : Nat)
    (hsep : ∀ y, andB (k + 1) y = false → circ h a (k + 1) t y ≠ circ h a (k + 1) t (fun _ => true))
    (J : Nat → Nat) (hJ : Good J) :
    1 ≤ gsum (fun g => ind (av J (fun i => pw (2 * 1 * a g i)) (k + 1))
      + ind (av J (fun i => pw (2 * 2 * a g i)) (k + 1))) t := by
  have one : Lf J (k + 1) (circ h a (k + 1) t) = .o := by
    rw [Lf_congr J (k + 1) _ _ (sep_xor h a (k + 1) t hsep)]
    rw [Lf_xor J (k + 1) (fun _ => !circ h a (k + 1) t (fun _ => true)) (andB (k + 1)), Lf_and]
    cases (!circ h a (k + 1) t (fun _ => true))
    · rw [Lf_false]; rfl
    · rw [Lf_true J hJ.2 k]; rfl
  have nz : sumF (fun g => Lf J (k + 1) (fun y => h g (md 3 (sw (a g) y (k + 1))))) t ≠ .z := by
    rw [← Lf_xs]
    show Lf J (k + 1) (circ h a (k + 1) t) ≠ .z
    rw [one]; exact fun x => F4.noConfusion x
  obtain ⟨g, hg, vg⟩ := sum_nz _ t nz
  have k0 : killB J (a g) (k + 1) 0 = true := any0 _ (by
    show beqF (pw (J 0)) (pw (2 * 0 * a g 0)) = true
    rw [hJ.2, Nat.mul_zero, Nat.zero_mul]; exact beqF_self _) k
  refine Nat.le_trans ?_ (le_gsum _ t g hg)
  cases e1 : killB J (a g) (k + 1) 1
  · have a1 : av J (fun i => pw (2 * 1 * a g i)) (k + 1) = true := by
      show (!killB J (a g) (k + 1) 1) = true
      rw [e1]; rfl
    rw [a1]; exact Nat.le_add_right _ _
  · cases e2 : killB J (a g) (k + 1) 2
    · have a2 : av J (fun i => pw (2 * 2 * a g i)) (k + 1) = true := by
        show (!killB J (a g) (k + 1) 2) = true
        rw [e2]; rfl
      rw [a2]; exact Nat.le_add_left _ _
    · exact absurd (gate_zeroB J (h g) (a g) (k + 1) (fun i _ => hJ.1 i) k0 e1 e2) vg

/-- **m2m3_and: a MOD_2 of t MOD_3 gates separating AND_(k+1) has 3^k <= t * (2 * 2^k).** -/
theorem m2m3_and (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (k t : Nat)
    (hsep : ∀ y, andB (k + 1) y = false → circ h a (k + 1) t y ≠ circ h a (k + 1) t (fun _ => true)) :
    3 ^ k ≤ t * (2 * 2 ^ k) := by
  have s1 : SJ k (fun _ => 1) ≤ SJ k (fun J => gsum (fun g => ind (av J (fun i => pw (2 * 1 * a g i)) (k + 1))
      + ind (av J (fun i => pw (2 * 2 * a g i)) (k + 1))) t) :=
    SJ_mono k _ _ (fun J hJ => cover h a k t hsep J hJ)
  rw [SJ_const 1 k, Nat.mul_one, SJ_gsum] at s1
  refine Nat.le_trans s1 ?_
  have b : ∀ g, SJ k (fun J => ind (av J (fun i => pw (2 * 1 * a g i)) (k + 1))
      + ind (av J (fun i => pw (2 * 2 * a g i)) (k + 1))) ≤ 2 * 2 ^ k := fun g => by
    rw [SJ_add]
    exact Nat.le_trans (Nat.add_le_add (SJ_avoid _ (fun i => pw_cases (2 * 1 * a g i)) k)
      (SJ_avoid _ (fun i => pw_cases (2 * 2 * a g i)) k)) (Nat.le_of_eq (Nat.two_mul _).symm)
  refine Nat.le_trans (LibAccHashAvg.gsum_le _ (fun _ => 2 * 2 ^ k) t (fun g _ => b g)) ?_
  rw [LibAccHashCnt.gsum_const]
  exact Nat.le_refl _

end LibAccM2M3And

#print axioms LibAccM2M3And.updN
#print axioms LibAccM2M3And.SJ
#print axioms LibAccM2M3And.SJ_congr
#print axioms LibAccM2M3And.SJ_const
#print axioms LibAccM2M3And.SJ_add
#print axioms LibAccM2M3And.SJ_gsum
#print axioms LibAccM2M3And.Good
#print axioms LibAccM2M3And.good_upd
#print axioms LibAccM2M3And.SJ_mono
#print axioms LibAccM2M3And.av
#print axioms LibAccM2M3And.anyN_upd
#print axioms LibAccM2M3And.av_step
#print axioms LibAccM2M3And.ind_and
#print axioms LibAccM2M3And.SJ_avoid
#print axioms LibAccM2M3And.sumF
#print axioms LibAccM2M3And.Lf_xs
#print axioms LibAccM2M3And.sum_nz
#print axioms LibAccM2M3And.andB_true
#print axioms LibAccM2M3And.xs_congr
#print axioms LibAccM2M3And.circ
#print axioms LibAccM2M3And.sep_xor
#print axioms LibAccM2M3And.any0
#print axioms LibAccM2M3And.le_gsum
#print axioms LibAccM2M3And.cover
#print axioms LibAccM2M3And.m2m3_and
