/-
  lib/acc/AccTopMajS.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, S2 (c) top_maj of window 5), counting
  part: the top majority over all seed lists. With N = Σ over seed lists σ of [o σ] (one 0/1 output per seed list)
  and #Seeds the number of seed lists, majZ #Seeds N = f whenever fewer than half of the seed lists are bad and every
  good seed list (of the right shape) outputs f. Counting is restricted to the seed lists actually enumerated
  (InP: each layer's tuple is a TupB of that layer), so hypotheses are needed only there.
    sumN_mono_lt, cntV_mono_on, cntT_mono_on, InP, cntP_mono_on     monotonicity on the enumerated seeds
    top_maj_gen                                                     majZ (totP Ls) (Σ_σ [o σ]) = f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGoodMajor
import lib.acc.AccTopMaj

namespace LibAccTopMajS
open LibAccMultilin LibAccRSCount LibAccRSRounds LibAccUnion LibAccGoodSeed LibAccRSFail LibAccGoodMajor LibAccTopMaj

theorem sumN_mono_lt {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g
  | 0, _ => Nat.le_refl 0
  | n + 1, h => Nat.add_le_add (sumN_mono_lt n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem cntV_mono_on (p : Nat) : ∀ n {P Q : List Nat → Nat}, (∀ a, VecB p n a → P a ≤ Q a) → cntV p n P ≤ cntV p n Q
  | 0, _, _, h => h [] rfl
  | n + 1, _, _, h => sumN_mono_lt p (fun i hi => cntV_mono_on p n (fun as has => h (i :: as) ⟨hi, has⟩))

theorem cntT_mono_on (p n : Nat) : ∀ t {P Q : List (List Nat) → Nat}, (∀ s, TupB p n t s → P s ≤ Q s) →
    cntT p n t P ≤ cntT p n t Q
  | 0, _, _, h => h [] rfl
  | t + 1, _, _, h => cntV_mono_on p n (fun a ha => cntT_mono_on p n t (fun as has => h (a :: as) ⟨ha, has⟩))

/-- σ is an enumerated seed list: one TupB tuple per layer. -/
def InP : List LB → List (List (List Nat)) → Prop
  | [], σ => σ = []
  | (((p, n, t), _)) :: Ls, σ => match σ with
    | [] => False
    | s :: ss => TupB p n t s ∧ InP Ls ss

theorem cntP_mono_on : ∀ (Ls : List LB) {P Q : List (List (List Nat)) → Nat}, (∀ σ, InP Ls σ → P σ ≤ Q σ) →
    cntP Ls P ≤ cntP Ls Q
  | [], _, _, h => h [] rfl
  | (((p, n, t), _)) :: Ls, _, _, h =>
    cntT_mono_on p n t (fun s hs => cntP_mono_on Ls (fun ss hss => h (s :: ss) ⟨hs, hss⟩))

theorem ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt h)

/-- **top_maj (counting form):** if fewer than half of the seed lists are bad and every good enumerated seed list
    outputs f, the top majority over all seed lists is f. -/
theorem top_maj_gen (Ls : List LB) (o : List (List (List Nat)) → Bool) (f : Bool)
    (hbad : 2 * cntP Ls (badS Ls) < totP Ls) (hgood : ∀ σ, InP Ls σ → badS Ls σ = 0 → o σ = f) :
    majZ (totP Ls) (Int.ofNat (cntP Ls (fun σ => bv (o σ)))) = f := by
  show (!Nat.ble (2 * cntP Ls (fun σ => bv (o σ))) (totP Ls)) = f
  cases f with
  | true =>
    have hp : ∀ σ, InP Ls σ → 1 ≤ bv (o σ) + badS Ls σ := fun σ hσ => by
      cases hb : badS Ls σ with
      | zero => rw [hgood σ hσ hb]; exact Nat.le_refl 1
      | succ m => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_add_left _ _)
    have h1 : totP Ls ≤ cntP Ls (fun σ => bv (o σ)) + cntP Ls (badS Ls) := by
      rw [← cntP_add]; exact cntP_mono_on Ls hp
    have h2 : totP Ls < 2 * cntP Ls (fun σ => bv (o σ)) := by
      generalize cntP Ls (fun σ => bv (o σ)) = O at h1 ⊢
      generalize cntP Ls (badS Ls) = B at h1 hbad
      generalize totP Ls = S at h1 hbad ⊢
      -- S ≤ O + B and 2B < S give S < 2O
      match Nat.lt_or_ge S (2 * O) with
      | Or.inl h => exact h
      | Or.inr h =>
        have h3 : 2 * S ≤ 2 * O + 2 * B := by
          have e : 2 * (O + B) = 2 * O + 2 * B := Nat.mul_add 2 O B
          rw [← e]; exact Nat.mul_le_mul_left 2 h1
        have h4 : 2 * O + 2 * B < S + S := Nat.add_lt_add_of_le_of_lt h hbad
        have e2 : S + S = 2 * S := (Nat.two_mul S).symm
        rw [e2] at h4
        exact absurd (Nat.lt_of_le_of_lt h3 h4) (Nat.lt_irrefl _)
    rw [ble_false h2]; rfl
  | false =>
    have hp : ∀ σ, InP Ls σ → bv (o σ) ≤ badS Ls σ := fun σ hσ => by
      cases hb : badS Ls σ with
      | zero => rw [hgood σ hσ hb]; exact Nat.le_refl 0
      | succ m =>
        cases o σ
        · exact Nat.zero_le _
        · exact Nat.succ_le_succ (Nat.zero_le m)
    have h1 : cntP Ls (fun σ => bv (o σ)) ≤ cntP Ls (badS Ls) := cntP_mono_on Ls hp
    have h2 : 2 * cntP Ls (fun σ => bv (o σ)) ≤ totP Ls :=
      Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) hbad)
    rw [Nat.ble_eq_true_of_le h2]; rfl

end LibAccTopMajS

#print axioms LibAccTopMajS.sumN_mono_lt
#print axioms LibAccTopMajS.cntV_mono_on
#print axioms LibAccTopMajS.cntT_mono_on
#print axioms LibAccTopMajS.cntP_mono_on
#print axioms LibAccTopMajS.ble_false
#print axioms LibAccTopMajS.top_maj_gen
