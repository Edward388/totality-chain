/-
  lib/acc/AccGreedyR.lean — T46 shared library, P vs NP cell 5' (round 1297, greedy selection for any conflict test).
  greedyR cf k l picks items of l pairwise without conflict (pw_greedyR: for each picked p, cf p q = false for every
  later picked q). len_greedyR: if cf is reflexive and every item of l conflicts with at most K items of l, then
  l.length <= (K + 1) * (greedyR cf k l).length. The relation-generic form of AccIndepGreedy (used for units).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIndepGreedy
namespace LibAccGreedyR
open LibAccIndepGreedy (cnt filt AllP allP_filt allP_filt_f allP_mono cnt_filt_le len_filt)

def greedyR (cf : Nat → Nat → Bool) : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, p :: l => p :: greedyR cf k (filt (fun q => !cf p q) l)

/-- Pairwise without conflict, in list order. -/
def PWR (cf : Nat → Nat → Bool) : List Nat → Prop
  | [] => True
  | p :: l => AllP (fun q => cf p q = false) l ∧ PWR cf l

theorem allP_greedyR {P : Nat → Prop} (cf : Nat → Nat → Bool) : ∀ (k : Nat) (l : List Nat), AllP P l →
    AllP P (greedyR cf k l)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | k + 1, _ :: l, h => ⟨h.1, allP_greedyR cf k _ (allP_filt _ l h.2)⟩

theorem not_true {b : Bool} (h : (!b) = true) : b = false := by cases b; rfl; exact Bool.noConfusion h

theorem pw_greedyR (cf : Nat → Nat → Bool) : ∀ (k : Nat) (l : List Nat), PWR cf (greedyR cf k l)
  | 0, _ => trivial
  | _ + 1, [] => trivial
  | k + 1, _ :: l => ⟨allP_mono (fun _ h => not_true h) _ (allP_greedyR cf k _ (allP_filt_f _ l)), pw_greedyR cf k _⟩

theorem len_greedyR (cf : Nat → Nat → Bool) (hr : ∀ p, cf p p = true) (K : Nat) : ∀ (k : Nat) (l : List Nat), l.length ≤ k →
    AllP (fun p => cnt (cf p) l ≤ K) l → l.length ≤ (K + 1) * (greedyR cf k l).length
  | 0, [], _, _ => Nat.zero_le _
  | 0, _ :: _, hk, _ => absurd hk (Nat.not_succ_le_zero _)
  | _ + 1, [], _, _ => Nat.zero_le _
  | k + 1, p :: l, hk, h => by
    have h1 : cnt (cf p) (p :: l) = cnt (cf p) l + 1 := by show cond (cf p p) _ _ = _; rw [hr]; rfl
    have hc : cnt (cf p) l + 1 ≤ K := h1 ▸ h.1
    have lf := len_filt (cf p) l
    have hk' : (filt (fun q => !cf p q) l).length ≤ k :=
      Nat.le_trans (Nat.le.intro lf) (Nat.le_of_succ_le_succ hk)
    have hb : AllP (fun q => cnt (cf q) (filt (fun q => !cf p q) l) ≤ K) (filt (fun q => !cf p q) l) :=
      allP_filt _ l (allP_mono (fun q hq => Nat.le_trans (cnt_filt_le _ _ l)
        (Nat.le_trans (show cnt (cf q) l ≤ cnt (cf q) (p :: l) by
          show cnt (cf q) l ≤ cond (cf q p) _ _; cases cf q p
          · exact Nat.le_refl _
          · exact Nat.le_succ _) hq)) l h.2)
    have ih := len_greedyR cf hr K k _ hk' hb
    show l.length + 1 ≤ (K + 1) * ((greedyR cf k (filt (fun q => !cf p q) l)).length + 1)
    rw [← lf]
    generalize (filt (fun q => !cf p q) l).length = a at *
    generalize (greedyR cf k (filt (fun q => !cf p q) l)).length = b at *
    generalize cnt (cf p) l = c at *
    have : a + c + 1 ≤ (K + 1) * b + K := by
      have := Nat.add_le_add ih hc
      exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) this
    exact Nat.le_trans this (Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq (by lib_nat)))

end LibAccGreedyR

#print axioms LibAccGreedyR.allP_greedyR
#print axioms LibAccGreedyR.not_true
#print axioms LibAccGreedyR.pw_greedyR
#print axioms LibAccGreedyR.len_greedyR
