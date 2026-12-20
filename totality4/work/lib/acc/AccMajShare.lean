/-
  lib/acc/AccMajShare.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B2): more than half of the seeds
  are good. For a fixed input, if every gate of a layer is AllRare and 2G < p^t (G gates), the union bound leaves fewer
  than half of the p^(n t) seed tuples bad, so the good tuples are more than half: the hypothesis of the top majority
  (AccTopMaj.maj_correct) when the copies run over the seed tuples.
    anyI_le_one      anyI Bs s ≤ 1
    cntT_compl       P ≤ 1 pointwise  ⇒  #P + #(1 - P) = p^(n t)
    bad_half         AllRare, 2G < p^t  ⇒  2 · #bad < p^(n t)
    good_major       AllRare, 2G < p^t  ⇒  p^(n t) < 2 · #good
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGoodSeed

namespace LibAccMajShare
open LibAccRSCount LibAccRSRounds LibAccUnion LibAccGoodSeed

theorem anyI_le_one {α : Type} : ∀ (Bs : List (α → Nat)) (s : α), anyI Bs s ≤ 1
  | [], _ => Nat.zero_le 1
  | B :: Bs, s => by
    show (match B s with | 0 => anyI Bs s | _ + 1 => 1) ≤ 1
    cases B s with
    | zero => exact anyI_le_one Bs s
    | succ _ => exact Nat.le_refl 1

theorem add_sub_one : ∀ {x : Nat}, x ≤ 1 → x + (1 - x) = 1
  | 0, _ => rfl
  | 1, _ => rfl
  | x + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero x)

theorem cntT_compl (p n t : Nat) (P : List (List Nat) → Nat) (h : ∀ s, P s ≤ 1) :
    cntT p n t P + cntT p n t (fun s => 1 - P s) = p ^ (n * t) := by
  rw [← cntT_add, cntT_congr' p n t (fun s => add_sub_one (h s)), cntT_one]
where
  cntT_congr' (p n : Nat) : ∀ t {P Q : List (List Nat) → Nat}, (∀ a, P a = Q a) → cntT p n t P = cntT p n t Q
    | 0, _, _, h => h []
    | t + 1, _, _, h => cntV_congr p n _ _ (fun a => cntT_congr' p n t (fun as => h (a :: as)))

/-- **Fewer than half of the seed tuples are bad.** -/
theorem bad_half {p : Nat} (hp : 0 < p) (n t : Nat) (Bs : List (List (List Nat) → Nat)) (hr : AllRare p n t Bs)
    (hG : 2 * Bs.length < p ^ t) : 2 * cntT p n t (anyI Bs) < p ^ (n * t) := by
  have h1 := union_rounds p n t Bs hr
  have h2 : 2 * (p ^ t * cntT p n t (anyI Bs)) ≤ 2 * (Bs.length * p ^ (n * t)) := Nat.mul_le_mul_left 2 h1
  have h3 : 2 * Bs.length * p ^ (n * t) < p ^ t * p ^ (n * t) := mul_lt_right hG (pow_pos' hp _)
  have e1 : 2 * (p ^ t * cntT p n t (anyI Bs)) = p ^ t * (2 * cntT p n t (anyI Bs)) := by
    generalize p ^ t = A; generalize cntT p n t (anyI Bs) = C; lib_nat
  have e2 : 2 * (Bs.length * p ^ (n * t)) = 2 * Bs.length * p ^ (n * t) := by
    generalize p ^ (n * t) = Q; generalize Bs.length = L; lib_nat
  rw [e1, e2] at h2
  exact lt_of_mul_lt (Nat.lt_of_le_of_lt h2 h3)

/-- **More than half of the seed tuples are good.** -/
theorem good_major {p : Nat} (hp : 0 < p) (n t : Nat) (Bs : List (List (List Nat) → Nat)) (hr : AllRare p n t Bs)
    (hG : 2 * Bs.length < p ^ t) : p ^ (n * t) < 2 * cntT p n t (fun s => 1 - anyI Bs s) := by
  have hc := cntT_compl p n t (anyI Bs) (anyI_le_one Bs)
  have hb := bad_half hp n t Bs hr hG
  generalize cntT p n t (anyI Bs) = C at hc hb
  generalize cntT p n t (fun s => 1 - anyI Bs s) = D at hc
  rw [← hc] at hb ⊢
  -- 2C < C + D  ⇒  C + D < 2D
  have h1 : C < D := by
    have e : 2 * C = C + C := by lib_nat
    rw [e] at hb
    match Nat.lt_or_ge C D with
    | Or.inl h => exact h
    | Or.inr h => exact (lt_irr (Nat.lt_of_lt_of_le hb (Nat.add_le_add_left h C))).elim
  have e2 : 2 * D = D + D := by lib_nat
  rw [e2]
  exact Nat.add_lt_add_right h1 D

end LibAccMajShare

#print axioms LibAccMajShare.anyI_le_one
#print axioms LibAccMajShare.add_sub_one
#print axioms LibAccMajShare.cntT_compl
#print axioms LibAccMajShare.bad_half
#print axioms LibAccMajShare.good_major
