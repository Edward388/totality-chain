/-
  lib/acc/AccEwAvg.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A4a: the averaging step of a greedy
  hitting-set construction. If every function of a family Cs accepts at least a quarter of the ell-bit words, the
  explicit best word bestW (found by a scan of cube ell) is accepted by at least |Cs|/4 of them.
    hitW Cs w        number of C in Cs with C w = true
    sumW, dbl_count  Σ_w hitW Cs w = Σ_C cntT C ws (double counting)
    bestW, best_ge, sum_le_best, best_len   a scan for the word with the most hits; Σ_w f w ≤ |ws|·f (bestW ws)
    len_cube         |cube ell| = 2^ell
    avg_hit          all of Cs dense ⇒ |Cs| ≤ 4·hitW Cs (bestW (cube ell)), and bestW (cube ell) has ell bits
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwHit

namespace LibAccEwAvg
open LibAccEwSplit LibAccEwHit

def bv (b : Bool) : Nat := match b with | true => 1 | false => 0

/-- functions accepting w. -/
def hitW (w : List Bool) : List (List Bool → Bool) → Nat
  | [] => 0
  | C :: Cs => bv (C w) + hitW w Cs

/-- Σ over words. -/
def sumW (f : List Bool → Nat) : List (List Bool) → Nat
  | [] => 0
  | w :: ws => f w + sumW f ws

/-- Σ over functions. -/
def sumC (g : (List Bool → Bool) → Nat) : List (List Bool → Bool) → Nat
  | [] => 0
  | C :: Cs => g C + sumC g Cs

theorem sumW_add (f g : List Bool → Nat) : ∀ ws, sumW (fun w => f w + g w) ws = sumW f ws + sumW g ws
  | [] => rfl
  | w :: ws => by
    show f w + g w + sumW (fun w => f w + g w) ws = f w + sumW f ws + (g w + sumW g ws)
    rw [sumW_add f g ws]
    generalize f w = a; generalize g w = b; generalize sumW f ws = c; generalize sumW g ws = d
    lib_nat

theorem sumW_zero : ∀ ws, sumW (fun _ => 0) ws = 0
  | [] => rfl
  | _ :: ws => by show 0 + sumW (fun _ => 0) ws = 0; rw [sumW_zero ws]

theorem cnt_sum (C : List Bool → Bool) : ∀ ws, cntT C ws = sumW (fun w => bv (C w)) ws
  | [] => rfl
  | w :: ws => by
    show cntT C ws + (match C w with | true => 1 | false => 0) = bv (C w) + sumW (fun w => bv (C w)) ws
    rw [cnt_sum C ws, Nat.add_comm]
    rfl

/-- **Double counting.** -/
theorem dbl_count (ws : List (List Bool)) : ∀ Cs, sumW (fun w => hitW w Cs) ws = sumC (fun C => cntT C ws) Cs
  | [] => sumW_zero ws
  | C :: Cs => by
    show sumW (fun w => bv (C w) + hitW w Cs) ws = cntT C ws + sumC (fun C => cntT C ws) Cs
    rw [sumW_add, dbl_count ws Cs, cnt_sum]

/-- the scan for the best word. -/
def bestW (f : List Bool → Nat) : List (List Bool) → List Bool
  | [] => []
  | [w] => w
  | w :: v :: ws => cond (Nat.ble (f (bestW f (v :: ws))) (f w)) w (bestW f (v :: ws))

theorem le_of_ble_false {a b : Nat} (h : Nat.ble a b = false) : b ≤ a := by
  match Nat.lt_or_ge b a with
  | Or.inl h' => exact Nat.le_of_lt h'
  | Or.inr h' => rw [Nat.ble_eq_true_of_le h'] at h; exact Bool.noConfusion h

theorem best_ge (f : List Bool → Nat) (w v : List Bool) (ws : List (List Bool)) :
    f w ≤ f (bestW f (w :: v :: ws)) ∧ f (bestW f (v :: ws)) ≤ f (bestW f (w :: v :: ws)) := by
  show f w ≤ f (cond (Nat.ble (f (bestW f (v :: ws))) (f w)) w (bestW f (v :: ws))) ∧
    f (bestW f (v :: ws)) ≤ f (cond (Nat.ble (f (bestW f (v :: ws))) (f w)) w (bestW f (v :: ws)))
  cases h : Nat.ble (f (bestW f (v :: ws))) (f w) with
  | true => exact ⟨Nat.le_refl _, Nat.le_of_ble_eq_true h⟩
  | false => exact ⟨le_of_ble_false h, Nat.le_refl _⟩

/-- **The sum is at most the count times the best.** -/
theorem sum_le_best (f : List Bool → Nat) : ∀ ws, sumW f ws ≤ ws.length * f (bestW f ws)
  | [] => by show 0 ≤ 0 * _; rw [Nat.zero_mul]; exact Nat.le_refl 0
  | [w] => by
    show f w + 0 ≤ (0 + 1) * f w
    rw [Nat.add_zero, Nat.zero_add, Nat.one_mul]; exact Nat.le_refl _
  | w :: v :: ws => by
    have ⟨h1, h2⟩ := best_ge f w v ws
    have ih := sum_le_best f (v :: ws)
    show f w + sumW f (v :: ws) ≤ ((v :: ws).length + 1) * f (bestW f (w :: v :: ws))
    rw [Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add (Nat.le_trans ih (Nat.mul_le_mul_left _ h2)) h1

theorem best_len (f : List Bool → Nat) (ell : Nat) : ∀ ws, AllLen ell ws → ws ≠ [] → (bestW f ws).length = ell
  | [], _, h => absurd rfl h
  | [_], ⟨hw, _⟩, _ => hw
  | w :: v :: ws, ⟨hw, hr⟩, _ => by
    show (cond (Nat.ble (f (bestW f (v :: ws))) (f w)) w (bestW f (v :: ws))).length = ell
    cases Nat.ble (f (bestW f (v :: ws))) (f w) with
    | true => exact hw
    | false => exact best_len f ell (v :: ws) hr (fun h => nomatch h)

theorem len_consL (b : Bool) : ∀ l, (consL b l).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_consL b l)

theorem len_cube : ∀ ell, (cube ell).length = 2 ^ ell
  | 0 => rfl
  | ell + 1 => by
    show (consL false (cube ell) ++ consL true (cube ell)).length = 2 ^ ell * 2
    rw [LibAccCodeCost.len_app, len_consL, len_consL, len_cube ell]
    generalize 2 ^ ell = P
    lib_nat

theorem all_consL (b : Bool) (ell : Nat) : ∀ l, AllLen ell l → AllLen (ell + 1) (consL b l)
  | [], _ => trivial
  | _ :: l, ⟨h, hl⟩ => ⟨congrArg (· + 1) h, all_consL b ell l hl⟩

theorem all_app (ell : Nat) : ∀ a b, AllLen ell a → AllLen ell b → AllLen ell (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ⟨h, ha⟩, hb => ⟨h, all_app ell a b ha hb⟩

theorem all_cube : ∀ ell, AllLen ell (cube ell)
  | 0 => ⟨rfl, trivial⟩
  | ell + 1 => all_app _ _ _ (all_consL false ell _ (all_cube ell)) (all_consL true ell _ (all_cube ell))

theorem cube_ne (ell : Nat) : cube ell ≠ [] := fun h => by
  have e := len_cube ell
  rw [h] at e
  exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le (LibAccSatParam.one_le_two_pow ell) (Nat.le_of_eq e.symm))

/-- every function of the list is dense. -/
def AllDense (ell : Nat) : List (List Bool → Bool) → Prop
  | [] => True
  | C :: Cs => Dense C ell ∧ AllDense ell Cs

theorem dense_sum (ell : Nat) : ∀ Cs, AllDense ell Cs → Cs.length * 2 ^ ell ≤ 4 * sumC (fun C => cntT C (cube ell)) Cs
  | [], _ => by show 0 * 2 ^ ell ≤ _; rw [Nat.zero_mul]; exact Nat.zero_le _
  | C :: Cs, ⟨h, hs⟩ => by
    show (Cs.length + 1) * 2 ^ ell ≤ 4 * (cntT C (cube ell) + sumC (fun C => cntT C (cube ell)) Cs)
    rw [Nat.succ_mul, Nat.mul_add, Nat.add_comm (4 * cntT C (cube ell))]
    exact Nat.add_le_add (dense_sum ell Cs hs) h

/-- **Averaging: the best word hits a quarter of the dense family.** -/
theorem avg_hit (ell : Nat) (Cs : List (List Bool → Bool)) (h : AllDense ell Cs) :
    Cs.length ≤ 4 * hitW (bestW (fun w => hitW w Cs) (cube ell)) Cs ∧
      (bestW (fun w => hitW w Cs) (cube ell)).length = ell := by
  refine ⟨?_, best_len _ ell _ (all_cube ell) (cube_ne ell)⟩
  have h1 := dense_sum ell Cs h
  rw [← dbl_count] at h1
  have h2 := sum_le_best (fun w => hitW w Cs) (cube ell)
  rw [len_cube] at h2
  have h3 : Cs.length * 2 ^ ell ≤ 4 * hitW (bestW (fun w => hitW w Cs) (cube ell)) Cs * 2 ^ ell := by
    refine Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left 4 h2) (Nat.le_of_eq ?_))
    generalize hitW (bestW (fun w => hitW w Cs) (cube ell)) Cs = X
    generalize 2 ^ ell = P
    lib_nat
  exact Nat.le_of_mul_le_mul_right h3 (LibAccSatParam.one_le_two_pow ell)

end LibAccEwAvg

#print axioms LibAccEwAvg.sumW_add
#print axioms LibAccEwAvg.sumW_zero
#print axioms LibAccEwAvg.cnt_sum
#print axioms LibAccEwAvg.dbl_count
#print axioms LibAccEwAvg.le_of_ble_false
#print axioms LibAccEwAvg.best_ge
#print axioms LibAccEwAvg.sum_le_best
#print axioms LibAccEwAvg.best_len
#print axioms LibAccEwAvg.len_consL
#print axioms LibAccEwAvg.len_cube
#print axioms LibAccEwAvg.all_consL
#print axioms LibAccEwAvg.all_app
#print axioms LibAccEwAvg.all_cube
#print axioms LibAccEwAvg.cube_ne
#print axioms LibAccEwAvg.dense_sum
#print axioms LibAccEwAvg.avg_hit
