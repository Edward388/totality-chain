/-
  lib/acc/AccMarkov.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3c, step c3d1):
  counting tools for the plane argument. Markov: the number of x with e x ≥ T, times T, is at most the sum of e
  (markov). Union bound (cnt_or), monotonicity (cnt_mono), complement (cnt_compl), count of a test true everywhere
  (cnt_all), a count is at most the length (cnt_le), and double counting over pairs (cnt_pairs: counting a test on
  all pairs from xs × ys equals the sum over x of the counts over ys).
    ind, cntB_cons, markov, ind_or, cnt_or, cnt_mono, cnt_compl, cnt_all, cnt_le, pairsL, cnt_app, cnt_mapP, cnt_pairs, len_pairsL, sumN_mono
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRowCol

namespace LibAccMarkov
open LibAccMajVote

section
variable {X : Type}

def ind (b : Bool) : Nat := match b with | true => 1 | false => 0

theorem cntB_cons (c : X → Bool) (x : X) (l : List X) : cntB c (x :: l) = ind (c x) + cntB c l := rfl

/-- **Markov's inequality for counts.** -/
theorem markov (e : X → Nat) (T : Nat) : ∀ l : List X,
    cntB (fun x => Nat.ble T (e x)) l * T ≤ sumN e l
  | [] => by show 0 * T ≤ 0; rw [Nat.zero_mul]; exact Nat.le_refl 0
  | x :: l => by
    show (ind (Nat.ble T (e x)) + cntB (fun x => Nat.ble T (e x)) l) * T ≤ e x + sumN e l
    have ih := markov e T l
    have h0 : ind (Nat.ble T (e x)) * T ≤ e x := by
      cases h : Nat.ble T (e x) with
      | true => exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul T)) (Nat.le_of_ble_eq_true h)
      | false => exact Nat.le_trans (Nat.le_of_eq (Nat.zero_mul T)) (Nat.zero_le _)
    have e : (ind (Nat.ble T (e x)) + cntB (fun x => Nat.ble T (e x)) l) * T =
        ind (Nat.ble T (e x)) * T + cntB (fun x => Nat.ble T (e x)) l * T := by
      generalize ind (Nat.ble T (e x)) = a; generalize cntB (fun x => Nat.ble T (e x)) l = b; lib_nat
    exact Nat.le_trans (Nat.le_of_eq e) (Nat.add_le_add h0 ih)

theorem ind_or (a b : Bool) : ind (a || b) ≤ ind a + ind b := by
  cases a <;> cases b <;> decide

/-- **Union bound.** -/
theorem cnt_or (a b : X → Bool) : ∀ l : List X, cntB (fun x => a x || b x) l ≤ cntB a l + cntB b l
  | [] => Nat.le_refl _
  | x :: l => by
    show ind (a x || b x) + cntB (fun x => a x || b x) l ≤ (ind (a x) + cntB a l) + (ind (b x) + cntB b l)
    have h := Nat.add_le_add (ind_or (a x) (b x)) (cnt_or a b l)
    refine Nat.le_trans h (Nat.le_of_eq ?_)
    generalize ind (a x) = p; generalize ind (b x) = q; generalize cntB a l = r; generalize cntB b l = s
    exact Nat.add_add_add_comm p q r s

theorem cnt_mono (a b : X → Bool) (h : ∀ x, a x = true → b x = true) : ∀ l : List X, cntB a l ≤ cntB b l
  | [] => Nat.le_refl _
  | x :: l => by
    show ind (a x) + cntB a l ≤ ind (b x) + cntB b l
    refine Nat.add_le_add ?_ (cnt_mono a b h l)
    cases ha : a x with
    | false => exact Nat.zero_le _
    | true => rw [h x ha]; exact Nat.le_refl _

theorem cnt_compl (a : X → Bool) : ∀ l : List X, cntB a l + cntB (fun x => !(a x)) l = l.length
  | [] => rfl
  | x :: l => by
    show (ind (a x) + cntB a l) + (ind (!(a x)) + cntB (fun x => !(a x)) l) = l.length + 1
    have ih := cnt_compl a l
    have e : ind (a x) + ind (!(a x)) = 1 := by cases a x <;> rfl
    generalize ind (a x) = p at e ⊢
    generalize ind (!(a x)) = q at e ⊢
    rw [← ih, ← e]
    generalize cntB a l = r; generalize cntB (fun x => !(a x)) l = s
    rw [Nat.add_add_add_comm p r q s, Nat.add_comm p q, Nat.add_comm (q + p), Nat.add_comm q p]

theorem cnt_all (a : X → Bool) : ∀ l : List X, (∀ x, x ∈ l → a x = true) → cntB a l = l.length
  | [], _ => rfl
  | x :: l, h => by
    show ind (a x) + cntB a l = l.length + 1
    rw [h x (List.Mem.head _), cnt_all a l (fun y hy => h y (List.Mem.tail _ hy))]
    exact Nat.add_comm _ _

theorem cnt_le (a : X → Bool) (l : List X) : cntB a l ≤ l.length := by
  have h := cnt_compl a l
  rw [← h]; exact Nat.le_add_right _ _

theorem sumN_mono (e f : X → Nat) (h : ∀ x, e x ≤ f x) : ∀ l : List X, sumN e l ≤ sumN f l
  | [] => Nat.le_refl _
  | x :: l => Nat.add_le_add (h x) (sumN_mono e f h l)

end

section
variable {X Y : Type}

/-- All pairs. -/
def pairsL (ys : List Y) : List X → List (X × Y)
  | [] => []
  | x :: xs => ys.map (fun y => (x, y)) ++ pairsL ys xs

theorem cnt_app (c : X → Bool) : ∀ l1 l2 : List X, cntB c (l1 ++ l2) = cntB c l1 + cntB c l2
  | [], l2 => (Nat.zero_add _).symm
  | x :: l1, l2 => by
    show ind (c x) + cntB c (l1 ++ l2) = (ind (c x) + cntB c l1) + cntB c l2
    rw [cnt_app c l1 l2, Nat.add_assoc]

theorem cnt_mapP (c : X × Y → Bool) (x : X) : ∀ ys : List Y, cntB c (ys.map (fun y => (x, y))) = cntB (fun y => c (x, y)) ys
  | [] => rfl
  | y :: ys => by
    show ind (c (x, y)) + cntB c (ys.map (fun y => (x, y))) = ind (c (x, y)) + cntB (fun y => c (x, y)) ys
    rw [cnt_mapP c x ys]

/-- **Double counting over pairs.** -/
theorem cnt_pairs (c : X × Y → Bool) (ys : List Y) : ∀ xs : List X,
    cntB c (pairsL ys xs) = sumN (fun x => cntB (fun y => c (x, y)) ys) xs
  | [] => rfl
  | x :: xs => by
    show cntB c (ys.map (fun y => (x, y)) ++ pairsL ys xs) = cntB (fun y => c (x, y)) ys + sumN _ xs
    rw [cnt_app, cnt_mapP, cnt_pairs c ys xs]

theorem len_pairsL (ys : List Y) : ∀ xs : List X, (pairsL ys xs).length = xs.length * ys.length
  | [] => (Nat.zero_mul _).symm
  | x :: xs => by
    have h := cnt_all (fun _ : X × Y => true) (pairsL ys (x :: xs)) (fun _ _ => rfl)
    rw [← h, cnt_pairs]
    have e : ∀ zs : List X, sumN (fun _ => cntB (fun _ : Y => true) ys) zs = zs.length * ys.length := by
      intro zs
      induction zs with
      | nil => exact (Nat.zero_mul _).symm
      | cons z zs ih =>
        show cntB (fun _ : Y => true) ys + sumN _ zs = (zs.length + 1) * ys.length
        rw [ih, cnt_all (fun _ : Y => true) ys (fun _ _ => rfl), Nat.succ_mul, Nat.add_comm]
    exact e (x :: xs)

end

end LibAccMarkov

#print axioms LibAccMarkov.cntB_cons
#print axioms LibAccMarkov.markov
#print axioms LibAccMarkov.ind_or
#print axioms LibAccMarkov.cnt_or
#print axioms LibAccMarkov.cnt_mono
#print axioms LibAccMarkov.cnt_compl
#print axioms LibAccMarkov.cnt_all
#print axioms LibAccMarkov.cnt_le
#print axioms LibAccMarkov.sumN_mono
#print axioms LibAccMarkov.cnt_app
#print axioms LibAccMarkov.cnt_mapP
#print axioms LibAccMarkov.cnt_pairs
#print axioms LibAccMarkov.len_pairsL
