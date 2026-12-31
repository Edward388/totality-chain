/-
  Line Turing machines → μ-recursive functions. found/TMMu — the register
  program simulating a Turing machine (found/TMSim) uses only registers
  below 20 + 2·(number of states), so Minsky's compilation (found/Minsky3)
  applies: every halting run of a well-formed Turing machine c ⟶ c' is
  computed by the μ-recursive program F (two-counter program of the
  simulation), from the code E s K of any store encoding c to the code of a
  store encoding c' (tm_to_mu).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.TMSim
import found.Minsky3

namespace Found

namespace TMMu

open RC TMR TMS Mk RM Rec CT3

section
variable {K : Nat}

theorem u_clear {r : Nat} (h : r < K) : Uses K (clear r) := (⟨h, h⟩ : r < K ∧ r < K)
theorem u_mvBack {x t : Nat} (hx : x < K) (ht : t < K) : Uses K (mvBack x t) :=
  (⟨ht, ht, hx⟩ : t < K ∧ t < K ∧ x < K)
theorem u_mv3 {x y t : Nat} (hx : x < K) (hy : y < K) (ht : t < K) : Uses K (mv3 x y t) :=
  (⟨hx, hx, hy, ht⟩ : x < K ∧ x < K ∧ y < K ∧ t < K)
theorem u_copy {x y t : Nat} (hx : x < K) (hy : y < K) (ht : t < K) : Uses K (copy x y t) :=
  (⟨u_clear hy, u_clear ht, u_mv3 hx hy ht, u_mvBack hx ht⟩ :
    Uses K (clear y) ∧ Uses K (clear t) ∧ Uses K (mv3 x y t) ∧ Uses K (mvBack x t))
theorem u_ifNZ {r t : Nat} {p : Prog} (hr : r < K) (ht : t < K) (ht1 : t + 1 < K) (hp : Uses K p) :
    Uses K (ifNZ r t p) :=
  (⟨u_copy hr ht ht1, ht, u_clear ht, hp⟩ : Uses K (copy r t (t + 1)) ∧ t < K ∧ Uses K (clear t) ∧ Uses K p)
theorem u_mv {x t : Nat} (hx : x < K) (ht : t < K) : Uses K (mv x t) :=
  (⟨u_clear hx, u_mvBack hx ht⟩ : Uses K (clear x) ∧ Uses K (mvBack x t))
theorem u_dbl {x t : Nat} (hx : x < K) (ht : t < K) : Uses K (dbl x t) :=
  (⟨u_clear ht, u_mvBack ht hx, ht, ht, hx, hx⟩ :
    Uses K (clear t) ∧ Uses K (mvBack t x) ∧ t < K ∧ t < K ∧ x < K ∧ x < K)
theorem u_push {x t : Nat} (w : Bool) (hx : x < K) (ht : t < K) : Uses K (push x t w) := by
  cases w with
  | true => exact (⟨u_dbl hx ht, hx⟩ : Uses K (dbl x t) ∧ x < K)
  | false => exact u_dbl hx ht

end

theorem lk {K : Nat} (hK : 20 ≤ K) (n : Nat) (h : Nat.ble (n + 1) 20 = true) : n < K :=
  Nat.lt_of_lt_of_le (ltlit n 20 h) hK

theorem u_pop {K : Nat} (hK : 20 ≤ K) (x : Nat) (hx : x < 7) :
    Uses K (pop x 5 7) :=
  have l := lk hK
  have hxK : x < K := Nat.lt_trans hx (l 7 rfl)
  (⟨u_mv (l 7 rfl) hxK, u_clear (l 8 rfl), u_clear (l 9 rfl), ⟨l 7 rfl,
    (⟨l 7 rfl, u_clear (l 10 rfl), l 10 rfl,
      u_ifNZ (l 9 rfl) (l 11 rfl) (l 12 rfl) (⟨l 10 rfl, u_clear (l 9 rfl), l 8 rfl⟩ : 10 < K ∧ Uses K (clear 9) ∧ 8 < K),
      u_ifNZ (l 10 rfl) (l 11 rfl) (l 12 rfl) (l 9 rfl)⟩ :
      7 < K ∧ Uses K (clear 10) ∧ 10 < K ∧ Uses K (ifNZ 9 11 (.seq (.dec 10) (.seq (clear 9) (.inc 8)))) ∧
        Uses K (ifNZ 10 11 (.inc 9)))⟩,
    u_mv hxK (l 8 rfl), u_mv (l 5 rfl) (l 9 rfl)⟩ :
    Uses K (mv 7 x) ∧ Uses K (clear 8) ∧ Uses K (clear 9) ∧ (7 < K ∧
      Uses K (halveBody 7 8 9 10 11)) ∧ Uses K (mv x 8) ∧ Uses K (mv 5 9))

theorem two_lt {q n : Nat} (h : q < n) : 2 * q + 1 < 2 * n :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * q + 1)) (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h))

theorem sr_lt {q n : Nat} (h : q < n) : Sr q < 20 + 2 * n :=
  Nat.add_lt_add_left (Nat.lt_trans (Nat.lt_succ_self _) (two_lt h)) 20
theorem nr_lt {q n : Nat} (h : q < n) : Nr q < 20 + 2 * n := Nat.add_lt_add_left (two_lt h) 20

section
variable (M : TM)

theorem kge : 20 ≤ 20 + 2 * M.nq := Nat.le_add_right 20 _

theorem u_body (q' : Nat) (w d : Bool) (hq : q' < M.nq) : Uses (20 + 2 * M.nq) (body q' w d) :=
  have l := lk (kge M)
  (⟨u_push w (Nat.lt_trans (xd_lt d) (l 7 rfl)) (l 13 rfl), u_pop (kge M) (yd d) (yd_lt d), nr_lt hq, l 4 rfl⟩ :
    Uses _ (push (xd d) 13 w) ∧ Uses _ (pop (yd d) 5 7) ∧ Nr q' < _ ∧ 4 < _)

theorem u_entry (wf : WF M) (q : Nat) (h : Bool) (hq : q < M.nq) : Uses (20 + 2 * M.nq) (entry M q h) := by
  have l := lk (kge M)
  match hd : M.δ q h with
  | none => rw [entry_none M q h hd]; exact u_clear (l 7 rfl)
  | some (q', w, d) =>
    rw [entry_some M q h q' w d hd]
    exact u_ifNZ (sr_lt hq) (l 14 rfl) (l 15 rfl)
      (u_ifNZ (Nat.lt_trans (hr_lt h) (l 7 rfl)) (l 16 rfl) (l 17 rfl) (u_body M q' w d (wf _ _ _ _ _ hd)))

theorem u_disp (wf : WF M) : (n : Nat) → n ≤ M.nq → Uses (20 + 2 * M.nq) (disp M n)
  | 0, _ => u_clear (lk (kge M) 7 rfl)
  | n + 1, h => (⟨u_disp wf n (Nat.le_of_succ_le h), u_entry M wf n false h, u_entry M wf n true h⟩ :
      Uses _ (disp M n) ∧ Uses _ (entry M n false) ∧ Uses _ (entry M n true))

theorem u_tailS : (n : Nat) → n ≤ M.nq → Uses (20 + 2 * M.nq) (tailS n)
  | 0, _ => u_clear (lk (kge M) 7 rfl)
  | n + 1, h => (⟨u_tailS n (Nat.le_of_succ_le h), u_mv (sr_lt h) (nr_lt h)⟩ :
      Uses _ (tailS n) ∧ Uses _ (mv (Sr n) (Nr n)))

theorem u_prog (wf : WF M) : Uses (20 + 2 * M.nq) (TMS.prog M) :=
  have l := lk (kge M)
  have ut : Uses (20 + 2 * M.nq) (tail M) :=
    (⟨u_tailS M M.nq (Nat.le_refl _), u_mv (l 2 rfl) (l 5 rfl), u_clear (l 3 rfl), l 3 rfl,
      u_ifNZ (l 2 rfl) (l 16 rfl) (l 17 rfl) (l 3 rfl)⟩ :
      Uses _ (tailS M.nq) ∧ Uses _ (mv 2 5) ∧ Uses _ (clear 3) ∧ 3 < _ ∧ Uses _ (ifNZ 2 16 (.dec 3)))
  (⟨l 4 rfl, l 4 rfl, u_clear (l 4 rfl), u_disp M wf M.nq (Nat.le_refl _),
    u_ifNZ (l 4 rfl) (l 14 rfl) (l 15 rfl) ut⟩ :
    4 < _ ∧ 4 < _ ∧ Uses _ (clear 4) ∧ Uses _ (disp M M.nq) ∧ Uses _ (ifNZ 4 14 (tail M)))

/-- Turing machines → μ-recursive functions -/
theorem tm_to_mu (wf : WF M) {c c' : Cfg} (hr : Reach M c c') (hh : Halted M c') (s : Store) (e : Enc M c s) :
    ∃ s', Enc M c' s' ∧ Ev (F (Mk.prog (TMS.prog M))) [E s (20 + 2 * M.nq), 0] (E s' (20 + 2 * M.nq)) :=
  match tm_to_register M wf hr hh s e with
  | ⟨s', r, e'⟩ => ⟨s', e', register_to_mu _ _ (u_prog M wf) r⟩

end

end TMMu

end Found

#print axioms Found.TMMu.u_pop
#print axioms Found.TMMu.u_entry
#print axioms Found.TMMu.u_prog
#print axioms Found.TMMu.tm_to_mu
#print axioms Found.TMMu.u_clear
#print axioms Found.TMMu.u_mvBack
#print axioms Found.TMMu.u_mv3
#print axioms Found.TMMu.u_copy
#print axioms Found.TMMu.u_ifNZ
#print axioms Found.TMMu.u_mv
#print axioms Found.TMMu.u_dbl
#print axioms Found.TMMu.u_push
#print axioms Found.TMMu.lk
#print axioms Found.TMMu.two_lt
#print axioms Found.TMMu.sr_lt
#print axioms Found.TMMu.nr_lt
#print axioms Found.TMMu.kge
#print axioms Found.TMMu.u_body
#print axioms Found.TMMu.u_disp
#print axioms Found.TMMu.u_tailS
