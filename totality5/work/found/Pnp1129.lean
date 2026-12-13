/-
  T330 piece 1129. found/Pnp1129 -- a run with two cases has a value (route (a)-2, PNP_MAP note 90:
  when a program reaches an exit past its end within Bd steps both when a condition C holds and
  when it fails, then after any Nb >= Bd steps the machine has stopped, without deciding C: the
  halting test is a comparison of numbers, so its double negation gives it; the output bit after Nb
  steps is false when C holds and true when C fails. This turns Pnp1127 diag_run into a Boolean
  function of the input strings).

  le_ex, run_stop, bool_dn, two_case.
    * le_ex, run_stop, bool_dn, two_case.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1124

namespace Found.Pnp1129

open Found.Pnp774 (IIns irun)
open Found.Pnp20 (Cfg)
open Found.Pnp799 (IRuns)
open Found.Owf4 (outBit)

theorem le_ex {m n : Nat} (h : m <= n) : Exists fun k => n = m + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨k, e⟩ := ih
    exact ⟨k + 1, by rw [e]; rfl⟩

theorem run_stop (xs : List (List Bool)) (q : List IIns) (N Nb o Ex : Nat) (hEx : q.length <= Ex)
    (x y : Nat -> List Bool) (h : IRuns xs q N o x Ex y) (hN : N <= Nb) :
    q.length <= (irun xs q Nb (Cfg.mk o x)).pc /\ (irun xs q Nb (Cfg.mk o x)).regs 16 = y 16 := by
  obtain ⟨k, e⟩ := le_ex hN
  rw [e, Found.Pnp778.irun_add, Found.Pnp778.irun_halt xs q k _ (by rw [h.1]; exact hEx)]
  exact ⟨by rw [h.1]; exact hEx, h.2 16⟩

theorem bool_dn (C : Prop) (b : Bool) (h : C -> b = true) (hn : (C -> False) -> b = true) : b = true := by
  cases e : b with
  | true => rfl
  | false =>
    have nc : C -> False := fun c => by rw [e] at h; exact Bool.noConfusion (h c)
    rw [e] at hn
    exact hn nc

theorem two_case (xs : List (List Bool)) (q : List IIns) (o Ex : Nat) (hEx : q.length <= Ex) (x : Nat -> List Bool)
    (C : Prop) (Bd Nb : Nat) (hB : Bd <= Nb)
    (h : (C -> Exists fun N => Exists fun y => N <= Bd /\ IRuns xs q N o x Ex y /\ outBit (y 16) = false) /\
      ((C -> False) -> Exists fun N => Exists fun y => N <= Bd /\ IRuns xs q N o x Ex y /\ outBit (y 16) = true)) :
    q.length <= (irun xs q Nb (Cfg.mk o x)).pc /\
      (C -> outBit ((irun xs q Nb (Cfg.mk o x)).regs 16) = false) /\
      ((C -> False) -> outBit ((irun xs q Nb (Cfg.mk o x)).regs 16) = true) := by
  have hs : Nat.ble q.length (irun xs q Nb (Cfg.mk o x)).pc = true :=
    bool_dn C _
      (fun c => match h.1 c with
        | ⟨N, y, bN, R, _⟩ => Nat.ble_eq_true_of_le (run_stop xs q N Nb o Ex hEx x y R (Nat.le_trans bN hB)).1)
      (fun c => match h.2 c with
        | ⟨N, y, bN, R, _⟩ => Nat.ble_eq_true_of_le (run_stop xs q N Nb o Ex hEx x y R (Nat.le_trans bN hB)).1)
  refine ⟨Nat.le_of_ble_eq_true hs, fun c => ?_, fun c => ?_⟩
  · obtain ⟨N, y, bN, R, v⟩ := h.1 c
    rw [(run_stop xs q N Nb o Ex hEx x y R (Nat.le_trans bN hB)).2]
    exact v
  · obtain ⟨N, y, bN, R, v⟩ := h.2 c
    rw [(run_stop xs q N Nb o Ex hEx x y R (Nat.le_trans bN hB)).2]
    exact v

end Found.Pnp1129

#print axioms Found.Pnp1129.le_ex
#print axioms Found.Pnp1129.run_stop
#print axioms Found.Pnp1129.bool_dn
#print axioms Found.Pnp1129.two_case
