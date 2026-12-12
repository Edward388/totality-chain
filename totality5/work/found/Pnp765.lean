/-
  T330 piece 765. found/Pnp765 -- deciding the complement with three more steps (route (a)-2,
  step (viii): the linear-time closure under complement that the collapse lemma of PPST uses;
  Pnp761.p_compl goes through staged programs and does not keep the bound linear).

  After a decider D ends (pc = |D|, output bit at the head of register 16) the four instructions
  negP |D| pop register 16 and push the negated bit: on an empty register or a 0 they push 1 and
  jump to the end, on a 1 they push 0 and fall to the end. So D ++ negP |D| decides the
  complement of L within pe e n + 3 steps (dec_compl). If e is linear, so is the new bound
  (slin_compl): DLIN_RM is closed under complement.
    * negP, prog; nI0, nI1, nI2, nI3, neg_tail, le_ex, lt_cancel_l, inside_pre, dec_compl, slin_compl.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf4
import found.Pnp286
import found.Owf127
import found.Pnp764
import found.Pnp763

namespace Found.Pnp765

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg nthI step run upd upd_same run_add run_eqv Eqv)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp68 (Inside frag_run frag_runs)
open Found.Owf4 (DecRM outBit)

/-- Negate the output bit; m is the offset of the fragment. -/
def negP (m : Nat) : List Ins := [.pop 16 (m + 1) (m + 1) (m + 3), .push 16 true, .jmp (m + 4), .push 16 false]

abbrev prog (D : List Ins) : List Ins := D ++ negP D.length

theorem nI0 (D : List Ins) : nthI (prog D) D.length = some (.pop 16 (D.length + 1) (D.length + 1) (D.length + 3)) :=
  Found.Owf127.nthI_app D (negP D.length) 0
theorem nI1 (D : List Ins) : nthI (prog D) (D.length + 1) = some (.push 16 true) :=
  Found.Owf127.nthI_app D (negP D.length) 1
theorem nI2 (D : List Ins) : nthI (prog D) (D.length + 2) = some (.jmp (D.length + 4)) :=
  Found.Owf127.nthI_app D (negP D.length) 2
theorem nI3 (D : List Ins) : nthI (prog D) (D.length + 3) = some (.push 16 false) :=
  Found.Owf127.nthI_app D (negP D.length) 3

/-- The tail run from the end of D. -/
theorem neg_tail (D : List Ins) (y : Nat -> List Bool) :
    Exists fun s => s <= 3 /\ (run (prog D) s (Cfg.mk D.length y)).pc = D.length + 4 /\
      outBit ((run (prog D) s (Cfg.mk D.length y)).regs 16) = !(outBit (y 16)) /\
      Inside (prog D) s (Cfg.mk D.length y) := by
  have s0 : step (prog D) (Cfg.mk D.length y) =
      Found.Pnp20.popTo (Cfg.mk D.length y) 16 (D.length + 1) (D.length + 1) (D.length + 3) (y 16) := by
    show Found.Pnp20.exec _ (nthI (prog D) D.length) = _
    rw [nI0]
    rfl
  cases e : y 16 with
  | nil =>
    refine ⟨3, Nat.le_refl 3, ?_, ?_, ?_⟩
    · show (run (prog D) 2 (step (prog D) (Cfg.mk D.length y))).pc = _
      rw [s0, e]
      show (run (prog D) 1 (Found.Pnp20.exec _ (nthI (prog D) (D.length + 1)))).pc = _
      rw [nI1]
      show (Found.Pnp20.exec _ (nthI (prog D) (D.length + 1 + 1))).pc = _
      rw [nI2]
      rfl
    · show outBit ((run (prog D) 2 (step (prog D) (Cfg.mk D.length y))).regs 16) = _
      rw [s0, e]
      show outBit ((run (prog D) 1 (Found.Pnp20.exec _ (nthI (prog D) (D.length + 1)))).regs 16) = _
      rw [nI1]
      show outBit ((Found.Pnp20.exec _ (nthI (prog D) (D.length + 1 + 1))).regs 16) = _
      rw [nI2]
      show outBit (upd y 16 (true :: y 16) 16) = _
      rw [upd_same, e]
      rfl
    · intro t ht
      cases t with
      | zero => exact ⟨_, nI0 D⟩
      | succ t =>
        cases t with
        | zero =>
          show Exists fun ins => nthI (prog D) (run (prog D) 0 (step (prog D) (Cfg.mk D.length y))).pc = some ins
          rw [s0, e]
          exact ⟨_, nI1 D⟩
        | succ t =>
          cases t with
          | zero =>
            show Exists fun ins => nthI (prog D) (run (prog D) 1 (step (prog D) (Cfg.mk D.length y))).pc = some ins
            rw [s0, e]
            show Exists fun ins => nthI (prog D) (Found.Pnp20.exec _ (nthI (prog D) (D.length + 1))).pc = some ins
            rw [nI1]
            exact ⟨_, nI2 D⟩
          | succ t => exact absurd ht (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le t)))))
  | cons bit tl =>
    cases bit with
    | false =>
      refine ⟨3, Nat.le_refl 3, ?_, ?_, ?_⟩
      · show (run (prog D) 2 (step (prog D) (Cfg.mk D.length y))).pc = _
        rw [s0, e]
        show (run (prog D) 1 (Found.Pnp20.exec _ (nthI (prog D) (D.length + 1)))).pc = _
        rw [nI1]
        show (Found.Pnp20.exec _ (nthI (prog D) (D.length + 1 + 1))).pc = _
        rw [nI2]
        rfl
      · show outBit ((run (prog D) 2 (step (prog D) (Cfg.mk D.length y))).regs 16) = _
        rw [s0, e]
        show outBit ((run (prog D) 1 (Found.Pnp20.exec _ (nthI (prog D) (D.length + 1)))).regs 16) = _
        rw [nI1]
        show outBit ((Found.Pnp20.exec _ (nthI (prog D) (D.length + 1 + 1))).regs 16) = _
        rw [nI2]
        show outBit (upd (upd y 16 tl) 16 (true :: (upd y 16 tl) 16) 16) = _
        rw [upd_same]
        rfl
      · intro t ht
        cases t with
        | zero => exact ⟨_, nI0 D⟩
        | succ t =>
          cases t with
          | zero =>
            show Exists fun ins => nthI (prog D) (run (prog D) 0 (step (prog D) (Cfg.mk D.length y))).pc = some ins
            rw [s0, e]
            exact ⟨_, nI1 D⟩
          | succ t =>
            cases t with
            | zero =>
              show Exists fun ins => nthI (prog D) (run (prog D) 1 (step (prog D) (Cfg.mk D.length y))).pc = some ins
              rw [s0, e]
              show Exists fun ins => nthI (prog D) (Found.Pnp20.exec _ (nthI (prog D) (D.length + 1))).pc = some ins
              rw [nI1]
              exact ⟨_, nI2 D⟩
            | succ t => exact absurd ht (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le t)))))
    | true =>
      refine ⟨2, Nat.le_succ 2, ?_, ?_, ?_⟩
      · show (run (prog D) 1 (step (prog D) (Cfg.mk D.length y))).pc = _
        rw [s0, e]
        show (Found.Pnp20.exec _ (nthI (prog D) (D.length + 3))).pc = _
        rw [nI3]
        rfl
      · show outBit ((run (prog D) 1 (step (prog D) (Cfg.mk D.length y))).regs 16) = _
        rw [s0, e]
        show outBit ((Found.Pnp20.exec _ (nthI (prog D) (D.length + 3))).regs 16) = _
        rw [nI3]
        show outBit (upd (upd y 16 tl) 16 (false :: (upd y 16 tl) 16) 16) = _
        rw [upd_same]
        rfl
      · intro t ht
        cases t with
        | zero => exact ⟨_, nI0 D⟩
        | succ t =>
          cases t with
          | zero =>
            show Exists fun ins => nthI (prog D) (run (prog D) 0 (step (prog D) (Cfg.mk D.length y))).pc = some ins
            rw [s0, e]
            exact ⟨_, nI3 D⟩
          | succ t => exact absurd ht (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le t))))

theorem le_ex : forall m n : Nat, m <= n -> Exists fun k => n = m + k
  | 0, n, _ => ⟨n, (Nat.zero_add n).symm⟩
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, n + 1, h =>
    match le_ex m n (Nat.le_of_succ_le_succ h) with
    | ⟨k, hk⟩ => ⟨k, by rw [hk, Nat.succ_add]⟩

theorem lt_cancel_l : forall (N i s : Nat), N + i < N + s -> i < s
  | 0, i, s, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | N + 1, i, s, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact lt_cancel_l N i s (Nat.lt_of_succ_lt_succ h)

theorem inside_pre (D : List Ins) (N : Nat) (c : Cfg) (hin : Inside D N c) : forall t, t <= N -> Inside D t c :=
  fun _ ht m hm => hin m (Nat.lt_of_lt_of_le hm ht)

/-- The complement is decided with three more steps. -/
theorem dec_compl (D : List Ins) (e : PE) (L : List Bool -> Bool) (hD : DecRM D e L) :
    DecRM (prog D) (.add e (.c 3)) (fun x => !(L x)) := by
  intro x
  obtain ⟨N, y, hN, hr, hin, hout⟩ := hD x
  have hfr : Found.Pnp21.Frag (prog D) 0 D := Found.Pnp286.frag_pre D (negP D.length)
  have r1 : Runs (prog D) N 0 (Found.Pnp59.inpR x) D.length y := by
    have h := frag_runs (prog D) 0 D hfr N _ y hr hin
    rw [Nat.zero_add] at h
    exact h
  obtain ⟨s, hs, hpc, hob, hin2⟩ := neg_tail D y
  have r2 : Runs (prog D) s D.length y (D.length + 4) (run (prog D) s (Cfg.mk D.length y)).regs :=
    And.intro hpc (fun _ => rfl)
  have hlen : (prog D).length = D.length + 4 := Found.Pnp763.len_app' D (negP D.length)
  refine ⟨N + s, (run (prog D) s (Cfg.mk D.length y)).regs, Nat.add_le_add hN hs, ?_, ?_, ?_⟩
  · rw [hlen]
    exact runs_seq (prog D) N s 0 D.length (D.length + 4) _ y _ r1 r2
  · intro t ht
    cases Nat.lt_or_ge t N with
    | inl hl =>
      have hi := hin t hl
      have fr := frag_run (prog D) 0 D hfr t 0 (Found.Pnp59.inpR x) (inside_pre D N _ hin t (Nat.le_of_lt hl))
      have hpc0 : (run (prog D) t (Cfg.mk 0 (Found.Pnp59.inpR x))).pc = (run D t (Cfg.mk 0 (Found.Pnp59.inpR x))).pc := by
        have h := fr.1
        rw [Nat.zero_add, Nat.zero_add] at h
        exact h
      rw [hpc0]
      have ⟨ins, hins⟩ := hi
      exact ⟨ins, Found.Owf129.nthI_app_l D _ _ ins hins⟩
    | inr hg =>
      obtain ⟨i, hi⟩ := le_ex N t hg
      subst hi
      have hil : i < s := lt_cancel_l N i s ht
      have eq1 : Eqv (run (prog D) N (Cfg.mk 0 (Found.Pnp59.inpR x))) (Cfg.mk D.length y) := And.intro r1.1 r1.2
      have eq2 := run_eqv (prog D) i _ _ eq1
      rw [run_add, eq2.1]
      exact hin2 i hil
  · show outBit ((run (prog D) s (Cfg.mk D.length y)).regs 16) = !(L x)
    rw [hob, hout]

theorem slin_compl (e : PE) (he : Found.Pnp764.SLin e) : Found.Pnp764.SLin (.add e (.c 3)) :=
  .add he (.c 3)

end Found.Pnp765

#print axioms Found.Pnp765.nI0
#print axioms Found.Pnp765.nI1
#print axioms Found.Pnp765.nI2
#print axioms Found.Pnp765.nI3
#print axioms Found.Pnp765.neg_tail
#print axioms Found.Pnp765.le_ex
#print axioms Found.Pnp765.lt_cancel_l
#print axioms Found.Pnp765.inside_pre
#print axioms Found.Pnp765.dec_compl
#print axioms Found.Pnp765.slin_compl
