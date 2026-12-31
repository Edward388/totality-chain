/-
  T330 piece 251. found/Pnp251 -- running an interpreted register program for t steps is
  computed (route W, W3 step U2 (e2): the universal interpreter with a step count).

  On enc (1^t) (SE pc P rs) with the invariant Pnp250.Inv P R (pc, rs), iterating the coded
  step t times gives the coded state after t steps of Pnp239.runD. Every intermediate coded
  state is at most twice as long as the input, so Owf229.cf_iterG applies.
    * len_bound: the length arithmetic;
    * RunR, Traj, runF, run_val, cf_runF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp250

namespace Found.Pnp251

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_mono)
open Found.Owf229 (cf_iterG)
open Found.Pnp238 (encP encP_len)
open Found.Pnp239 (St runD)
open Found.Pnp243 (encR)
open Found.Pnp246 (SE SR)
open Found.Pnp249 (stepS cf_stepS)
open Found.Pnp250 (Inv run_inv iter_run)

theorem gap (a L t pc : Nat) : 2 * (t + t + 2 + (pc + pc + 2 + (a + a + 2 + L))) =
    (a + a + 2 + (a + a + 2 + (L + (t + t)))) + (t + t + 8 + pc + pc + pc + pc + L) := by lib_nat

theorem len_bound (p a L Li i t pc : Nat) (hp : p <= a) (hL : Li <= L + (i + i)) (hi : i <= t) :
    p + p + 2 + (a + a + 2 + Li) <= 2 * (t + t + 2 + (pc + pc + 2 + (a + a + 2 + L))) := by
  have hL' : Li <= L + (t + t) := Nat.le_trans hL (Nat.add_le_add_left (Nat.add_le_add hi hi) _)
  have h1 : p + p + 2 + (a + a + 2 + Li) <= a + a + 2 + (a + a + 2 + (L + (t + t))) :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hp hp) 2) (Nat.add_le_add_left hL' _)
  rw [gap]
  exact Nat.le_trans h1 (Nat.le_add_right _ _)

def RunR (z : List Bool) : Prop :=
  Exists fun t : Nat => Exists fun P : List Ins => Exists fun R : Nat => Exists fun s : St =>
    Inv P R s /\ z = enc (tr t) (SE s.1 P s.2)

def Traj (y : List Bool) : Prop :=
  Exists fun P : List Ins => Exists fun R : Nat => Exists fun s : St => Inv P R s /\ y = SE s.1 P s.2

theorem traj_sr (y : List Bool) (h : Traj y) : SR y :=
  match h with
  | Exists.intro P (Exists.intro _ (Exists.intro s hs)) =>
    Exists.intro s.1 (Exists.intro P (Exists.intro s.2 (And.intro hs.1.2.2.1 (And.intro hs.1.2.2.2 hs.2))))

theorem run_isE (z : List Bool) (h : RunR z) : IsE z :=
  match h with
  | Exists.intro t (Exists.intro _ (Exists.intro _ (Exists.intro _ hs))) =>
    Exists.intro (tr t) (Exists.intro _ hs.2)

def runF (z : List Bool) : List Bool := iterL stepS (fE z).length (sE z)

theorem run_val (t : Nat) (P : List Ins) (R : Nat) (s : St) (h : Inv P R s) :
    runF (enc (tr t) (SE s.1 P s.2)) = SE (runD P t s).1 P (runD P t s).2 := by
  show iterL stepS (fE (enc (tr t) (SE s.1 P s.2))).length (sE (enc (tr t) (SE s.1 P s.2))) = _
  rw [fE_enc, sE_enc, tr_len]
  exact iter_run P R t s h

theorem se_len (pc : Nat) (P : List Ins) (rs : List (List Bool)) :
    (SE pc P rs).length = pc + pc + 2 + ((encP P).length + (encP P).length + 2 + (encR rs).length) := by
  show (enc (tr pc) (enc (encP P) (encR rs))).length = _
  rw [enc_len, enc_len, tr_len]

theorem cf_runF : CompF RunR runF := by
  refine cf_iterG RunR Traj stepS sE fE (fun z => (fE z).length) (cf_mono SR Traj stepS cf_stepS traj_sr)
    (cf_mono IsE RunR sE cf_drop run_isE) (cf_mono IsE RunR fE cf_fst run_isE) ?_ (.mul (.c 2) .x) ?_
  · intro z hz
    have ⟨t, P, R, s, _, he⟩ := hz
    rw [he, fE_enc, tr_len]
  · intro z hz i hi
    have ⟨t, P, R, s, hs, he⟩ := hz
    rw [he, fE_enc, tr_len] at hi
    rw [he, sE_enc, iter_run P R i s hs]
    have ⟨hI, hL⟩ := run_inv P R i s hs
    refine And.intro (Exists.intro P (Exists.intro R (Exists.intro _ (And.intro hI rfl)))) ?_
    show (SE (runD P i s).1 P (runD P i s).2).length <= 2 * (enc (tr t) (SE s.1 P s.2)).length
    rw [se_len, enc_len, tr_len, se_len]
    have hp : (runD P i s).1 <= (encP P).length :=
      Nat.le_trans hI.2.2.1 (Nat.le_trans (Nat.le_succ _) (encP_len P))
    exact len_bound _ _ _ _ i t s.1 hp hL (Nat.le_of_lt hi)

end Found.Pnp251

#print axioms Found.Pnp251.gap
#print axioms Found.Pnp251.len_bound
#print axioms Found.Pnp251.traj_sr
#print axioms Found.Pnp251.run_val
#print axioms Found.Pnp251.se_len
#print axioms Found.Pnp251.cf_runF
#print axioms Found.Pnp251.run_isE
