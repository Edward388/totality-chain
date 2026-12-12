/-
  T330 piece 942. found/Pnp942 -- a read past the end of a string stops the check (route (a)-2,
  route R1: the reads of the universal check jump to themselves past the end of a certificate
  string; so a certificate string that is too short leaves the run in a fixed configuration, and
  the run never reaches the accepting place).

  A configuration fixed by one step is fixed by every number of steps (fix_stay). A read at h
  whose past-the-end exit is h itself, at a position past the end of its string, is fixed
  (rdx_end_fix). If a run from o reaches a fixed configuration at h and another run from o reaches
  a halting place A different from h, we have a contradiction (fix_excl); so such a run never
  accepts (fix_no_acc); in particular a run that reaches such a read past the end of its string
  never accepts (end_no_acc).
    * fix_stay, rdx_end_fix, fix_excl, fix_no_acc, end_no_acc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp909

namespace Found.Pnp942

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI irun istep strAt binV)
open Found.Pnp799 (IRuns irun_add')
open Found.Pnp909 (halt_stay)

theorem fix_stay (xs : List (List Bool)) (q : List IIns) (c : Cfg) (hc : istep xs q c = c) :
    forall n : Nat, irun xs q n c = c
  | 0 => rfl
  | n + 1 => by
    show irun xs q n (istep xs q c) = c
    rw [hc]; exact fix_stay xs q c hc n

theorem rdx_end_fix (xs : List (List Bool)) (q : List IIns) (k i z o : Nat) (c : Cfg)
    (hq : inthI q c.pc = some (.rdx k i c.pc z o)) (hs : strAt xs k (binV (c.regs i)) = none) :
    istep xs q c = c := by
  cases c with
  | mk h y =>
    show Found.Pnp774.iexec xs (Cfg.mk h y) (inthI q h) = _
    have hq' : inthI q h = some (.rdx k i h z o) := hq
    have hs' : strAt xs k (binV (y i)) = none := hs
    rw [hq']
    show (match strAt xs k (binV (y i)) with
      | none => Cfg.mk h y
      | some false => Cfg.mk z y
      | some true => Cfg.mk o y) = _
    rw [hs']

theorem fix_excl (xs : List (List Bool)) (q : List IIns) (o h A : Nat) (x : Nat -> List Bool) (N : Nat)
    (hpc : (irun xs q N (Cfg.mk o x)).pc = h)
    (hfix : istep xs q (irun xs q N (Cfg.mk o x)) = irun xs q N (Cfg.mk o x)) (hA : inthI q A = none)
    (hne : h = A -> False) (N' : Nat) (y' : Nat -> List Bool) (R' : IRuns xs q N' o x A y') : False := by
  cases Nat.lt_or_ge N N' with
  | inl lt =>
    obtain ⟨k, hk⟩ := Found.Pnp765.le_ex N N' (Nat.le_of_lt lt)
    have e1 := R'.1
    rw [hk, irun_add', fix_stay xs q _ hfix k, hpc] at e1
    exact hne e1
  | inr ge =>
    obtain ⟨k, hk⟩ := Found.Pnp765.le_ex N' N ge
    have e2 : irun xs q N' (Cfg.mk o x) = Cfg.mk A (irun xs q N' (Cfg.mk o x)).regs := by
      rw [← R'.1]
    have e1 := hpc
    rw [hk, irun_add', e2, halt_stay xs q A hA k] at e1
    exact hne e1.symm

theorem fix_no_acc (xs : List (List Bool)) (q : List IIns) (o h A : Nat) (x : Nat -> List Bool) (N : Nat)
    (hpc : (irun xs q N (Cfg.mk o x)).pc = h)
    (hfix : istep xs q (irun xs q N (Cfg.mk o x)) = irun xs q N (Cfg.mk o x)) (hA : inthI q A = none)
    (hne : h = A -> False) :
    (Exists fun N' => Exists fun y' => IRuns xs q N' o x A y') -> False :=
  fun ⟨N', y', R'⟩ => fix_excl xs q o h A x N hpc hfix hA hne N' y' R'

/-- A run reaching a read past the end of its string, the read jumping to itself, never accepts. -/
theorem end_no_acc (xs : List (List Bool)) (q : List IIns) (o h A k i z o2 : Nat) (x : Nat -> List Bool) (N : Nat)
    (y : Nat -> List Bool) (R : IRuns xs q N o x h y) (hq : inthI q h = some (.rdx k i h z o2))
    (hs : strAt xs k (binV (y i)) = none) (hA : inthI q A = none) (hne : h = A -> False) :
    (Exists fun N' => Exists fun y' => IRuns xs q N' o x A y') -> False := by
  have hfix : istep xs q (irun xs q N (Cfg.mk o x)) = irun xs q N (Cfg.mk o x) := by
    refine rdx_end_fix xs q k i z o2 _ ?_ ?_
    · rw [R.1]; exact hq
    · rw [R.2 i]; exact hs
  exact fix_no_acc xs q o h A x N R.1 hfix hA hne

end Found.Pnp942

#print axioms Found.Pnp942.fix_stay
#print axioms Found.Pnp942.rdx_end_fix
#print axioms Found.Pnp942.fix_excl
#print axioms Found.Pnp942.fix_no_acc
#print axioms Found.Pnp942.end_no_acc
