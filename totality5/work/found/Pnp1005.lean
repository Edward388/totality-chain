/-
  T330 piece 1005. found/Pnp1005 -- tools for the completeness of the universal check (route (a)-2,
  route R1: a run that ends at the pc H of an instruction never left the program, since a pc
  outside the program stays; and a register pass depends only on the effects at the steps it
  passes).

  stay: if the pc sequence follows nextPc and the pc at u is outside the program, it stays there up
  to T. in_prog: if the pc at T has an instruction, so has the pc at every u <= T. stepE_efc,
  passE_efc: a pass is the same for effect maps that agree below T.
    * stay, in_prog, stepE_efc, passE_efc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1003

namespace Found.Pnp1005

open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp825 (Eff effStep)
open Found.Pnp828 (stepE passE)

theorem stay (P : List IIns) (f : Nat -> Nat) (o : Nat -> Option Bool) (T : Nat)
    (hn : forall t, t < T -> f (t + 1) = nextPc (f t) (o t) (inthI P (f t))) (u : Nat) (hu : inthI P (f u) = none) :
    forall j, u + j <= T -> f (u + j) = f u
  | 0, _ => rfl
  | j + 1, h => by
    have ih := stay P f o T hn u hu j (Nat.le_trans (Nat.le_succ _) h)
    show f (u + j + 1) = f u
    rw [hn (u + j) h, ih, hu]
    rfl

theorem in_prog (P : List IIns) (f : Nat -> Nat) (o : Nat -> Option Bool) (T : Nat)
    (hn : forall t, t < T -> f (t + 1) = nextPc (f t) (o t) (inthI P (f t))) (ins : IIns) (hT : inthI P (f T) = some ins)
    (u : Nat) (hu : u <= T) : Exists fun i => inthI P (f u) = some i := by
  cases e : inthI P (f u) with
  | some i => exact ⟨i, rfl⟩
  | none =>
    obtain ⟨j, ej⟩ := Found.Pnp765.le_ex u T hu
    have h := stay P f o T hn u e j (Nat.le_of_eq ej.symm)
    rw [ej, h, e] at hT
    cases hT

theorem stepE_efc (xs : List (List Bool)) (lg : Nat -> Ev) (ef ef' : Nat -> Eff) (r t : Nat) (s : List Bool)
    (h : ef t = ef' t) : stepE xs lg ef r t s = stepE xs lg ef' r t s := by
  unfold stepE
  rw [h]

theorem passE_efc (xs : List (List Bool)) (x0 : Nat -> List Bool) (lg : Nat -> Ev) (ef ef' : Nat -> Eff) (r : Nat) :
    forall T, (forall t, t < T -> ef t = ef' t) -> passE xs x0 lg ef r T = passE xs x0 lg ef' r T
  | 0, _ => rfl
  | T + 1, h => by
    show (match passE xs x0 lg ef r T with
      | (s, f) => (effStep r s (ef T), f && stepE xs lg ef r T s)) =
      (match passE xs x0 lg ef' r T with
      | (s, f) => (effStep r s (ef' T), f && stepE xs lg ef' r T s))
    rw [passE_efc xs x0 lg ef ef' r T (fun t ht => h t (Nat.lt_succ_of_lt ht))]
    cases passE xs x0 lg ef' r T with
    | mk s f =>
      show (effStep r s (ef T), f && stepE xs lg ef r T s) = (effStep r s (ef' T), f && stepE xs lg ef' r T s)
      rw [stepE_efc xs lg ef ef' r T s (h T (Nat.lt_succ_self T)), h T (Nat.lt_succ_self T)]

end Found.Pnp1005

#print axioms Found.Pnp1005.stay
#print axioms Found.Pnp1005.in_prog
#print axioms Found.Pnp1005.stepE_efc
#print axioms Found.Pnp1005.passE_efc
