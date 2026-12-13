/-
  T330 piece 1235. found/Pnp1235 -- the shadow of a register (route (a)-2, step (viii), PNP_MAP note
  91 progress 27, route (4a) data part: the shadow of a register r is the list sor r whose cell j is
  'some 1 at depth j or deeper' in r. Pushing b on r pushes b || (top of the shadow) on the shadow
  (sor_cons), popping pops both, the shadow has the same height (len_sor), and the flag of Pnp1234
  read_window, 'some 1 below the top m bits', is the shadow cell at depth m (flag_sor), which lies in
  the top m + 1 cells of the shadow (flag_top). So a program that keeps a shadow beside each index
  register reads only the top m + 1 cells of its registers at each indexed read).

  hd, sor; hd_sor, sor_cons, len_sor, dp_sor, flag_sor, dp_tk, hd_tk1, flag_top.
    * hd, sor; sor_cons, flag_sor, flag_top.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1234

namespace Found.Pnp1235

open Found.Pnp1234 (anyT tk dp)

/-- The top cell, false for the empty register. -/
def hd : List Bool -> Bool
  | [] => false
  | b :: _ => b

/-- The shadow: cell j says some 1 lies at depth j or deeper. -/
def sor : List Bool -> List Bool
  | [] => []
  | b :: l => (b || anyT l) :: sor l

theorem hd_sor : forall l : List Bool, hd (sor l) = anyT l
  | [] => rfl
  | _ :: _ => rfl

/-- Pushing on the register pushes on the shadow. -/
theorem sor_cons (b : Bool) (l : List Bool) : sor (b :: l) = (b || hd (sor l)) :: sor l := by
  show (b || anyT l) :: sor l = (b || hd (sor l)) :: sor l
  rw [hd_sor]

theorem len_sor : forall l : List Bool, (sor l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_sor l)

theorem dp_sor : forall (m : Nat) (l : List Bool), dp m (sor l) = sor (dp m l)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | m + 1, _ :: l => dp_sor m l

/-- The flag of read_window is a shadow cell. -/
theorem flag_sor (m : Nat) (l : List Bool) : anyT (dp m l) = hd (dp m (sor l)) := by
  rw [dp_sor, hd_sor]

theorem dp_tk : forall (m : Nat) (s : List Bool), dp m (tk (m + 1) s) = tk 1 (dp m s)
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | m + 1, _ :: s => dp_tk m s

theorem hd_tk1 : forall s : List Bool, hd (tk 1 s) = hd s
  | [] => rfl
  | _ :: _ => rfl

/-- The flag lies in the top m + 1 cells of the shadow. -/
theorem flag_top (m : Nat) (l : List Bool) : anyT (dp m l) = hd (dp m (tk (m + 1) (sor l))) := by
  rw [dp_tk, hd_tk1, flag_sor]

end Found.Pnp1235

#print axioms Found.Pnp1235.hd_sor
#print axioms Found.Pnp1235.sor_cons
#print axioms Found.Pnp1235.len_sor
#print axioms Found.Pnp1235.dp_sor
#print axioms Found.Pnp1235.flag_sor
#print axioms Found.Pnp1235.dp_tk
#print axioms Found.Pnp1235.hd_tk1
#print axioms Found.Pnp1235.flag_top
