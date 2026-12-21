/-
  T330 piece 2221. found/Pnp2221 -- a finite proof table carrying an assignment on all variables in
  the range of an encoding (gap reduction, window 5 side).

  tabFrom g a n = [g a, g (a + 1), ..., g (a + n - 1)]; its bit at i < n is g (a + i) (nth_tab), so
  tabL g N = tabFrom g 0 N has bit g i at every i < N (nth_tabL). AllV P F: every variable of every
  clause of F satisfies P. If every variable v of F has e v < N and dc (e v) = v (e is decoded by dc on
  the range), the table tabL (s . dc) N carries s on F (onF_of), as Pnp2220.cnf_yesOn needs.
    * tabFrom, tabL, e_succ, nth_tab, nth_tabL, AllC, AllV, onC_of, onF_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2220
import lib.Semi

namespace Found.Pnp2221

set_option autoImplicit false

open Found.Pnp2217 (nthB)
open Found.Pnp2220 (OnC OnF)

def tabFrom (g : Nat -> Bool) : Nat -> Nat -> List Bool
  | _, 0 => []
  | a, n + 1 => g a :: tabFrom g (a + 1) n

def tabL (g : Nat -> Bool) (N : Nat) : List Bool := tabFrom g 0 N

theorem e_succ (a i : Nat) : a + 1 + i = a + (i + 1) := by lib_nat

theorem nth_tab (g : Nat -> Bool) : forall (n a i : Nat), i < n -> nthB (tabFrom g a n) i = g (a + i)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | n + 1, a, i + 1, h => by
    show nthB (tabFrom g (a + 1) n) i = g (a + (i + 1))
    rw [nth_tab g n (a + 1) i (Nat.lt_of_succ_lt_succ h), e_succ]

theorem nth_tabL (g : Nat -> Bool) (N i : Nat) (h : i < N) : nthB (tabL g N) i = g i := by
  unfold tabL
  rw [nth_tab g N 0 i h, Nat.zero_add]

/-- Every variable of the clause satisfies P. -/
def AllC {α : Type} (P : α -> Prop) : List (Bool × α) -> Prop
  | [] => True
  | l :: c => P l.2 /\ AllC P c

/-- Every variable of every clause satisfies P. -/
def AllV {α : Type} (P : α -> Prop) : List (List (Bool × α)) -> Prop
  | [] => True
  | c :: F => AllC P c /\ AllV P F

theorem onC_of {α : Type} (e : α -> Nat) (dc : Nat -> α) (s : α -> Bool) (N : Nat) :
    forall c : List (Bool × α), AllC (fun v => e v < N /\ dc (e v) = v) c ->
      OnC e s (tabL (fun p => s (dc p)) N) c
  | [], _ => True.intro
  | l :: c, h => And.intro
      (by rw [nth_tabL _ N _ h.1.1]; show s (dc (e l.2)) = s l.2; rw [h.1.2])
      (onC_of e dc s N c h.2)

theorem onF_of {α : Type} (e : α -> Nat) (dc : Nat -> α) (s : α -> Bool) (N : Nat) :
    forall F : List (List (Bool × α)), AllV (fun v => e v < N /\ dc (e v) = v) F ->
      OnF e s (tabL (fun p => s (dc p)) N) F
  | [], _ => True.intro
  | c :: F, h => And.intro (onC_of e dc s N c h.1) (onF_of e dc s N F h.2)

end Found.Pnp2221

#print axioms Found.Pnp2221.tabFrom
#print axioms Found.Pnp2221.tabL
#print axioms Found.Pnp2221.e_succ
#print axioms Found.Pnp2221.nth_tab
#print axioms Found.Pnp2221.nth_tabL
#print axioms Found.Pnp2221.AllC
#print axioms Found.Pnp2221.AllV
#print axioms Found.Pnp2221.onC_of
#print axioms Found.Pnp2221.onF_of
