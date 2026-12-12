/-
  T330 piece 331. found/Pnp331 -- the branching search makes at most twice as many calls as it has
  leaves (route W, algorithmic side: the running time is the number of calls times the cost of one
  call).

  cn counts the calls of solve (cnW over the open literals of the first open clause). A call with
  j open literals has j subcalls and j + 1 leaves below it (the last for the falsified clause), so
  cn + 1 <= lv + lv (cnW_le, cn_le). With Pnp330 the search on a 3-CNF over 4k + r variables
  (r <= 3) makes fewer than 2 * 15^k * 8 calls (cn_fast).
    * cnW, cn; cnW_le, cn_le, cn_fast.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp330

namespace Found.Pnp331

open Found.RootComp (Clause CNF)
open Found.Pnp327 (upd firstOpen uns lvW lv)
open Found.Pnp328 (Dist VB)
open Found.Pnp330 (T lv_fast)

def cnW (c : (Nat -> Option Bool) -> Nat) (rho : Nat -> Option Bool) : Clause -> Nat
  | [] => 0
  | l :: ls => c (upd rho l.2 l.1) + cnW c (upd rho l.2 (!l.1)) ls

/-- The number of calls of solve. -/
def cn (F : CNF) : Nat -> (Nat -> Option Bool) -> Nat
  | 0, _ => 1
  | t + 1, rho => match firstOpen rho F with
    | none => 1
    | some C => 1 + cnW (cn F t) rho (uns rho C)

theorem cnW_le (c d : (Nat -> Option Bool) -> Nat) (h : forall r, c r + 1 <= d r + d r) :
    forall (ls : Clause) (rho : Nat -> Option Bool), cnW c rho ls + 2 <= lvW d rho ls + lvW d rho ls
  | [], _ => Nat.le_refl 2
  | l :: ls, rho => by
    show c (upd rho l.2 l.1) + cnW c (upd rho l.2 (!l.1)) ls + 2 <=
      d (upd rho l.2 l.1) + lvW d (upd rho l.2 (!l.1)) ls + (d (upd rho l.2 l.1) + lvW d (upd rho l.2 (!l.1)) ls)
    have a := h (upd rho l.2 l.1)
    have b := cnW_le c d h ls (upd rho l.2 (!l.1))
    have e : d (upd rho l.2 l.1) + lvW d (upd rho l.2 (!l.1)) ls + (d (upd rho l.2 l.1) + lvW d (upd rho l.2 (!l.1)) ls) =
        (d (upd rho l.2 l.1) + d (upd rho l.2 l.1)) + (lvW d (upd rho l.2 (!l.1)) ls + lvW d (upd rho l.2 (!l.1)) ls) := by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (lvW d (upd rho l.2 (!l.1)) ls) (d (upd rho l.2 l.1))]
    rw [e, Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_succ _) _) (Nat.add_le_add a b)

theorem cn_le (F : CNF) : forall (t : Nat) (rho : Nat -> Option Bool), cn F t rho + 1 <= lv F t rho + lv F t rho
  | 0, _ => Nat.le_refl 2
  | t + 1, rho => by
    cases e : firstOpen rho F with
    | none =>
      have t1 : cn F (t + 1) rho = 1 := by
        show (match firstOpen rho F with | none => 1 | some C => 1 + cnW (cn F t) rho (uns rho C)) = 1
        rw [e]
      have t2 : lv F (t + 1) rho = 1 := by
        show (match firstOpen rho F with | none => 1 | some C => lvW (lv F t) rho (uns rho C)) = 1
        rw [e]
      rw [t1, t2]
      exact Nat.le_refl 2
    | some C =>
      have t1 : cn F (t + 1) rho = 1 + cnW (cn F t) rho (uns rho C) := by
        show (match firstOpen rho F with | none => 1 | some C => 1 + cnW (cn F t) rho (uns rho C)) = _
        rw [e]
      have t2 : lv F (t + 1) rho = lvW (lv F t) rho (uns rho C) := by
        show (match firstOpen rho F with | none => 1 | some C => lvW (lv F t) rho (uns rho C)) = _
        rw [e]
      rw [t1, t2, Nat.add_comm 1, Nat.add_assoc]
      exact cnW_le (cn F t) (lv F t) (cn_le F t) (uns rho C) rho

/-- On a 3-CNF over 4k + r variables (r <= 3): fewer than 2 * 15^k * 8 calls. -/
theorem cn_fast (F : CNF) (k r : Nat) (hr : r <= 3)
    (hF : forall C, C ∈ F -> Dist C /\ VB (4 * k + r) C /\ C.length <= 3) (t : Nat) :
    cn F t (fun _ => none) + 1 <= T k 8 + T k 8 :=
  Nat.le_trans (cn_le F t _) (Nat.add_le_add (lv_fast F k r hr hF t) (lv_fast F k r hr hF t))

end Found.Pnp331

#print axioms Found.Pnp331.cnW_le
#print axioms Found.Pnp331.cn_le
#print axioms Found.Pnp331.cn_fast
