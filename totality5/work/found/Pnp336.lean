/-
  T330 piece 336. found/Pnp336 -- counting satisfying assignments faster than exhaustive
  enumeration (route W, algorithmic side: #SAT for CNF of any clause width).

  countC runs the counting search of Pnp335 and also counts its leaves: its first component is
  count (countC_fst) and its second is the leaf count lv of the search of Pnp327 (countC_snd).
  With Pnp335.count_correct and Pnp334.lv_beats: on q(k+2)+r variables and clauses of at most
  k+1 literals, the search returns the exact number of satisfying assignments with a number of
  leaves that is below 2^(q(k+2)+r) by any constant factor C once q >= C d, d = 2^(k+2) - 1
  (sharp_sat); exhaustive counting visits all 2^n assignments.
    * padd, cwC, countC, cwC_fst, cwC_snd, count_none, count_some, countC_none, countC_some,
      lv_none, lv_some, countC_fst, countC_snd, sharp_sat.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp335

namespace Found.Pnp336

open Found.RootComp (Lit Clause CNF)
open Found.Pnp327 (upd free uns firstOpen lvW lv)
open Found.Pnp328 (Dist VB)
open Found.Pnp9 (pow2)
open Found.Pnp335 (cntW count cmp PF)

def padd (a b : Nat × Nat) : Nat × Nat := (a.1 + b.1, a.2 + b.2)

/-- Branching over the open literals, with the leaf count. -/
def cwC (c : (Nat -> Option Bool) -> Nat × Nat) (rho : Nat -> Option Bool) : Clause -> Nat × Nat
  | [] => (0, 1)
  | l :: ls => padd (c (upd rho l.2 l.1)) (cwC c (upd rho l.2 (!l.1)) ls)

/-- The counting search with its number of leaves. -/
def countC (F : CNF) (n : Nat) : Nat -> (Nat -> Option Bool) -> Nat × Nat
  | 0, _ => (0, 1)
  | t + 1, rho => match firstOpen rho F with
    | none => (2 ^ free rho n, 1)
    | some C => cwC (countC F n t) rho (uns rho C)

theorem cwC_fst (c : (Nat -> Option Bool) -> Nat × Nat) (s : (Nat -> Option Bool) -> Nat)
    (h : forall r, (c r).1 = s r) : forall (ls : Clause) (rho : Nat -> Option Bool), (cwC c rho ls).1 = cntW s rho ls
  | [], _ => rfl
  | l :: ls, rho => by
    show (c (upd rho l.2 l.1)).1 + (cwC c (upd rho l.2 (!l.1)) ls).1 = s (upd rho l.2 l.1) + cntW s (upd rho l.2 (!l.1)) ls
    rw [h, cwC_fst c s h ls]

theorem cwC_snd (c : (Nat -> Option Bool) -> Nat × Nat) (s : (Nat -> Option Bool) -> Nat)
    (h : forall r, (c r).2 = s r) : forall (ls : Clause) (rho : Nat -> Option Bool), (cwC c rho ls).2 = lvW s rho ls
  | [], _ => rfl
  | l :: ls, rho => by
    show (c (upd rho l.2 l.1)).2 + (cwC c (upd rho l.2 (!l.1)) ls).2 = s (upd rho l.2 l.1) + lvW s (upd rho l.2 (!l.1)) ls
    rw [h, cwC_snd c s h ls]

section
variable (F : CNF) (n t : Nat) (rho : Nat -> Option Bool)

theorem count_none (e : firstOpen rho F = none) : count F n (t + 1) rho = 2 ^ free rho n := by
  show (match firstOpen rho F with
    | none => 2 ^ free rho n
    | some C => cntW (count F n t) rho (uns rho C)) = _
  rw [e]

theorem count_some (C : Clause) (e : firstOpen rho F = some C) :
    count F n (t + 1) rho = cntW (count F n t) rho (uns rho C) := by
  show (match firstOpen rho F with
    | none => 2 ^ free rho n
    | some C => cntW (count F n t) rho (uns rho C)) = _
  rw [e]

theorem countC_none (e : firstOpen rho F = none) : countC F n (t + 1) rho = (2 ^ free rho n, 1) := by
  show (match firstOpen rho F with
    | none => ((2 ^ free rho n, 1) : Nat × Nat)
    | some C => cwC (countC F n t) rho (uns rho C)) = _
  rw [e]

theorem countC_some (C : Clause) (e : firstOpen rho F = some C) :
    countC F n (t + 1) rho = cwC (countC F n t) rho (uns rho C) := by
  show (match firstOpen rho F with
    | none => ((2 ^ free rho n, 1) : Nat × Nat)
    | some C => cwC (countC F n t) rho (uns rho C)) = _
  rw [e]

theorem lv_none (e : firstOpen rho F = none) : lv F (t + 1) rho = 1 := by
  show (match firstOpen rho F with
    | none => 1
    | some C => lvW (lv F t) rho (uns rho C)) = _
  rw [e]

theorem lv_some (C : Clause) (e : firstOpen rho F = some C) :
    lv F (t + 1) rho = lvW (lv F t) rho (uns rho C) := by
  show (match firstOpen rho F with
    | none => 1
    | some C => lvW (lv F t) rho (uns rho C)) = _
  rw [e]

end

theorem countC_fst (F : CNF) (n : Nat) : forall (t : Nat) (rho : Nat -> Option Bool),
    (countC F n t rho).1 = count F n t rho
  | 0, _ => rfl
  | t + 1, rho => by
    cases e : firstOpen rho F with
    | none => rw [countC_none F n t rho e, count_none F n t rho e]
    | some C =>
      rw [countC_some F n t rho C e, count_some F n t rho C e]
      exact cwC_fst _ _ (fun r => countC_fst F n t r) _ _

theorem countC_snd (F : CNF) (n : Nat) : forall (t : Nat) (rho : Nat -> Option Bool),
    (countC F n t rho).2 = lv F t rho
  | 0, _ => rfl
  | t + 1, rho => by
    cases e : firstOpen rho F with
    | none => rw [countC_none F n t rho e, lv_none F t rho e]
    | some C =>
      rw [countC_some F n t rho C e, lv_some F t rho C e]
      exact cwC_snd _ _ (fun r => countC_snd F n t r) _ _

/-- #SAT for clauses of at most k+1 literals: the search returns the exact number of satisfying
    assignments of the n = q(k+2)+r variables, and C times its number of leaves stays within
    2^(k+2)^q 2^r = 2^n once q >= C d. -/
theorem sharp_sat (k q r d C : Nat) (hd : 1 + d = pow2 (k + 2)) (hq : C * d <= q) (F : CNF)
    (hF : forall C, C ∈ F -> Dist C /\ VB (q * (k + 2) + r) C /\ C.length <= k + 1) :
    (countC F (q * (k + 2) + r) (q * (k + 2) + r + 1) (fun _ => none)).1
        = cmp (PF F) (q * (k + 2) + r) (fun _ => none) /\
      C * (countC F (q * (k + 2) + r) (q * (k + 2) + r + 1) (fun _ => none)).2
        <= pow2 (k + 2) ^ q * pow2 r := by
  constructor
  · rw [countC_fst]
    exact Found.Pnp335.count_correct F _ (fun C hC => And.intro (hF C hC).1 (hF C hC).2.1)
  · rw [countC_snd]
    exact Found.Pnp334.lv_beats k q r d C hd hq F hF _

end Found.Pnp336

#print axioms Found.Pnp336.cwC_fst
#print axioms Found.Pnp336.cwC_snd
#print axioms Found.Pnp336.count_none
#print axioms Found.Pnp336.count_some
#print axioms Found.Pnp336.countC_none
#print axioms Found.Pnp336.countC_some
#print axioms Found.Pnp336.lv_none
#print axioms Found.Pnp336.lv_some
#print axioms Found.Pnp336.countC_fst
#print axioms Found.Pnp336.countC_snd
#print axioms Found.Pnp336.sharp_sat
