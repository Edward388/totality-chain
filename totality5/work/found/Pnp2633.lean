/-
  T330 piece 2633. found/Pnp2633 -- W53s attack (a), step a4a: renaming the free variables after the restriction.
  After the greedy restriction (Pnp2631) the fixed variables are set to true and the free ones are renamed in order:
  free variable i becomes y (rk i), where rk i counts the free variables below i (xr). Then AND over all N variables
  is AND over the fc free ones (and_xr). A linear form sum_i a_i x_i is, mod 6, the constant fixS (the fixed part)
  plus the literal count of lits, in which free variable i appears md 6 (a_i) times (lsum_mod). lits has at most
  5 literals per free variable of the support (len_lits), and every literal names a renamed variable below fc (vl_lits).
    * rk, xr, rep, lits, fixS, mem6, cnt_app, cnt_rep, h6, lsum_mod, len_rep, len_lits, vl_rep, vl_app, vl_lits,
      lt_succ_cases, and_core, andD_iff, bool_eq, and_xr.
  CIC dependence: none.
-/
import found.Pnp2631
import found.Pnp2542
namespace Found.Pnp2633
set_option autoImplicit false
open LibMod (md)

def rk (fr : Nat -> Bool) (i : Nat) : Nat := Found.Pnp2625.cntF fr i

/-- Fixed variables are true; free variable i reads y (rk i). -/
def xr (fr y : Nat -> Bool) (i : Nat) : Bool := cond (fr i) (y (rk fr i)) true

def rep (l : Prod Bool Nat) : Nat -> List (Prod Bool Nat)
  | 0 => []
  | k + 1 => l :: rep l k

def lits (a : Nat -> Nat) (fr : Nat -> Bool) : Nat -> List (Prod Bool Nat)
  | 0 => []
  | i + 1 => cond (fr i) (rep (true, rk fr i) (md 6 (a i))) [] ++ lits a fr i

def fixS (a : Nat -> Nat) (fr : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | i + 1 => fixS a fr i + cond (fr i) 0 (a i)

/-- The support of a linear form mod 6. -/
def mem6 (a : Nat -> Nat) (i : Nat) : Bool := !(Nat.beq (md 6 (a i)) 0)

theorem cnt_app (x : Nat -> Bool) : forall L M : List (Prod Bool Nat),
    Found.Pnp2497.cntF x (L ++ M) = Found.Pnp2497.cntF x L + Found.Pnp2497.cntF x M
  | [], M => (Nat.zero_add _).symm
  | l :: L, M => by
    show cond (Found.Pnp2497.lvF x l) (Found.Pnp2497.cntF x (L ++ M) + 1) (Found.Pnp2497.cntF x (L ++ M)) =
      cond (Found.Pnp2497.lvF x l) (Found.Pnp2497.cntF x L + 1) (Found.Pnp2497.cntF x L) + Found.Pnp2497.cntF x M
    rw [cnt_app x L M]
    cases Found.Pnp2497.lvF x l
    · rfl
    · show Found.Pnp2497.cntF x L + Found.Pnp2497.cntF x M + 1 = Found.Pnp2497.cntF x L + 1 + Found.Pnp2497.cntF x M
      exact Nat.add_right_comm _ _ _

theorem cnt_rep (x : Nat -> Bool) (i : Nat) : forall k, Found.Pnp2497.cntF x (rep (true, i) k) = cond (x i) k 0
  | 0 => by cases x i <;> rfl
  | k + 1 => by
    show cond (x i) (Found.Pnp2497.cntF x (rep (true, i) k) + 1) (Found.Pnp2497.cntF x (rep (true, i) k)) = _
    rw [cnt_rep x i k]
    cases x i <;> rfl

theorem h6 : 0 < 6 := Nat.succ_pos 5

/-- **Mod 6, the linear form is the fixed part plus the literal count.** -/
theorem lsum_mod (a : Nat -> Nat) (fr y : Nat -> Bool) : forall N,
    md 6 (Found.Pnp2578.lsum a (xr fr y) N) = md 6 (fixS a fr N + Found.Pnp2497.cntF y (lits a fr N))
  | 0 => rfl
  | N + 1 => by
    have ih := lsum_mod a fr y N
    show md 6 (Found.Pnp2578.lsum a (xr fr y) N + cond (xr fr y N) (a N) 0) =
      md 6 (fixS a fr N + cond (fr N) 0 (a N) +
        Found.Pnp2497.cntF y (cond (fr N) (rep (true, rk fr N) (md 6 (a N))) [] ++ lits a fr N))
    rw [cnt_app]
    generalize Found.Pnp2578.lsum a (xr fr y) N = L at ih
    generalize fixS a fr N = F at ih
    generalize Found.Pnp2497.cntF y (lits a fr N) = C at ih
    unfold xr
    cases fr N with
    | false =>
      show md 6 (L + a N) = md 6 (F + a N + (0 + C))
      rw [<- LibMod.md_add_l h6 L, ih, LibMod.md_add_l h6]
      have e : F + C + a N = F + a N + (0 + C) := by lib_nat
      rw [e]
    | true =>
      show md 6 (L + cond (y (rk fr N)) (a N) 0) = md 6 (F + 0 + (Found.Pnp2497.cntF y (rep (true, rk fr N) (md 6 (a N))) + C))
      rw [cnt_rep]
      cases y (rk fr N) with
      | false =>
        show md 6 (L + 0) = md 6 (F + 0 + (0 + C))
        have e : F + 0 + (0 + C) = F + C := by lib_nat
        rw [e, Nat.add_zero, ih]
      | true =>
        show md 6 (L + a N) = md 6 (F + 0 + (md 6 (a N) + C))
        have e : F + 0 + (md 6 (a N) + C) = md 6 (a N) + (F + C) := by lib_nat
        rw [e, LibMod.md_add_l h6, <- LibMod.md_add_l h6 L, ih, LibMod.md_add_l h6, Nat.add_comm]

theorem len_rep (l : Prod Bool Nat) : forall k, (rep l k).length = k
  | 0 => rfl
  | k + 1 => congrArg (fun q => q + 1) (len_rep l k)

/-- **At most 5 literals per free variable of the support.** -/
theorem len_lits (a : Nat -> Nat) (fr : Nat -> Bool) : forall N,
    (lits a fr N).length ≤ 5 * Found.Pnp2625.sc fr (mem6 a) N
  | 0 => Nat.le_refl 0
  | N + 1 => by
    have ih := len_lits a fr N
    show (cond (fr N) (rep (true, rk fr N) (md 6 (a N))) [] ++ lits a fr N).length ≤
      5 * (Found.Pnp2625.sc fr (mem6 a) N + cond (fr N && mem6 a N) 1 0)
    rw [Found.Pnp2621.len_app', Nat.mul_add]
    cases fr N with
    | false =>
      show 0 + (lits a fr N).length ≤ 5 * Found.Pnp2625.sc fr (mem6 a) N + 5 * 0
      rw [Nat.zero_add]; exact ih
    | true =>
      show (rep (true, rk fr N) (md 6 (a N))).length + (lits a fr N).length ≤
        5 * Found.Pnp2625.sc fr (mem6 a) N + 5 * cond (mem6 a N) 1 0
      rw [len_rep, Nat.add_comm]
      unfold mem6
      cases e : Nat.beq (md 6 (a N)) 0 with
      | true =>
        rw [LibMod.beq_true e]
        show (lits a fr N).length + 0 ≤ 5 * Found.Pnp2625.sc fr (mem6 a) N + 5 * 0
        exact ih
      | false =>
        show (lits a fr N).length + md 6 (a N) ≤ 5 * Found.Pnp2625.sc fr (mem6 a) N + 5 * 1
        exact Nat.add_le_add ih (Nat.le_of_lt_succ (LibMod.md_lt h6 (a N)))

theorem vl_rep (M : Nat) (l : Prod Bool Nat) (h : l.2 < M) : forall k, Found.Pnp2468.VL M (rep l k)
  | 0 => True.intro
  | k + 1 => ⟨h, vl_rep M l h k⟩

theorem vl_app (M : Nat) : forall L R : List (Prod Bool Nat), Found.Pnp2468.VL M L -> Found.Pnp2468.VL M R ->
    Found.Pnp2468.VL M (L ++ R)
  | [], _, _, hR => hR
  | _ :: L, R, hL, hR => ⟨hL.1, vl_app M L R hL.2 hR⟩

/-- **Every literal names a renamed variable below fc.** -/
theorem vl_lits (a : Nat -> Nat) (fr : Nat -> Bool) : forall N M, Found.Pnp2625.fc fr N ≤ M ->
    Found.Pnp2468.VL M (lits a fr N)
  | 0, _, _ => True.intro
  | N + 1, M, h => by
    have h' : Found.Pnp2625.cntF fr N + cond (fr N) 1 0 ≤ M := h
    show Found.Pnp2468.VL M (cond (fr N) (rep (true, rk fr N) (md 6 (a N))) [] ++ lits a fr N)
    cases e : fr N with
    | false =>
      rw [e] at h'
      exact vl_lits a fr N M h'
    | true =>
      rw [e] at h'
      have hl : rk fr N < M := h'
      exact vl_app M _ _ (vl_rep M (true, rk fr N) hl _) (vl_lits a fr N M (Nat.le_of_succ_le h'))

theorem lt_succ_cases : forall i N : Nat, i < N + 1 -> i < N \/ i = N
  | 0, 0, _ => Or.inr rfl
  | 0, N + 1, _ => Or.inl (Nat.succ_pos N)
  | i + 1, 0, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero i)
  | i + 1, N + 1, h => (lt_succ_cases i N (Nat.lt_of_succ_lt_succ h)).elim
      (fun h' => Or.inl (Nat.succ_lt_succ h')) (fun e => Or.inr (congrArg (fun q => q + 1) e))

theorem and_core (fr y : Nat -> Bool) : forall N,
    (forall i, i < N -> xr fr y i = true) <-> (forall j, j < Found.Pnp2625.fc fr N -> y j = true)
  | 0 => ⟨fun _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | N + 1 => by
    have ih := and_core fr y N
    show _ <-> (forall j, j < Found.Pnp2625.cntF fr N + cond (fr N) 1 0 -> y j = true)
    cases e : fr N with
    | false =>
      constructor
      · intro h j hj; exact ih.1 (fun i hi => h i (Nat.lt_succ_of_lt hi)) j hj
      · intro h i hi
        cases lt_succ_cases i N hi with
        | inl hl => exact ih.2 h i hl
        | inr he => rw [he]; show cond (fr N) _ true = true; rw [e]; rfl
    | true =>
      constructor
      · intro h j hj
        cases lt_succ_cases j _ hj with
        | inl hl => exact ih.1 (fun i hi => h i (Nat.lt_succ_of_lt hi)) j hl
        | inr he =>
          have hN := h N (Nat.lt_succ_self N)
          revert hN; show cond (fr N) (y (rk fr N)) true = true -> y j = true; rw [e, he]; exact id
      · intro h i hi
        cases lt_succ_cases i N hi with
        | inl hl => exact ih.2 (fun j hj => h j (Nat.lt_succ_of_lt hj)) i hl
        | inr he =>
          rw [he]; show cond (fr N) (y (rk fr N)) true = true; rw [e]
          exact h _ (Nat.lt_succ_self _)

theorem andD_iff (x : Nat -> Bool) : forall N, LibAccDagAnd.andB x N = true <-> forall i, i < N -> x i = true
  | 0 => ⟨fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
  | N + 1 => by
    have ih := andD_iff x N
    show (LibAccDagAnd.andB x N && x N) = true <-> _
    constructor
    · intro h i hi
      cases ha : LibAccDagAnd.andB x N with
      | false => rw [ha] at h; cases h
      | true =>
        rw [ha] at h
        cases lt_succ_cases i N hi with
        | inl hl => exact ih.1 ha i hl
        | inr he => rw [he]; exact h
    · intro h
      rw [ih.2 (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]; rfl

theorem bool_eq (a b : Bool) (h : a = true <-> b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact h.2 rfl
  · exact (h.1 rfl).symm
  · rfl

/-- **AND over the restricted input is AND over the free variables.** -/
theorem and_xr (fr y : Nat -> Bool) (N : Nat) :
    LibAccDagAnd.andB (xr fr y) N = Found.Pnp2468.andB (Found.Pnp2625.fc fr N) y :=
  bool_eq _ _ ((andD_iff _ N).trans ((and_core fr y N).trans (Found.Pnp2540.and_iff _ y).symm))

end Found.Pnp2633

#print axioms Found.Pnp2633.cnt_app
#print axioms Found.Pnp2633.cnt_rep
#print axioms Found.Pnp2633.h6
#print axioms Found.Pnp2633.lsum_mod
#print axioms Found.Pnp2633.len_rep
#print axioms Found.Pnp2633.len_lits
#print axioms Found.Pnp2633.vl_rep
#print axioms Found.Pnp2633.vl_app
#print axioms Found.Pnp2633.vl_lits
#print axioms Found.Pnp2633.lt_succ_cases
#print axioms Found.Pnp2633.and_core
#print axioms Found.Pnp2633.andD_iff
#print axioms Found.Pnp2633.bool_eq
#print axioms Found.Pnp2633.and_xr
