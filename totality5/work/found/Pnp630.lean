/-
  T330 piece 630. found/Pnp630 -- the stack of the search stays short (route W, algorithmic side:
  the state length bound needed by the while stage of Pnp613).

  Lay w t0 lo S: the stack is a sequence of groups, each of at most w entries with one count c,
  the counts strictly increasing from lo and at most t0. Popping keeps the layout (lay_pop), the
  rest after the top entry is laid out from the top count (lay_pop2), and pushing the children of
  a clause of width at most w at count t is a new group (step_lay). So along the binary loop the
  stack is laid out (iter_lay) and has at most (t0 + 1) w entries (lay_len, stack_len), each of
  count at most t0 (lay_all), and its code has length at most (t0 + 1) w (2 (2 t0 + 2 n + 2) + 2)
  (stack_code).
    * Lay, AllC, WdF;
    * lenA_app, lay_mono, lay_pop, lay_pop2, lay_head, kids_all, kids_len, uns_len, open_wd,
      step_lay, iter_lay, lay_len, lay_all, mem_app_or, stack_len, cE_len, stack_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp629
import lib.Semi

namespace Found.Pnp630

open Found.RootComp (Lit Clause CNF)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Pnp327 (upd uns firstOpen clSat)
open Found.Pnp607 (Asg kids)
open Found.Pnp614 (cList len_cList)
open Found.Pnp615 (vC len_vC)
open Found.Pnp622 (cE)
open Found.Pnp623 (stepC iterC)

/-- Every entry has count c. -/
def AllC (c : Nat) : List (Nat × Asg) -> Prop
  | [] => True
  | e :: S => e.1 = c /\ AllC c S

inductive Lay (w t0 : Nat) : Nat -> List (Nat × Asg) -> Prop
  | nil (lo : Nat) : lo <= t0 + 1 -> Lay w t0 lo []
  | grp (lo c : Nat) (G S : List (Nat × Asg)) : lo <= c -> c <= t0 -> AllC c G -> G.length <= w ->
      Lay w t0 (c + 1) S -> Lay w t0 lo (G ++ S)

/-- Every clause has width at most w. -/
def WdF (w : Nat) : CNF -> Prop
  | [] => True
  | C :: F => C.length <= w /\ WdF w F

theorem lenA_app : forall (x y : List (Nat × Asg)), (x ++ y).length = x.length + y.length
  | [], y => (Nat.zero_add _).symm
  | _ :: x, y => by
    show (x ++ y).length + 1 = x.length + 1 + y.length
    rw [lenA_app x y, Nat.add_assoc, Nat.add_comm y.length 1, ← Nat.add_assoc]

theorem lay_mono {w t0 lo lo' : Nat} {S : List (Nat × Asg)} (h : Lay w t0 lo S) (hl : lo' <= lo) : Lay w t0 lo' S := by
  cases h with
  | nil _ h0 => exact Lay.nil lo' (Nat.le_trans hl h0)
  | grp _ c G S h1 h2 h3 h4 h5 => exact Lay.grp lo' c G S (Nat.le_trans hl h1) h2 h3 h4 h5

theorem lay_pop {w t0 lo : Nat} {L : List (Nat × Asg)} (h : Lay w t0 lo L) :
    forall (e : Nat × Asg) (S' : List (Nat × Asg)), L = e :: S' -> Lay w t0 lo S' := by
  induction h with
  | nil _ _ => intro e S' he; cases he
  | grp lo c G S h1 h2 h3 h4 h5 ih =>
    intro e S' he
    cases G with
    | nil =>
      have he' : S = e :: S' := he
      exact lay_mono (ih e S' he') (Nat.le_trans h1 (Nat.le_succ c))
    | cons g G' =>
      have he' : g :: (G' ++ S) = e :: S' := he
      have e2 := (List.cons.inj he').2
      subst e2
      exact Lay.grp lo c G' S h1 h2 h3.2 (Nat.le_trans (Nat.le_succ _) h4) h5

theorem lay_pop2 {w t0 lo : Nat} {L : List (Nat × Asg)} (h : Lay w t0 lo L) :
    forall (e : Nat × Asg) (S' : List (Nat × Asg)), L = e :: S' -> Lay w t0 e.1 S' /\ lo <= e.1 /\ e.1 <= t0 := by
  induction h with
  | nil _ _ => intro e S' he; cases he
  | grp lo c G S h1 h2 h3 h4 h5 ih =>
    intro e S' he
    cases G with
    | nil =>
      have he' : S = e :: S' := he
      have ⟨r1, r2, r3⟩ := ih e S' he'
      exact ⟨r1, Nat.le_trans h1 (Nat.le_trans (Nat.le_succ c) r2), r3⟩
    | cons g G' =>
      have he' : g :: (G' ++ S) = e :: S' := he
      have e1 := (List.cons.inj he').1
      have e2 := (List.cons.inj he').2
      subst e2
      rw [← e1]
      have hc : g.1 = c := h3.1
      rw [hc]
      exact ⟨Lay.grp c c G' S (Nat.le_refl c) h2 h3.2 (Nat.le_trans (Nat.le_succ _) h4) h5, h1, h2⟩

theorem kids_all (t : Nat) : forall (rho : Asg) (C : Clause), AllC t (kids t rho C)
  | _, [] => True.intro
  | rho, l :: ls => ⟨rfl, kids_all t (upd rho l.2 (!l.1)) ls⟩

theorem kids_len (t : Nat) : forall (rho : Asg) (C : Clause), (kids t rho C).length = C.length
  | _, [] => rfl
  | rho, l :: ls => congrArg Nat.succ (kids_len t (upd rho l.2 (!l.1)) ls)

theorem uns_len (rho : Asg) : forall C : Clause, (uns rho C).length <= C.length
  | [] => Nat.le_refl 0
  | l :: C => by
    show (match rho l.2 with | none => l :: uns rho C | some _ => uns rho C).length <= C.length + 1
    cases rho l.2 with
    | none => exact Nat.succ_le_succ (uns_len rho C)
    | some _ => exact Nat.le_trans (uns_len rho C) (Nat.le_succ _)

theorem open_wd (w : Nat) (rho : Asg) (C : Clause) : forall F : CNF, WdF w F -> firstOpen rho F = some C -> C.length <= w
  | [], _, h => by cases h
  | D :: F, hF, h => by
    have h' : (match clSat rho D with | true => firstOpen rho F | false => some D) = some C := h
    cases hc : clSat rho D with
    | true =>
      rw [hc] at h'
      exact open_wd w rho C F hF.2 h'
    | false =>
      rw [hc] at h'
      cases h'
      exact hF.1

theorem step_lay (F : CNF) (n w t0 : Nat) (hW : WdF w F) (a : List Bool) (S : List (Nat × Asg)) (lo : Nat)
    (h : Lay w t0 lo S) : Exists fun lo' => Lay w t0 lo' (stepC F n a S).2 := by
  cases S with
  | nil => exact ⟨lo, h⟩
  | cons e S' =>
    cases e with
    | mk t rho =>
      cases t with
      | zero => exact ⟨lo, lay_pop h (0, rho) S' rfl⟩
      | succ t =>
        show Exists fun lo' => Lay w t0 lo' (match firstOpen rho F with
          | none => (Found.Pnp611.addP (Found.Pnp327.free rho n) a, S')
          | some C => (a, kids t rho (uns rho C) ++ S')).2
        cases hf : firstOpen rho F with
        | none => exact ⟨lo, lay_pop h (t + 1, rho) S' rfl⟩
        | some C =>
          have ⟨r1, _, r3⟩ := lay_pop2 h (t + 1, rho) S' rfl
          refine ⟨t, Lay.grp t t _ S' (Nat.le_refl t) (Nat.le_trans (Nat.le_succ t) r3) (kids_all t rho _) ?_ r1⟩
          rw [kids_len]
          exact Nat.le_trans (uns_len rho C) (open_wd w rho C F hW hf)

theorem iter_lay (F : CNF) (n w t0 : Nat) (hW : WdF w F) (x : List Bool × List (Nat × Asg)) (lo : Nat)
    (h : Lay w t0 lo x.2) : forall m : Nat, Exists fun lo' => Lay w t0 lo' (iterC F n m x).2
  | 0 => ⟨lo, h⟩
  | m + 1 => by
    have ⟨lo', h'⟩ := iter_lay F n w t0 hW x lo h m
    exact step_lay F n w t0 hW _ _ lo' h'

theorem m_succ (c w : Nat) : (c + 1) * w = w + c * w := by lib_nat

theorem lay_len {w t0 lo : Nat} {S : List (Nat × Asg)} (h : Lay w t0 lo S) : S.length + lo * w <= (t0 + 1) * w := by
  induction h with
  | nil lo h0 =>
    show 0 + lo * w <= (t0 + 1) * w
    rw [Nat.zero_add]
    exact Nat.mul_le_mul_right w h0
  | grp lo c G S h1 _ _ h4 _ ih =>
    rw [lenA_app]
    have e : G.length + S.length + lo * w <= S.length + (c + 1) * w := by
      rw [m_succ, Nat.add_comm G.length S.length]
      refine Nat.le_trans (Nat.le_of_eq (Nat.add_assoc S.length G.length (lo * w))) ?_
      exact Nat.add_le_add_left (Nat.add_le_add h4 (Nat.mul_le_mul_right w h1)) S.length
    exact Nat.le_trans e ih

theorem mem_app_or {e : Nat × Asg} : forall {G S : List (Nat × Asg)}, e ∈ G ++ S -> e ∈ G \/ e ∈ S
  | [], _, h => Or.inr h
  | g :: G, S, h => by
    have h0 : e ∈ g :: (G ++ S) := h
    cases h0 with
    | head _ => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_or h' with
      | inl h2 => exact Or.inl (List.Mem.tail _ h2)
      | inr h2 => exact Or.inr h2

theorem allC_mem {c : Nat} {e : Nat × Asg} : forall {G : List (Nat × Asg)}, AllC c G -> e ∈ G -> e.1 = c
  | [], _, h => by cases h
  | _ :: G, hA, h => by
    cases h with
    | head _ => exact hA.1
    | tail _ h' => exact allC_mem hA.2 h'

theorem lay_all {w t0 lo : Nat} {S : List (Nat × Asg)} (h : Lay w t0 lo S) : forall e, e ∈ S -> e.1 <= t0 := by
  induction h with
  | nil _ _ => intro e he; cases he
  | grp lo c G S _ h2 h3 _ _ ih =>
    intro e he
    cases mem_app_or he with
    | inl h' => rw [allC_mem h3 h']; exact h2
    | inr h' => exact ih e h'

/-- The stack has at most (t + 1) w entries along the loop from one entry of count t. -/
theorem stack_len (F : CNF) (n w t : Nat) (hw : 1 <= w) (hW : WdF w F) (a : List Bool) (rho : Asg) (m : Nat) :
    (iterC F n m (a, [(t, rho)])).2.length <= (t + 1) * w /\
    forall e, e ∈ (iterC F n m (a, [(t, rho)])).2 -> e.1 <= t := by
  have h0 : Lay w t 0 [(t, rho)] :=
    Lay.grp 0 t [(t, rho)] [] (Nat.zero_le t) (Nat.le_refl t) ⟨rfl, True.intro⟩ hw (Lay.nil (t + 1) (Nat.le_refl _))
  have ⟨lo, h⟩ := iter_lay F n w t hW (a, [(t, rho)]) 0 h0 m
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) (lay_len h), lay_all h⟩

theorem cE_len (n : Nat) (p : Nat × Asg) : (cE n p).length = p.1 + p.1 + 2 + (n + n) := by
  show (enc (tr p.1) (vC p.2 n)).length = _
  rw [enc_len, tr_len, len_vC]

theorem cE_le (n t : Nat) (p : Nat × Asg) (h : p.1 <= t) : (cE n p).length <= t + t + 2 + (n + n) := by
  rw [cE_len]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h h) 2) _

/-- The code of the stack is at most (t + 1) w (2 (2 t + 2 n + 2) + 2) long. -/
theorem stack_code (F : CNF) (n w t : Nat) (hw : 1 <= w) (hW : WdF w F) (a : List Bool) (rho : Asg) (m : Nat) :
    (cList (cE n) (iterC F n m (a, [(t, rho)])).2).length <= (t + 1) * w * (2 * (t + t + 2 + (n + n)) + 2) := by
  have ⟨h1, h2⟩ := stack_len F n w t hw hW a rho m
  exact Nat.le_trans (len_cList (cE n) _ _ (fun e he => cE_le n t e (h2 e he))) (Nat.mul_le_mul_right _ h1)

end Found.Pnp630

#print axioms Found.Pnp630.lenA_app
#print axioms Found.Pnp630.lay_mono
#print axioms Found.Pnp630.lay_pop
#print axioms Found.Pnp630.lay_pop2
#print axioms Found.Pnp630.kids_all
#print axioms Found.Pnp630.kids_len
#print axioms Found.Pnp630.uns_len
#print axioms Found.Pnp630.open_wd
#print axioms Found.Pnp630.step_lay
#print axioms Found.Pnp630.iter_lay
#print axioms Found.Pnp630.m_succ
#print axioms Found.Pnp630.lay_len
#print axioms Found.Pnp630.mem_app_or
#print axioms Found.Pnp630.allC_mem
#print axioms Found.Pnp630.lay_all
#print axioms Found.Pnp630.stack_len
#print axioms Found.Pnp630.cE_len
#print axioms Found.Pnp630.cE_le
#print axioms Found.Pnp630.stack_code
