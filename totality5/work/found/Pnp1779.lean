/-
  T330 piece 1779. found/Pnp1779 -- the witness list with the node-0 entry (route (a)-2, PNP_MAP note
  91 progress 430, completeness step H7-g3 (i)): with node 0 outside J (Pnp1777) the coverage of node
  1 needs an entry for node 0 in the witness list. Appending (0, F 0 []) to a consistent list keeps it
  consistent when node 0 has no predecessors (cons_add0): earlier entries keep their looked-up values
  (lk_app_some) since their predecessors off J already have entries, and the new entry is the value
  of block 0 from no predecessors. Coverage carries over (covw_add) and the looked-up values of
  covered nodes stay (vw_add), and node 0 now reads the block-0 value (vw_add0).

  mem_app1, lk_app_some, lk_app_none, covw_add, vw_add, vw_add0, cons_add0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1279

namespace Found.Pnp1779

set_option autoImplicit false

open Found.Pnp690 (look look_congr)
open Found.Pnp1279 (lk vw Cons CovW beq_self eq_of_beq)

theorem mem_app1 {β : Type} (x : β) : forall (w : List β) (e : β), e ∈ w ++ [x] -> e ∈ w \/ e = x
  | [], e, h => by
    cases h with
    | head => exact Or.inr rfl
    | tail _ h' => cases h'
  | y :: w, e, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app1 x w e h' with
      | inl hw => exact Or.inl (List.Mem.tail _ hw)
      | inr hx => exact Or.inr hx

theorem lk_app_some {α : Type} (x : Prod Nat α) : forall (w : List (Prod Nat α)) (u : Nat) (a : α),
    lk w u = some a -> lk (w ++ [x]) u = some a
  | [], _, _, h => by cases h
  | e :: w, u, a, h => by
    show (match Nat.beq e.1 u with | true => some e.2 | false => lk (w ++ [x]) u) = some a
    have h' : (match Nat.beq e.1 u with | true => some e.2 | false => lk w u) = some a := h
    cases hb : Nat.beq e.1 u with
    | true => rw [hb] at h'; exact h'
    | false => rw [hb] at h'; exact lk_app_some x w u a h'

theorem lk_app_none {α : Type} (x : Prod Nat α) : forall (w : List (Prod Nat α)) (u : Nat),
    lk w u = none -> lk (w ++ [x]) u = lk [x] u
  | [], _, _ => rfl
  | e :: w, u, h => by
    show (match Nat.beq e.1 u with | true => some e.2 | false => lk (w ++ [x]) u) = lk [x] u
    have h' : (match Nat.beq e.1 u with | true => some e.2 | false => lk w u) = none := h
    cases hb : Nat.beq e.1 u with
    | true => rw [hb] at h'; cases h'
    | false => rw [hb] at h'; exact lk_app_none x w u h'

theorem covw_add {α : Type} (pr : Nat -> List Nat) (J : Nat -> Bool) (w : List (Prod Nat α)) (x : Prod Nat α)
    (i : Nat) (h : CovW pr J w i) : CovW pr J (w ++ [x]) i := by
  intro u hu hJ
  obtain ⟨a, ha⟩ := h u hu hJ
  exact ⟨a, lk_app_some x w u a ha⟩

theorem vw_add {α : Type} (d : α) (J : Nat -> Bool) (g : Nat -> α) (w : List (Prod Nat α)) (x : Prod Nat α)
    (u : Nat) (h : J u = true \/ Exists fun a => lk w u = some a) : vw d J g (w ++ [x]) u = vw d J g w u := by
  show (match J u with | true => g u | false => match lk (w ++ [x]) u with | some a => a | none => d) =
    (match J u with | true => g u | false => match lk w u with | some a => a | none => d)
  cases hJ : J u with
  | true => rfl
  | false =>
    cases h with
    | inl ht => rw [hJ] at ht; exact Bool.noConfusion ht
    | inr q =>
      obtain ⟨a, ha⟩ := q
      show (match lk (w ++ [x]) u with | some a => a | none => d) = (match lk w u with | some a => a | none => d)
      rw [lk_app_some x w u a ha, ha]

theorem vw_add0 {α : Type} (d : α) (J : Nat -> Bool) (hJ : J 0 = false) (g : Nat -> α) (w : List (Prod Nat α))
    (v : α) (hn : lk w 0 = none) : vw d J g (w ++ [(0, v)]) 0 = v := by
  show (match J 0 with | true => g 0 | false => match lk (w ++ [(0, v)]) 0 with | some a => a | none => d) = v
  rw [hJ, lk_app_none (0, v) w 0 hn]
  rfl

theorem cons_add0 {α : Type} (d : α) (pr : Nat -> List Nat) (hp0 : pr 0 = []) (F : Nat -> List α -> α)
    (J : Nat -> Bool) (hJ : J 0 = false) (g : Nat -> α) (w : List (Prod Nat α)) (hc : Cons d pr F J g w) :
    Cons d pr F J g (w ++ [(0, F 0 [])]) := by
  intro e he
  cases mem_app1 (0, F 0 []) w e he with
  | inl hw =>
    obtain ⟨h1, h2, h3⟩ := hc e hw
    refine ⟨h1, covw_add pr J w _ e.1 h2, ?_⟩
    rw [h3]
    exact congrArg (F e.1) (look_congr _ _ _ (fun u hu => by
      cases hJu : J u with
      | true => exact (vw_add d J g w _ u (Or.inl hJu)).symm
      | false => exact (vw_add d J g w _ u (Or.inr (h2 u hu hJu))).symm))
  | inr hx =>
    rw [hx]
    refine ⟨hJ, fun u hu _ => ?_, ?_⟩
    · rw [hp0] at hu
      cases hu
    · show F 0 [] = F 0 (look (vw d J g (w ++ [(0, F 0 [])])) (pr 0))
      rw [hp0]
      rfl

end Found.Pnp1779

#print axioms Found.Pnp1779.mem_app1
#print axioms Found.Pnp1779.lk_app_some
#print axioms Found.Pnp1779.lk_app_none
#print axioms Found.Pnp1779.covw_add
#print axioms Found.Pnp1779.vw_add
#print axioms Found.Pnp1779.vw_add0
#print axioms Found.Pnp1779.cons_add0
