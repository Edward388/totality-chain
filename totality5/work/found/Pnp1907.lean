/-
  T330 piece 1907. found/Pnp1907 -- the checks through consistent lists with nodes below j (route
  (a)-2, PNP_MAP note 91 progress 576, completeness step H9d1e25-10c): the induction frame (ind_frame,
  Pnp1768) uses its step only through the easy direction of chk_iff (Pnp1283), on the list mkW of the
  covering list covL pr J j: the cone lists of the predecessors of j off J. Every node of a cone list
  of u is at most u (cone_node_lt, from cone_sub of Pnp1281), so every node of covL pr J j is below j
  (catL_lt; list membership in an append by hand, mem_app_or) and so is every entry of mkW (mkW_fst).
  So the direction holds when the checks are asked only through consistent lists whose nodes are below
  j (chk_iffB). This lets the checker's step be moved from the block string's table skeleton to the
  fixed one, which agree only on nodes up to the block (PNP_MAP progress 574-575).

  mem_app_or, cone_node_lt, catL_lt, mkW_fst, chk_iffB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1283

namespace Found.Pnp1907

set_option autoImplicit false

open Found.Pnp690 (look)
open Found.Pnp755 (uJ)
open Found.Pnp1279 (vw Cons CovW mkW cons_closed lk_map)
open Found.Pnp1281 (coneL)
open Found.Pnp1282 (Up Inc)
open Found.Pnp1283 (valW catL covL)

theorem mem_app_or {x : Nat} : forall (A B : List Nat), x ∈ A ++ B -> x ∈ A \/ x ∈ B
  | [], _, h => Or.inr h
  | _ :: A, B, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_or A B h' with
      | inl ha => exact Or.inl (List.Mem.tail _ ha)
      | inr hb => exact Or.inr hb

theorem cone_node_lt (pr : Nat -> List Nat) (J : Nat -> Bool) (u x : Nat) (h : x ∈ coneL pr J u) : x < u + 1 := by
  cases Found.Pnp1281.cone_sub pr J u x (Found.Pnp1223.rng (u + 1)) [] h with
  | inl q => cases q
  | inr q => exact Found.Pnp1281.mem_rng_lt x (u + 1) q

theorem catL_lt (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) :
    forall (us : List Nat), (forall u, u ∈ us -> u < j) -> forall x, x ∈ catL pr J us -> x < j
  | [], _, _, h => nomatch h
  | u :: us, hu, x, h => by
    have h' : x ∈ (match J u with | true => [] | false => coneL pr J u) ++ catL pr J us := h
    cases mem_app_or _ _ h' with
    | inl ha =>
      cases hJ : J u with
      | true => rw [hJ] at ha; cases ha
      | false =>
        rw [hJ] at ha
        exact Nat.lt_of_lt_of_le (cone_node_lt pr J u x ha) (hu u (List.Mem.head _))
    | inr hb => exact catL_lt pr J j us (fun v hv => hu v (List.Mem.tail _ hv)) x hb

theorem mkW_fst {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α) :
    forall (L : List Nat) (e : Prod Nat α), e ∈ mkW d pr F J g L -> e.1 ∈ L
  | [], _, h => nomatch h
  | _ :: L, e, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mkW_fst d pr F J g L e h')

theorem chk_iffB {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (hpr : forall j i, i ∈ pr j -> i < j) (N M B : Nat) (hB : forall j, (pr j).length * M <= B)
    (hM : forall j, j < N + 1 -> forall l, Up pr J j l -> Inc l -> l.length <= M)
    (Q : Nat -> α -> List α -> Prop)
    (h : forall j, j < N + 1 -> forall w, (forall e, e ∈ w -> e.1 < j) -> w.length <= B -> Cons d pr F J g w ->
      CovW pr J w j -> Q j (valW d pr F J g w j) (look (vw d J g w) (pr j))) :
    forall j, j < N + 1 -> Q j (uJ d pr F J g j) (look (uJ d pr F J g) (pr j)) := by
  intro j hj
  let w := mkW d pr F J g (covL pr J j)
  have hc : Cons d pr F J g w := cons_closed d pr F J g hpr (covL pr J j) (Found.Pnp1283.catL_closed pr J hpr (pr j))
  have hcov : CovW pr J w j := fun u hu hJu =>
    ⟨_, lk_map d pr F J g (covL pr J j) u (Found.Pnp1283.catL_mem pr J hpr u hJu (pr j) hu)⟩
  have hlen : w.length <= B := by
    show (mkW d pr F J g (covL pr J j)).length <= B
    rw [Found.Pnp1283.len_mkW]
    refine Nat.le_trans (Found.Pnp1283.catL_len pr J M (pr j) (fun u hu _ => ?_)) (hB j)
    exact Found.Pnp1283.cone_le pr J u M (hM u (Nat.lt_trans (hpr j u hu) hj))
  have hbd : forall e, e ∈ w -> e.1 < j := fun e he =>
    catL_lt pr J j (pr j) (hpr j) e.1 (mkW_fst d pr F J g (covL pr J j) e he)
  have q := h j hj w hbd hlen hc hcov
  rw [Found.Pnp1283.valW_eq d pr F J g hpr w hc j hcov, Found.Pnp1283.look_eq d pr F J g hpr w hc j hcov] at q
  exact q

end Found.Pnp1907

#print axioms Found.Pnp1907.mem_app_or
#print axioms Found.Pnp1907.cone_node_lt
#print axioms Found.Pnp1907.catL_lt
#print axioms Found.Pnp1907.mkW_fst
#print axioms Found.Pnp1907.chk_iffB
