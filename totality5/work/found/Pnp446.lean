/-
  T330 piece 446. found/Pnp446 -- the regions of the switching algorithm and their paths (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3).

  The switching algorithm goes through D_1, ..., D_m from a restriction rho. For D_i it either does
  not target it (one region, where D_i is the width-k DNF of its short paths, Pnp444; rho is not
  changed) or targets it along one full path q of length > k of its canonical tree under the
  current restriction (one region per such path; rho is extended by q). regs k Ds rho lists the
  regions as pairs (concatenated targeted paths, mask of targeted DNFs). A full path of a tree that
  queries only free variables followed by a path of the tree grafted at its leaf is a path of the
  grafted tree (graft_join), so the path of a region is a path, to a leaf, of the canonical tree of
  the targeted subsequence (Pnp426.seqT; reg_follows).
    * fullP, longF, bindL, regs;
    * fullP_follows, mem_bindL, mem_longF, good_l, good_r, graft_join, reg_follows.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp445

namespace Found.Pnp446

open Found.Pnp327 (upd)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp341 (Follows)
open Found.Pnp343 (NF Good ct_good)
open Found.Pnp344 (updL)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp373 (filtB mem_filtB)
open Found.Pnp423 (graft)
open Found.Pnp426 (seqT)
open Found.Pnp439 (sel)

/-- All root-to-leaf paths. -/
def fullP : DT -> List (List (Nat × Bool))
  | .leaf _ => [[]]
  | .node v l r => (fullP l).map (List.cons (v, false)) ++ (fullP r).map (List.cons (v, true))

/-- Root-to-leaf paths longer than k. -/
def longF (k : Nat) (T : DT) : List (List (Nat × Bool)) := filtB (fun q => Nat.blt k q.length) (fullP T)

def bindL {α β : Type} : List α -> (α -> List β) -> List β
  | [], _ => []
  | x :: l, f => f x ++ bindL l f

/-- The regions: (targeted paths, mask of targeted DNFs). -/
def regs (k : Nat) : List DNF -> (Nat -> Option Bool) -> List (List (Nat × Bool) × List Bool)
  | [], _ => [([], [])]
  | D :: Ds, rho => (regs k Ds rho).map (fun pm => (pm.1, false :: pm.2)) ++
      bindL (longF k (ct D rho)) (fun q => (regs k Ds (updL rho q)).map (fun pm => (q ++ pm.1, true :: pm.2)))

theorem fullP_follows : forall (T : DT) (q : List (Nat × Bool)), q ∈ fullP T -> Exists fun c => Follows q T (.leaf c)
  | .leaf b, q, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; exact ⟨b, rfl⟩
    | inr h' => exact nomatch h'
  | .node v l r, q, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨q', hq', e⟩ := mem_map_inv _ _ q h1
      obtain ⟨c, hc⟩ := fullP_follows l q' hq'
      rw [e]; exact ⟨c, rfl, hc⟩
    | inr h2 =>
      obtain ⟨q', hq', e⟩ := mem_map_inv _ _ q h2
      obtain ⟨c, hc⟩ := fullP_follows r q' hq'
      rw [e]; exact ⟨c, rfl, hc⟩

theorem mem_bindL {α β : Type} (f : α -> List β) (y : β) : forall l : List α, y ∈ bindL l f ->
    Exists fun x => x ∈ l /\ y ∈ f x
  | [], h => nomatch h
  | x :: l, h => by
    cases mem_app_inv _ _ h with
    | inl h1 => exact ⟨x, List.Mem.head l, h1⟩
    | inr h2 =>
      obtain ⟨x', hx', hy⟩ := mem_bindL f y l h2
      exact ⟨x', List.Mem.tail x hx', hy⟩

theorem mem_longF (k : Nat) (T : DT) (q : List (Nat × Bool)) (h : q ∈ longF k T) :
    (Exists fun c => Follows q T (.leaf c)) /\ k < q.length := by
  have h' := mem_filtB _ _ q h
  exact And.intro (fullP_follows T q h'.1) (Nat.le_of_ble_eq_true h'.2)

theorem good_l (rho : Nat -> Option Bool) (v : Nat) (l r : DT) (hg : Good rho (.node v l r)) :
    Good (upd rho v false) l :=
  fun q T2 hq => (hg ((v, false) :: q) T2 ⟨rfl, hq⟩).2

theorem good_r (rho : Nat -> Option Bool) (v : Nat) (l r : DT) (hg : Good rho (.node v l r)) :
    Good (upd rho v true) r :=
  fun q T2 hq => (hg ((v, true) :: q) T2 ⟨rfl, hq⟩).2

/-- A full path of a tree on free variables, then a path of the grafted tree at its leaf. -/
theorem graft_join (g : (Nat -> Option Bool) -> DT) :
    forall (T : DT) (rho : Nat -> Option Bool) (q p2 : List (Nat × Bool)) (c : Bool) (T' : DT),
      Good rho T -> Follows q T (.leaf c) -> Follows p2 (g (updL rho q)) T' -> Follows (q ++ p2) (graft g T rho) T'
  | .leaf _, rho, [], p2, _, T', _, _, h2 => h2
  | .leaf _, _, _ :: _, _, _, _, _, h1, _ => False.elim h1
  | .node _ _ _, _, [], _, _, _, _, h1, _ => nomatch h1
  | .node v l r, rho, (w, b) :: q, p2, c, T', hg, h1, h2 => by
    have hv : rho v = none := (hg [(v, false)] l ⟨rfl, rfl⟩).1
    have gr : graft g (.node v l r) rho = .node v (graft g l (upd rho v false)) (graft g r (upd rho v true)) := by
      show (match rho v with
        | some true => graft g r rho
        | some false => graft g l rho
        | none => DT.node v (graft g l (upd rho v false)) (graft g r (upd rho v true))) = _
      rw [hv]
    rw [gr]
    obtain ⟨ew, h1'⟩ := h1
    rw [ew] at h2
    rw [ew]
    cases b with
    | true =>
      exact ⟨rfl, graft_join g r (upd rho v true) q p2 c T' (good_r rho v l r hg) h1' h2⟩
    | false =>
      exact ⟨rfl, graft_join g l (upd rho v false) q p2 c T' (good_l rho v l r hg) h1' h2⟩

/-- The path of a region follows the canonical tree of the targeted subsequence. -/
theorem reg_follows (h : (Nat -> Option Bool) -> DT) (k : Nat) :
    forall (Ds : List DNF) (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool),
      pm ∈ regs k Ds rho -> Follows pm.1 (seqT h (sel Ds pm.2) rho) (h (updL rho pm.1))
  | [], rho, pm, hm => by
    cases Found.Pnp115.mem_cons_cases hm with
    | inl e => rw [e]; rfl
    | inr h' => exact nomatch h'
  | D :: Ds, rho, pm, hm => by
    cases mem_app_inv _ _ hm with
    | inl h1 =>
      obtain ⟨pm', hpm', e⟩ := mem_map_inv _ _ pm h1
      rw [e]
      exact reg_follows h k Ds rho pm' hpm'
    | inr h2 =>
      obtain ⟨q, hq, hpm⟩ := mem_bindL _ pm _ h2
      obtain ⟨pm', hpm', e⟩ := mem_map_inv _ _ pm hpm
      rw [e]
      obtain ⟨⟨c, hc⟩, _⟩ := mem_longF k (ct D rho) q hq
      have ih := reg_follows h k Ds (updL rho q) pm' hpm'
      show Follows (q ++ pm'.1) (graft (seqT h (sel Ds pm'.2)) (ct D rho) rho) (h (updL rho (q ++ pm'.1)))
      rw [Found.Pnp361.updL_app q pm'.1 rho]
      exact graft_join (seqT h (sel Ds pm'.2)) (ct D rho) rho q pm'.1 c _ (ct_good D rho) hc ih

end Found.Pnp446

#print axioms Found.Pnp446.fullP_follows
#print axioms Found.Pnp446.mem_bindL
#print axioms Found.Pnp446.mem_longF
#print axioms Found.Pnp446.good_l
#print axioms Found.Pnp446.good_r
#print axioms Found.Pnp446.graft_join
#print axioms Found.Pnp446.reg_follows
