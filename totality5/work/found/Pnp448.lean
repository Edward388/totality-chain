/-
  T330 piece 448. found/Pnp448 -- the regions of the switching algorithm are listed without
  repetition (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3).

  No root-to-leaf path of a decision tree is a proper prefix of another (full_prefix), so for
  distinct full paths q1, q2 the regions q1 ++ p1 and q2 ++ p2 differ; untargeted and targeted
  regions differ in the mask; and the maps that add a prefix or a mask entry are injective. Hence
  regs k Ds rho has no repetitions (regs_dist), in the Prop form DistL and in the Boolean form
  NodupB used by the counting through a relation (Pnp373.rel_le; regs_nodup).
    * DistL, nodupB_of_dist, dist_map, dist_app, dist_filt, app_cancel_l, full_prefix, dist_fullP,
      dist_bindL, dist_longF, regs_dist, eqPM, eqPM_eq, regs_nodup.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp447

namespace Found.Pnp448

open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp344 (updL)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp368 (NodupB eqL eqL_eq eqP eqP_eq)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp373 (filtB mem_filtB eqBB eqBB_eq)
open Found.Pnp446 (fullP longF bindL regs mem_bindL)

/-- No repetitions, as a proposition. -/
def DistL {α : Type} : List α -> Prop
  | [] => True
  | a :: L => (forall b, b ∈ L -> b = a -> False) /\ DistL L

theorem nodupB_of_dist {α : Type} (e : α -> α -> Bool) (he : forall a b, e a b = true -> a = b) :
    forall L : List α, DistL L -> NodupB e L
  | [], _ => True.intro
  | a :: L, h => by
    have h' : (forall b, b ∈ L -> b = a -> False) /\ DistL L := h
    refine And.intro (fun b hb => ?_) (nodupB_of_dist e he L h'.2)
    cases eb : e b a with
    | false => rfl
    | true => exact False.elim (h'.1 b hb (he b a eb))

theorem dist_map {α β : Type} (f : α -> β) : forall L : List α,
    (forall x y, x ∈ L -> y ∈ L -> f x = f y -> x = y) -> DistL L -> DistL (L.map f)
  | [], _, _ => True.intro
  | a :: L, hi, h => by
    have h' : (forall b, b ∈ L -> b = a -> False) /\ DistL L := h
    refine And.intro (fun b hb eb => ?_)
      (dist_map f L (fun x y hx hy => hi x y (List.Mem.tail a hx) (List.Mem.tail a hy)) h'.2)
    obtain ⟨x, hx, ex⟩ := mem_map_inv _ _ b hb
    rw [ex] at eb
    exact h'.1 x hx (hi x a (List.Mem.tail a hx) (List.Mem.head L) eb)

theorem dist_app {α : Type} : forall A B : List α, DistL A -> DistL B ->
    (forall a b, a ∈ A -> b ∈ B -> a = b -> False) -> DistL (A ++ B)
  | [], _, _, hB, _ => hB
  | a :: A, B, hA, hB, hx => by
    have hA' : (forall b, b ∈ A -> b = a -> False) /\ DistL A := hA
    refine And.intro (fun b hb eb => ?_)
      (dist_app A B hA'.2 hB (fun x y hx' hy => hx x y (List.Mem.tail a hx') hy))
    cases mem_app_inv A B hb with
    | inl h1 => exact hA'.1 b h1 eb
    | inr h2 => exact hx a b (List.Mem.head A) h2 eb.symm

theorem dist_filt {α : Type} (g : α -> Bool) : forall L : List α, DistL L -> DistL (filtB g L)
  | [], _ => True.intro
  | a :: L, h => by
    have h' : (forall b, b ∈ L -> b = a -> False) /\ DistL L := h
    show DistL (match g a with
      | true => a :: filtB g L
      | false => filtB g L)
    cases g a with
    | true => exact And.intro (fun b hb eb => h'.1 b (mem_filtB g L b hb).1 eb) (dist_filt g L h'.2)
    | false => exact dist_filt g L h'.2

theorem app_cancel_l {α : Type} : forall (q a b : List α), q ++ a = q ++ b -> a = b
  | [], _, _, h => h
  | _ :: q, a, b, h => app_cancel_l q a b (congrArg List.tail h)

/-- A full path is not a proper prefix of another. -/
theorem full_prefix : forall (T : DT) (q1 q2 p1 p2 : List (Nat × Bool)), q1 ∈ fullP T -> q2 ∈ fullP T ->
    q1 ++ p1 = q2 ++ p2 -> q1 = q2
  | .leaf _, q1, q2, _, _, h1, h2, _ => by
    cases Found.Pnp115.mem_cons_cases h1 with
    | inl e1 =>
      cases Found.Pnp115.mem_cons_cases h2 with
      | inl e2 => rw [e1, e2]
      | inr h' => exact nomatch h'
    | inr h' => exact nomatch h'
  | .node v l r, q1, q2, p1, p2, h1, h2, e => by
    cases mem_app_inv _ _ h1 with
    | inl a1 =>
      obtain ⟨u1, hu1, e1⟩ := mem_map_inv _ _ q1 a1
      cases mem_app_inv _ _ h2 with
      | inl a2 =>
        obtain ⟨u2, hu2, e2⟩ := mem_map_inv _ _ q2 a2
        rw [e1, e2] at e ⊢
        have et : u1 ++ p1 = u2 ++ p2 := congrArg List.tail e
        rw [full_prefix l u1 u2 p1 p2 hu1 hu2 et]
      | inr a2 =>
        obtain ⟨u2, _, e2⟩ := mem_map_inv _ _ q2 a2
        rw [e1, e2] at e
        have h : false = true := congrArg (fun z => (z.headD (0, false)).2) e
        cases h
    | inr a1 =>
      obtain ⟨u1, hu1, e1⟩ := mem_map_inv _ _ q1 a1
      cases mem_app_inv _ _ h2 with
      | inl a2 =>
        obtain ⟨u2, _, e2⟩ := mem_map_inv _ _ q2 a2
        rw [e1, e2] at e
        have h : true = false := congrArg (fun z => (z.headD (0, false)).2) e
        cases h
      | inr a2 =>
        obtain ⟨u2, hu2, e2⟩ := mem_map_inv _ _ q2 a2
        rw [e1, e2] at e ⊢
        have et : u1 ++ p1 = u2 ++ p2 := congrArg List.tail e
        rw [full_prefix r u1 u2 p1 p2 hu1 hu2 et]

theorem dist_fullP : forall T : DT, DistL (fullP T)
  | .leaf _ => And.intro (fun _ h _ => nomatch h) True.intro
  | .node v l r => by
    show DistL ((fullP l).map (List.cons (v, false)) ++ (fullP r).map (List.cons (v, true)))
    refine dist_app _ _ (dist_map _ (fullP l) (fun _ _ _ _ e => congrArg List.tail e) (dist_fullP l))
      (dist_map _ (fullP r) (fun _ _ _ _ e => congrArg List.tail e) (dist_fullP r)) ?_
    intro a b ha hb eab
    obtain ⟨x, _, ex⟩ := mem_map_inv _ _ a ha
    obtain ⟨y, _, ey⟩ := mem_map_inv _ _ b hb
    rw [ex, ey] at eab
    have h : false = true := congrArg (fun z => (z.headD (0, false)).2) eab
    cases h

theorem dist_bindL {α β : Type} (f : α -> List β) : forall L : List α, DistL L ->
    (forall x, x ∈ L -> DistL (f x)) ->
    (forall x y a b, x ∈ L -> y ∈ L -> a ∈ f x -> b ∈ f y -> a = b -> x = y) -> DistL (bindL L f)
  | [], _, _, _ => True.intro
  | x :: L, h, hf, hc => by
    have h' : (forall b, b ∈ L -> b = x -> False) /\ DistL L := h
    show DistL (f x ++ bindL L f)
    refine dist_app _ _ (hf x (List.Mem.head L))
      (dist_bindL f L h'.2 (fun y hy => hf y (List.Mem.tail x hy))
        (fun y z a b hy hz ha hb e => hc y z a b (List.Mem.tail x hy) (List.Mem.tail x hz) ha hb e)) ?_
    intro a b ha hb eab
    obtain ⟨y, hy, hby⟩ := mem_bindL f b L hb
    exact h'.1 y hy (hc y x b a (List.Mem.tail x hy) (List.Mem.head L) hby ha eab.symm)

theorem dist_longF (k : Nat) (T : DT) : DistL (longF k T) := dist_filt _ (fullP T) (dist_fullP T)

theorem pm_inj (b : Bool) (x y : List (Nat × Bool) × List Bool) (h : (x.1, b :: x.2) = (y.1, b :: y.2)) : x = y := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  have e1 : x1 = y1 := congrArg Prod.fst h
  have e2 : x2 = y2 := congrArg (fun z => z.2.tail) h
  rw [e1, e2]

/-- The regions are listed without repetition. -/
theorem regs_dist (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool), DistL (regs k Ds rho)
  | [], _ => And.intro (fun _ h _ => nomatch h) True.intro
  | D :: Ds, rho => by
    show DistL ((regs k Ds rho).map (fun pm => (pm.1, false :: pm.2)) ++
      bindL (longF k (ct D rho)) (fun q => (regs k Ds (updL rho q)).map (fun pm => (q ++ pm.1, true :: pm.2))))
    refine dist_app _ _ (dist_map _ _ (fun x y _ _ e => pm_inj false x y e) (regs_dist k Ds rho)) ?_ ?_
    · refine dist_bindL _ _ (dist_longF k (ct D rho)) (fun q _ => ?_) ?_
      · refine dist_map _ _ (fun x y _ _ e => ?_) (regs_dist k Ds (updL rho q))
        obtain ⟨x1, x2⟩ := x
        obtain ⟨y1, y2⟩ := y
        have e1 : q ++ x1 = q ++ y1 := congrArg Prod.fst e
        have e2 : x2 = y2 := congrArg (fun z => z.2.tail) e
        rw [app_cancel_l q x1 y1 e1, e2]
      · intro q1 q2 a b hq1 hq2 ha hb eab
        obtain ⟨x, _, ex⟩ := mem_map_inv _ _ a ha
        obtain ⟨y, _, ey⟩ := mem_map_inv _ _ b hb
        rw [ex, ey] at eab
        have ep : q1 ++ x.1 = q2 ++ y.1 := congrArg Prod.fst eab
        exact full_prefix (ct D rho) q1 q2 x.1 y.1 (mem_filtB _ _ q1 hq1).1 (mem_filtB _ _ q2 hq2).1 ep
    · intro a b ha hb eab
      obtain ⟨x, _, ex⟩ := mem_map_inv _ _ a ha
      obtain ⟨q, _, hbq⟩ := mem_bindL _ b _ hb
      obtain ⟨y, _, ey⟩ := mem_map_inv _ _ b hbq
      rw [ex, ey] at eab
      have h : false = true := congrArg (fun z => z.2.headD false) eab
      cases h

/-- Equality test on regions. -/
def eqPM : List (Nat × Bool) × List Bool -> List (Nat × Bool) × List Bool -> Bool :=
  eqP (eqL (eqP (fun a b => Nat.beq a b) eqBB)) (eqL eqBB)

theorem eqPM_eq : forall a b, eqPM a b = true -> a = b :=
  eqP_eq _ _ (eqL_eq _ (eqP_eq _ _ (fun a b h => Found.Pnp329.beq_eq a b h) eqBB_eq)) (eqL_eq eqBB eqBB_eq)

theorem regs_nodup (k : Nat) (Ds : List DNF) (rho : Nat -> Option Bool) : NodupB eqPM (regs k Ds rho) :=
  nodupB_of_dist eqPM eqPM_eq _ (regs_dist k Ds rho)

end Found.Pnp448

#print axioms Found.Pnp448.nodupB_of_dist
#print axioms Found.Pnp448.dist_map
#print axioms Found.Pnp448.dist_app
#print axioms Found.Pnp448.dist_filt
#print axioms Found.Pnp448.app_cancel_l
#print axioms Found.Pnp448.full_prefix
#print axioms Found.Pnp448.dist_fullP
#print axioms Found.Pnp448.dist_bindL
#print axioms Found.Pnp448.dist_longF
#print axioms Found.Pnp448.pm_inj
#print axioms Found.Pnp448.regs_dist
#print axioms Found.Pnp448.eqPM_eq
#print axioms Found.Pnp448.regs_nodup
