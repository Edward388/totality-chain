/-
  lib/ListAll.lean — T46 shared library: "every element" predicates on lists, as a Prop (AllP) and as the core Bool
  List.all, with the bridges between them (agent1 lang/DistList.all_imp, agent2 hodge/HalfGeneral.all_imp and
  lib/HalfSplitGen.all_mem for Nat, in general form).
    AllP, allp_imp, allp_app, allp_map, allp_mem, mem_allp   the Prop version
    and_l, and_r, and_intro   Bool conjunction without Bool.and_eq_true
    all_cons, all_imp, all_app, all_map                       the Bool version
    all_allp, allp_all, all_mem, all_of_mem                   bridges
    all_filter, all_and                                       filters and conjunctions
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibListAll

def AllP {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: l => And (P a) (AllP P l)

theorem allp_imp {α : Type} (P P' : α → Prop) (h : ∀ a, P a → P' a) : ∀ l : List α, AllP P l → AllP P' l
  | [], _ => trivial
  | a :: l, hl => ⟨h a hl.1, allp_imp P P' h l hl.2⟩

theorem allp_app {α : Type} (P : α → Prop) : ∀ l m : List α, AllP P l → AllP P m → AllP P (l ++ m)
  | [], _, _, hm => hm
  | _ :: l, m, hl, hm => ⟨hl.1, allp_app P l m hl.2 hm⟩

theorem allp_map {α β : Type} (f : α → β) (P : β → Prop) : ∀ l : List α, AllP (fun a => P (f a)) l → AllP P (l.map f)
  | [], _ => trivial
  | _ :: l, hl => ⟨hl.1, allp_map f P l hl.2⟩

theorem allp_mem {α : Type} (P : α → Prop) : ∀ l : List α, AllP P l → ∀ x, List.Mem x l → P x
  | [], _, _, hx => nomatch hx
  | _ :: l, hl, x, hx =>
    match hx with
    | List.Mem.head _ => hl.1
    | List.Mem.tail _ h => allp_mem P l hl.2 x h

theorem mem_allp {α : Type} (P : α → Prop) : ∀ l : List α, (∀ x, List.Mem x l → P x) → AllP P l
  | [], _ => trivial
  | a :: l, h => ⟨h a (List.Mem.head l), mem_allp P l (fun x hx => h x (List.Mem.tail a hx))⟩

theorem and_l : ∀ a b : Bool, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => h

theorem and_r : ∀ a b : Bool, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

theorem and_intro : ∀ a b : Bool, a = true → b = true → (a && b) = true
  | true, true, _, _ => rfl
  | false, _, h, _ => h
  | true, false, _, h => h

theorem all_cons {α : Type} (p : α → Bool) (a : α) (l : List α) : (a :: l).all p = (p a && l.all p) := rfl

theorem all_imp {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, l.all p = true → l.all q = true
  | [], _ => rfl
  | a :: l, hl => and_intro _ _ (h a (and_l _ _ hl)) (all_imp p q h l (and_r _ _ hl))

theorem all_app {α : Type} (p : α → Bool) : ∀ l m : List α, l.all p = true → m.all p = true → (l ++ m).all p = true
  | [], _, _, hm => hm
  | _ :: l, m, hl, hm => and_intro _ _ (and_l _ _ hl) (all_app p l m (and_r _ _ hl) hm)

theorem all_map {α β : Type} (f : α → β) (p : β → Bool) : ∀ l : List α, l.all (fun a => p (f a)) = true → (l.map f).all p = true
  | [], _ => rfl
  | _ :: l, hl => and_intro _ _ (and_l _ _ hl) (all_map f p l (and_r _ _ hl))

/-- **Bool to Prop.** -/
theorem all_allp {α : Type} (p : α → Bool) : ∀ l : List α, l.all p = true → AllP (fun x => p x = true) l
  | [], _ => trivial
  | _ :: l, hl => ⟨and_l _ _ hl, all_allp p l (and_r _ _ hl)⟩

/-- **Prop to Bool.** -/
theorem allp_all {α : Type} (p : α → Bool) : ∀ l : List α, AllP (fun x => p x = true) l → l.all p = true
  | [], _ => rfl
  | _ :: l, hl => and_intro _ _ hl.1 (allp_all p l hl.2)

theorem all_mem {α : Type} (p : α → Bool) (l : List α) (h : l.all p = true) : ∀ x, List.Mem x l → p x = true :=
  allp_mem _ l (all_allp p l h)

theorem all_of_mem {α : Type} (p : α → Bool) (l : List α) (h : ∀ x, List.Mem x l → p x = true) : l.all p = true :=
  allp_all p l (mem_allp _ l h)

theorem all_filter {α : Type} (p : α → Bool) : ∀ l : List α, (l.filter p).all p = true
  | [] => rfl
  | a :: l => by
    cases h : p a with
    | true =>
      show (match p a with | true => a :: l.filter p | false => l.filter p).all p = true
      rw [h]; exact and_intro _ _ h (all_filter p l)
    | false =>
      show (match p a with | true => a :: l.filter p | false => l.filter p).all p = true
      rw [h]; exact all_filter p l

theorem all_and {α : Type} (p q : α → Bool) : ∀ l : List α, l.all p = true → l.all q = true → l.all (fun x => p x && q x) = true
  | [], _, _ => rfl
  | _ :: l, hp, hq => and_intro _ _ (and_intro _ _ (and_l _ _ hp) (and_l _ _ hq)) (all_and p q l (and_r _ _ hp) (and_r _ _ hq))

end LibListAll

#print axioms LibListAll.allp_imp
#print axioms LibListAll.allp_app
#print axioms LibListAll.allp_map
#print axioms LibListAll.allp_mem
#print axioms LibListAll.mem_allp
#print axioms LibListAll.and_l
#print axioms LibListAll.and_r
#print axioms LibListAll.and_intro
#print axioms LibListAll.all_cons
#print axioms LibListAll.all_imp
#print axioms LibListAll.all_app
#print axioms LibListAll.all_map
#print axioms LibListAll.all_allp
#print axioms LibListAll.allp_all
#print axioms LibListAll.all_mem
#print axioms LibListAll.all_of_mem
#print axioms LibListAll.all_filter
#print axioms LibListAll.all_and
