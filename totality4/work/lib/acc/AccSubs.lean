/-
  lib/acc/AccSubs.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 189 (wall W34b, toolkit for
  d-uniform Ramsey): r-element sublists. subs r l lists the r-element sublists of l (in order), SubL T l says T is a
  sublist of l. Membership in subs is exactly "length r and sublist" (subs_mem, mem_subs), there are at most 2^|l| of
  them (len_subs), a sublist of P ++ [v] either avoids v or ends with it (subl_snoc), and sublists are transitive.
    SubL, subs, sn, subs_zero, subl_nil, subl_cons, subl_tail, subl_trans, subl_app, subl_snoc_end, subs_mem, mem_subs, len_subs, subl_snoc
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccParDepth

namespace LibAccSubs

def SubL : List Nat → List Nat → Prop
  | T, [] => match T with
    | [] => True
    | _ :: _ => False
  | T, a :: l => match T with
    | [] => True
    | t :: T' => (t = a ∧ SubL T' l) ∨ SubL (t :: T') l

def subs : Nat → List Nat → List (List Nat)
  | r, [] => match r with
    | 0 => [[]]
    | _ + 1 => []
  | r, a :: l => match r with
    | 0 => [[]]
    | r' + 1 => (subs r' l).map (List.cons a) ++ subs (r' + 1) l

theorem sn : ∀ l : List Nat, SubL [] l
  | [] => trivial
  | _ :: _ => trivial

theorem subs_zero : ∀ l : List Nat, subs 0 l = [[]]
  | [] => rfl
  | _ :: _ => rfl

theorem subl_nil : ∀ l : List Nat, SubL l l
  | [] => trivial
  | _ :: l => Or.inl ⟨rfl, subl_nil l⟩

theorem subl_cons (a : Nat) : ∀ (T l : List Nat), SubL T l → SubL T (a :: l)
  | [], _, _ => trivial
  | _ :: _, _, h => Or.inr h

theorem subl_tail : ∀ (t : Nat) (T l : List Nat), SubL (t :: T) l → SubL T l
  | _, _, [], h => False.elim h
  | t, T, a :: l, h => match h with
    | Or.inl ⟨_, h2⟩ => subl_cons a T l h2
    | Or.inr h2 => subl_cons a T l (subl_tail t T l h2)

theorem subl_trans : ∀ (T M l : List Nat), SubL T M → SubL M l → SubL T l
  | [], _, l, _, _ => sn l
  | _ :: _, [], _, h, _ => False.elim h
  | _ :: _, _ :: _, [], _, h => False.elim h
  | t :: T, m :: M, a :: l, h1, h2 => by
    match h2 with
    | Or.inl ⟨hma, hM⟩ =>
      match h1 with
      | Or.inl ⟨htm, hT⟩ => exact Or.inl ⟨htm.trans hma, subl_trans T M l hT hM⟩
      | Or.inr h1' => exact Or.inr (subl_trans (t :: T) M l h1' hM)
    | Or.inr h2' => exact Or.inr (subl_trans (t :: T) (m :: M) l h1 h2')

theorem subl_app (Q : List Nat) : ∀ (T P : List Nat), SubL T P → SubL T (P ++ Q)
  | [], _, _ => sn _
  | _ :: _, [], h => False.elim h
  | t :: T, _ :: P, h => match h with
    | Or.inl ⟨h1, h2⟩ => Or.inl ⟨h1, subl_app Q T P h2⟩
    | Or.inr h2 => Or.inr (subl_app Q (t :: T) P h2)

theorem subl_snoc_end (v : Nat) : ∀ (T P : List Nat), SubL T P → SubL (T ++ [v]) (P ++ [v])
  | [], P, _ => by
    show SubL [v] (P ++ [v])
    exact go P
  | _ :: _, [], h => False.elim h
  | t :: T, a :: P, h => match h with
    | Or.inl ⟨h1, h2⟩ => Or.inl ⟨h1, subl_snoc_end v T P h2⟩
    | Or.inr h2 => Or.inr (subl_snoc_end v (t :: T) P h2)
where
  go : ∀ P : List Nat, SubL [v] (P ++ [v])
    | [] => Or.inl ⟨rfl, trivial⟩
    | _ :: P => Or.inr (go P)

theorem mem_map_cons (a : Nat) (T : List Nat) : ∀ L : List (List Nat), T ∈ L.map (List.cons a) → ∃ T', T = a :: T' ∧ T' ∈ L
  | [], h => nomatch h
  | U :: L, h => by
    have h' : T ∈ (a :: U) :: L.map (List.cons a) := h
    match T, h' with
    | _, List.Mem.head _ => exact ⟨U, rfl, List.Mem.head _⟩
    | T, List.Mem.tail _ h'' =>
      match mem_map_cons a T L h'' with
      | ⟨T', e, hm⟩ => exact ⟨T', e, List.Mem.tail _ hm⟩

theorem mem_app_or {α : Type} (x : α) : ∀ (L1 L2 : List α), x ∈ L1 ++ L2 → x ∈ L1 ∨ x ∈ L2
  | [], _, h => Or.inr h
  | _ :: L1, L2, h => match h with
    | List.Mem.head _ => Or.inl (List.Mem.head _)
    | List.Mem.tail _ h' => match mem_app_or x L1 L2 h' with
      | Or.inl h1 => Or.inl (List.Mem.tail _ h1)
      | Or.inr h2 => Or.inr h2

theorem mem_app_l {α : Type} (x : α) : ∀ (L1 L2 : List α), x ∈ L1 → x ∈ L1 ++ L2
  | [], _, h => nomatch h
  | _ :: L1, L2, h => match h with
    | List.Mem.head _ => List.Mem.head _
    | List.Mem.tail _ h' => List.Mem.tail _ (mem_app_l x L1 L2 h')

theorem mem_app_r {α : Type} (x : α) : ∀ (L1 L2 : List α), x ∈ L2 → x ∈ L1 ++ L2
  | [], _, h => h
  | _ :: L1, L2, h => List.Mem.tail _ (mem_app_r x L1 L2 h)

theorem mem_map_of {a : Nat} (T : List Nat) : ∀ L : List (List Nat), T ∈ L → (a :: T) ∈ L.map (List.cons a)
  | [], h => nomatch h
  | U :: L, h => match h with
    | List.Mem.head _ => (List.Mem.head _ : (a :: T) ∈ (a :: T) :: L.map (List.cons a))
    | List.Mem.tail _ h' => (List.Mem.tail _ (mem_map_of T L h') : (a :: T) ∈ (a :: U) :: L.map (List.cons a))

theorem subs_mem : ∀ (r : Nat) (l T : List Nat), T ∈ subs r l → T.length = r ∧ SubL T l
  | 0, l, T, h => by
    rw [subs_zero] at h
    match T, h with
    | _, List.Mem.head _ => exact ⟨rfl, sn l⟩
  | _ + 1, [], _, h => nomatch h
  | r + 1, a :: l, T, h => by
    match mem_app_or T _ _ h with
    | Or.inl h1 =>
      match mem_map_cons a T _ h1 with
      | ⟨T', e, hm⟩ =>
        have ih := subs_mem r l T' hm
        rw [e]
        exact ⟨congrArg Nat.succ ih.1, Or.inl ⟨rfl, ih.2⟩⟩
    | Or.inr h2 =>
      have ih := subs_mem (r + 1) l T h2
      refine ⟨ih.1, ?_⟩
      match T, ih.2 with
      | [], _ => exact sn _
      | _ :: _, hs => exact Or.inr hs

theorem mem_subs : ∀ (r : Nat) (l T : List Nat), T.length = r → SubL T l → T ∈ subs r l
  | 0, l, [], _, _ => by
    rw [subs_zero]
    exact List.Mem.head _
  | 0, _, _ :: _, hl, _ => Nat.noConfusion hl
  | _ + 1, _, [], hl, _ => Nat.noConfusion hl
  | _ + 1, [], _ :: _, _, hs => False.elim hs
  | r + 1, a :: l, t :: T, hl, hs => by
    show t :: T ∈ (subs r l).map (List.cons a) ++ subs (r + 1) l
    match hs with
    | Or.inl ⟨hta, hT⟩ =>
      rw [hta]
      exact mem_app_l _ _ _ (mem_map_of T _ (mem_subs r l T (Nat.succ.inj hl) hT))
    | Or.inr hs' => exact mem_app_r _ _ _ (mem_subs (r + 1) l (t :: T) hl hs')

theorem len_map_cons (a : Nat) : ∀ L : List (List Nat), (L.map (List.cons a)).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_map_cons a L)

theorem len_app {α : Type} : ∀ (L1 L2 : List α), (L1 ++ L2).length = L1.length + L2.length
  | [], L2 => (Nat.zero_add _).symm
  | _ :: L1, L2 => by
    show (L1 ++ L2).length + 1 = L1.length + 1 + L2.length
    rw [len_app L1 L2]
    lib_nat

theorem len_subs : ∀ (r : Nat) (l : List Nat), (subs r l).length ≤ 2 ^ l.length
  | 0, l => by
    rw [subs_zero]
    exact LibAccSubbotDepth.pow_pos2 l.length
  | _ + 1, [] => Nat.zero_le _
  | r + 1, a :: l => by
    show ((subs r l).map (List.cons a) ++ subs (r + 1) l).length ≤ 2 ^ l.length * 2
    rw [len_app, len_map_cons]
    have e : 2 ^ l.length * 2 = 2 ^ l.length + 2 ^ l.length := by
      generalize 2 ^ l.length = t
      lib_nat
    rw [e]
    exact Nat.add_le_add (len_subs r l) (len_subs (r + 1) l)

/-- a sublist of P ++ [v] avoids v or ends with it. -/
theorem subl_snoc (v : Nat) : ∀ (T P : List Nat), SubL T (P ++ [v]) → SubL T P ∨ ∃ T', T = T' ++ [v] ∧ SubL T' P
  | [], P, _ => Or.inl (sn P)
  | t :: T, [], h => by
    have h' : (t = v ∧ SubL T []) ∨ SubL (t :: T) [] := h
    match h' with
    | Or.inl ⟨htv, hT⟩ =>
      match T, hT with
      | [], _ => exact Or.inr ⟨[], by rw [htv]; rfl, sn []⟩
      | _ :: _, hT => exact False.elim hT
    | Or.inr h2 => exact False.elim h2
  | t :: T, a :: P, h => by
    have h' : (t = a ∧ SubL T (P ++ [v])) ∨ SubL (t :: T) (P ++ [v]) := h
    match h' with
    | Or.inl ⟨hta, hT⟩ =>
      match subl_snoc v T P hT with
      | Or.inl h1 => exact Or.inl (Or.inl ⟨hta, h1⟩)
      | Or.inr ⟨T', e, h1⟩ => exact Or.inr ⟨t :: T', by rw [e]; rfl, Or.inl ⟨hta, h1⟩⟩
    | Or.inr h2 =>
      match subl_snoc v (t :: T) P h2 with
      | Or.inl h1 => exact Or.inl (Or.inr h1)
      | Or.inr ⟨T', e, h1⟩ =>
        refine Or.inr ⟨T', e, ?_⟩
        match T', h1 with
        | [], _ => exact sn _
        | _ :: _, h1 => exact Or.inr h1

end LibAccSubs

#print axioms LibAccSubs.sn
#print axioms LibAccSubs.subs_zero
#print axioms LibAccSubs.subl_nil
#print axioms LibAccSubs.subl_cons
#print axioms LibAccSubs.subl_tail
#print axioms LibAccSubs.subl_trans
#print axioms LibAccSubs.subl_app
#print axioms LibAccSubs.subl_snoc_end
#print axioms LibAccSubs.mem_map_cons
#print axioms LibAccSubs.mem_app_or
#print axioms LibAccSubs.mem_app_l
#print axioms LibAccSubs.mem_app_r
#print axioms LibAccSubs.mem_map_of
#print axioms LibAccSubs.subs_mem
#print axioms LibAccSubs.mem_subs
#print axioms LibAccSubs.len_map_cons
#print axioms LibAccSubs.len_app
#print axioms LibAccSubs.len_subs
#print axioms LibAccSubs.subl_snoc
