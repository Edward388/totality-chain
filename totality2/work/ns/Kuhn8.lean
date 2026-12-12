/-
  ns/Kuhn8.lean — T37 goal NS-CN1c-2 (enumeration): the list allL m n of all lists of length n with entries < m,
  with its membership test and no duplicates (InvPar.ND). Bases of Kuhn simplices (entries < M) and direction lists
  (entries < n, then filtered to permutations) are enumerated this way.
    rngD, consAll, allL           m−1, …, 0; prepend each x to each list; all lists of length n over {0, …, m−1}
    mem_app_l/r, mem_app, mem_map_cons, mem_map_inv, mem_rngD, rngD_mem
    mem_allL, allL_mem            v ∈ allL m n ⇔ |v| = n and every entry < m
    nd_app, nd_map_cons, nd_rngD, nd_allL
  Lean 4 core plus ns/InvPar. Proofs by hand.
-/
import ns.InvPar

namespace Kuhn8
open InvPar

/-- m − 1, …, 0. -/
def rngD : Nat → List Nat
  | 0 => []
  | m + 1 => m :: rngD m

/-- x :: v for x in xs and v in L (x outer). -/
def consAll (L : List (List Nat)) : List Nat → List (List Nat)
  | [] => []
  | x :: xs => L.map (fun v => x :: v) ++ consAll L xs

/-- All lists of length n with entries < m. -/
def allL (m : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => consAll (allL m n) (rngD m)

/-- Every entry is < m. -/
def AllLt (m : Nat) : List Nat → Prop
  | [] => True
  | x :: v => x < m ∧ AllLt m v

section
variable {α : Type}

theorem mem_app_l {x : α} : ∀ {l : List α} (m : List α), x ∈ l → x ∈ l ++ m
  | [], _, h => nomatch h
  | _ :: _, m, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l m h')

theorem mem_app_r {x : α} : ∀ (l : List α) {m : List α}, x ∈ m → x ∈ l ++ m
  | [], _, h => h
  | _ :: l, _, h => List.Mem.tail _ (mem_app_r l h)

theorem mem_app {x : α} : ∀ {l m : List α}, x ∈ l ++ m → x ∈ l ∨ x ∈ m
  | [], _, h => Or.inr h
  | _ :: _, _, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app h' with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h1 => exact Or.inr h1

end

theorem mem_map_cons (x : Nat) {v : List Nat} : ∀ {L : List (List Nat)}, v ∈ L → (x :: v) ∈ L.map (fun w => x :: w)
  | [], h => nomatch h
  | _ :: _, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_map_cons x h')

theorem mem_map_inv (x : Nat) {u : List Nat} : ∀ {L : List (List Nat)}, u ∈ L.map (fun w => x :: w) →
    ∃ v, v ∈ L ∧ u = x :: v
  | [], h => nomatch h
  | w :: L', h => by
    have h2 : u ∈ (x :: w) :: L'.map (fun w => x :: w) := h
    cases h2 with
    | head => exact ⟨w, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨v, hv, e⟩ := mem_map_inv x h'
      exact ⟨v, List.Mem.tail _ hv, e⟩

theorem mem_rngD : ∀ (m x : Nat), x ∈ rngD m → x < m
  | 0, _, h => nomatch (h : _ ∈ ([] : List Nat))
  | m + 1, x, h => by
    have h2 : x ∈ m :: rngD m := h
    cases h2 with
    | head => exact Nat.lt_succ_self m
    | tail _ h' => exact Nat.lt_trans (mem_rngD m x h') (Nat.lt_succ_self m)

theorem rngD_mem : ∀ (m x : Nat), x < m → x ∈ rngD m
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, x, h => by
    cases Nat.lt_or_ge x m with
    | inl hl => exact List.Mem.tail _ (rngD_mem m x hl)
    | inr hg =>
      have e : x = m := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]
      exact List.Mem.head _

theorem mem_consAll (L : List (List Nat)) : ∀ (xs : List Nat) (u : List Nat), u ∈ consAll L xs →
    ∃ x v, x ∈ xs ∧ v ∈ L ∧ u = x :: v
  | [], _, h => nomatch h
  | x :: xs, u, h => by
    cases mem_app h with
    | inl h1 =>
      obtain ⟨v, hv, e⟩ := mem_map_inv x h1
      exact ⟨x, v, List.Mem.head _, hv, e⟩
    | inr h1 =>
      obtain ⟨y, v, hy, hv, e⟩ := mem_consAll L xs u h1
      exact ⟨y, v, List.Mem.tail _ hy, hv, e⟩

theorem consAll_mem (L : List (List Nat)) (v : List Nat) (hv : v ∈ L) : ∀ (xs : List Nat) (x : Nat), x ∈ xs →
    (x :: v) ∈ consAll L xs
  | [], _, h => nomatch h
  | y :: xs, x, h => by
    cases h with
    | head => exact mem_app_l _ (mem_map_cons _ hv)
    | tail _ h' => exact mem_app_r _ (consAll_mem L v hv xs x h')

/-- **Membership in allL.** -/
theorem mem_allL (m : Nat) : ∀ (n : Nat) (u : List Nat), u ∈ allL m n → u.length = n ∧ AllLt m u
  | 0, u, h => by
    have h2 : u ∈ [([] : List Nat)] := h
    cases h2 with
    | head => exact ⟨rfl, trivial⟩
    | tail _ h' => exact nomatch h'
  | n + 1, u, h => by
    obtain ⟨x, v, hx, hv, e⟩ := mem_consAll (allL m n) (rngD m) u h
    have ih := mem_allL m n v hv
    rw [e]
    exact ⟨congrArg Nat.succ ih.1, mem_rngD m x hx, ih.2⟩

theorem allL_mem (m : Nat) : ∀ (n : Nat) (u : List Nat), u.length = n → AllLt m u → u ∈ allL m n
  | 0, [], _, _ => List.Mem.head _
  | 0, _ :: _, h, _ => Nat.noConfusion h
  | _ + 1, [], h, _ => Nat.noConfusion h
  | n + 1, x :: v, h, ha => consAll_mem (allL m n) v (allL_mem m n v (Nat.succ.inj h) ha.2) (rngD m) x
      (rngD_mem m x ha.1)

/-! No duplicates. -/

theorem nd_app : ∀ (l m : List (List Nat)), ND l → ND m → (∀ x, x ∈ l → ¬ x ∈ m) → ND (l ++ m)
  | [], _, _, hm, _ => hm
  | a :: l, m, hl, hm, hd => by
    refine ⟨fun h => ?_, nd_app l m hl.2 hm (fun x hx => hd x (List.Mem.tail _ hx))⟩
    cases mem_app h with
    | inl h1 => exact hl.1 h1
    | inr h1 => exact hd a (List.Mem.head _) h1

theorem cons_inj_tail {x : Nat} {v w : List Nat} (h : x :: v = x :: w) : v = w := (List.cons.inj h).2

theorem nd_map_cons (x : Nat) : ∀ (L : List (List Nat)), ND L → ND (L.map (fun w => x :: w))
  | [], _ => trivial
  | a :: L, h => by
    refine ⟨fun hm => ?_, nd_map_cons x L h.2⟩
    obtain ⟨v, hv, e⟩ := mem_map_inv x hm
    have e' : a = v := cons_inj_tail e
    rw [e'] at h
    exact h.1 hv

theorem nd_consAll (L : List (List Nat)) (hL : ND L) : ∀ (xs : List Nat), ND xs → ND (consAll L xs)
  | [], _ => trivial
  | x :: xs, h => by
    apply nd_app _ _ (nd_map_cons x L hL) (nd_consAll L hL xs h.2)
    intro u hu hu'
    obtain ⟨v, _, e⟩ := mem_map_inv x hu
    obtain ⟨y, w, hy, _, e2⟩ := mem_consAll L xs u hu'
    have exy : x = y := (List.cons.inj (e.symm.trans e2)).1
    rw [← exy] at hy
    exact h.1 hy

theorem nd_rngD : ∀ m : Nat, ND (rngD m)
  | 0 => trivial
  | m + 1 => ⟨fun h => Nat.lt_irrefl m (mem_rngD m m h), nd_rngD m⟩

theorem nd_allL (m : Nat) : ∀ n : Nat, ND (allL m n)
  | 0 => ⟨(fun h => nomatch h), trivial⟩
  | n + 1 => nd_consAll (allL m n) (nd_allL m n) (rngD m) (nd_rngD m)

end Kuhn8

#print axioms Kuhn8.rngD
#print axioms Kuhn8.consAll
#print axioms Kuhn8.allL
#print axioms Kuhn8.AllLt
#print axioms Kuhn8.mem_app_l
#print axioms Kuhn8.mem_app_r
#print axioms Kuhn8.mem_app
#print axioms Kuhn8.mem_map_cons
#print axioms Kuhn8.mem_map_inv
#print axioms Kuhn8.mem_rngD
#print axioms Kuhn8.rngD_mem
#print axioms Kuhn8.mem_consAll
#print axioms Kuhn8.consAll_mem
#print axioms Kuhn8.mem_allL
#print axioms Kuhn8.allL_mem
#print axioms Kuhn8.nd_app
#print axioms Kuhn8.cons_inj_tail
#print axioms Kuhn8.nd_map_cons
#print axioms Kuhn8.nd_consAll
#print axioms Kuhn8.nd_rngD
#print axioms Kuhn8.nd_allL
