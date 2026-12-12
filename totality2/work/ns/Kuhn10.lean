/-
  ns/Kuhn10.lean — T37 goal NS-CN1c-2 (enumeration of configurations): the list cfgs M n of all configurations
  (b, ps, i) with b ∈ allL M n, ps a permutation of 0, …, n − 1 (perms n: the lists of allL n n in which every
  k < n occurs once) and i ≤ n. It has no duplicates, and for M > 0 its members are exactly the valid
  configurations of ns/Kuhn9.
    filterL, mem_filter, filter_mem, nd_filter       filtering a list
    tri, triB, cfgAll, mem_cfgAll, cfgAll_mem, nd_cfgAll    products of lists
    allBelow, permB, perms                           the permutation test
    cnt_rngD_lt, cnt_rngD_ge, cnt_ge, lt_of_cnt_pos  counts in rngD n and in lists of small entries
    cfgs, mem_cfgs (members are valid), cfgs_mem (valid configurations are members), nd_cfgs
  Lean 4 core plus ns/Kuhn9. Proofs by hand.
-/
import ns.Kuhn9

namespace Kuhn10
open Kuhn3 Kuhn4 Kuhn5 Kuhn8 Kuhn9 InvPar

abbrev Cfg := List Nat × List Nat × Nat

section
variable {α : Type}

/-- The members x of l with p x = true. -/
def filterL (p : α → Bool) : List α → List α
  | [] => []
  | x :: l =>
    match p x with
    | true => x :: filterL p l
    | false => filterL p l

theorem mem_filter (p : α → Bool) {x : α} : ∀ {l : List α}, x ∈ filterL p l → x ∈ l ∧ p x = true
  | [], h => nomatch h
  | y :: l, h => by
    cases hy : p y with
    | true =>
      have h' : x ∈ y :: filterL p l := by
        have e : filterL p (y :: l) = y :: filterL p l := by
          show (match p y with
            | true => y :: filterL p l
            | false => filterL p l) = y :: filterL p l
          rw [hy]
        rw [← e]
        exact h
      cases h' with
      | head => exact ⟨List.Mem.head _, hy⟩
      | tail _ h2 =>
        have r := mem_filter p h2
        exact ⟨List.Mem.tail _ r.1, r.2⟩
    | false =>
      have h' : x ∈ filterL p l := by
        have e : filterL p (y :: l) = filterL p l := by
          show (match p y with
            | true => y :: filterL p l
            | false => filterL p l) = filterL p l
          rw [hy]
        rw [← e]
        exact h
      have r := mem_filter p h'
      exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem filter_mem (p : α → Bool) {x : α} (hx : p x = true) : ∀ {l : List α}, x ∈ l → x ∈ filterL p l
  | [], h => nomatch h
  | y :: l, h => by
    cases hy : p y with
    | true =>
      have e : filterL p (y :: l) = y :: filterL p l := by
        show (match p y with
          | true => y :: filterL p l
          | false => filterL p l) = y :: filterL p l
        rw [hy]
      rw [e]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h2 => exact List.Mem.tail _ (filter_mem p hx h2)
    | false =>
      have e : filterL p (y :: l) = filterL p l := by
        show (match p y with
          | true => y :: filterL p l
          | false => filterL p l) = filterL p l
        rw [hy]
      rw [e]
      cases h with
      | head => exact absurd (hy.symm.trans hx) (fun h0 => Bool.noConfusion h0)
      | tail _ h2 => exact filter_mem p hx h2

theorem nd_filter (p : α → Bool) : ∀ l : List α, ND l → ND (filterL p l)
  | [], _ => trivial
  | y :: l, nd => by
    cases hy : p y with
    | true =>
      have e : filterL p (y :: l) = y :: filterL p l := by
        show (match p y with
          | true => y :: filterL p l
          | false => filterL p l) = y :: filterL p l
        rw [hy]
      rw [e]
      exact ⟨fun h => nd.1 (mem_filter p h).1, nd_filter p l nd.2⟩
    | false =>
      have e : filterL p (y :: l) = filterL p l := by
        show (match p y with
          | true => y :: filterL p l
          | false => filterL p l) = filterL p l
        rw [hy]
      rw [e]
      exact nd_filter p l nd.2

theorem nd_app' : ∀ (l m : List α), ND l → ND m → (∀ x, x ∈ l → ¬ x ∈ m) → ND (l ++ m)
  | [], _, _, hm, _ => hm
  | a :: l, m, hl, hm, hd => by
    refine ⟨fun h => ?_, nd_app' l m hl.2 hm (fun x hx => hd x (List.Mem.tail _ hx))⟩
    cases mem_app h with
    | inl h1 => exact hl.1 h1
    | inr h1 => exact hd a (List.Mem.head _) h1

end

/-! Products. -/

/-- (b, ps, i) for i in is. -/
def tri (b ps : List Nat) : List Nat → List Cfg
  | [] => []
  | i :: is => (b, ps, i) :: tri b ps is

/-- (b, ps, i) for ps in pss, i in is. -/
def triB (b : List Nat) : List (List Nat) → List Nat → List Cfg
  | [], _ => []
  | ps :: pss, is => tri b ps is ++ triB b pss is

/-- (b, ps, i) for b in bs, ps in pss, i in is. -/
def cfgAll : List (List Nat) → List (List Nat) → List Nat → List Cfg
  | [], _, _ => []
  | b :: bs, pss, is => triB b pss is ++ cfgAll bs pss is

theorem mem_tri (b ps : List Nat) {x : Cfg} : ∀ {is : List Nat}, x ∈ tri b ps is → x = (b, ps, x.2.2) ∧ x.2.2 ∈ is
  | [], h => nomatch h
  | i :: is, h => by
    cases h with
    | head => exact ⟨rfl, List.Mem.head _⟩
    | tail _ h2 =>
      have r := mem_tri b ps h2
      exact ⟨r.1, List.Mem.tail _ r.2⟩

theorem tri_mem (b ps : List Nat) (i : Nat) : ∀ {is : List Nat}, i ∈ is → (b, ps, i) ∈ tri b ps is
  | [], h => nomatch h
  | _ :: _, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (tri_mem b ps i h2)

theorem mem_triB (b : List Nat) {x : Cfg} (is : List Nat) : ∀ {pss : List (List Nat)}, x ∈ triB b pss is →
    x.1 = b ∧ x.2.1 ∈ pss ∧ x.2.2 ∈ is
  | [], h => nomatch h
  | ps :: pss, h => by
    cases mem_app h with
    | inl h1 =>
      have r := mem_tri b ps h1
      rw [r.1]
      exact ⟨rfl, List.Mem.head _, r.2⟩
    | inr h1 =>
      have r := mem_triB b is h1
      exact ⟨r.1, List.Mem.tail _ r.2.1, r.2.2⟩

theorem triB_mem (b ps : List Nat) (i : Nat) (is : List Nat) (hi : i ∈ is) : ∀ {pss : List (List Nat)}, ps ∈ pss →
    (b, ps, i) ∈ triB b pss is
  | [], h => nomatch h
  | _ :: _, h => by
    cases h with
    | head => exact mem_app_l _ (tri_mem b ps i hi)
    | tail _ h2 => exact mem_app_r _ (triB_mem b ps i is hi h2)

theorem mem_cfgAll {x : Cfg} (pss : List (List Nat)) (is : List Nat) : ∀ {bs : List (List Nat)},
    x ∈ cfgAll bs pss is → x.1 ∈ bs ∧ x.2.1 ∈ pss ∧ x.2.2 ∈ is
  | [], h => nomatch h
  | b :: bs, h => by
    cases mem_app h with
    | inl h1 =>
      have r := mem_triB b is h1
      rw [r.1]
      exact ⟨List.Mem.head _, r.2⟩
    | inr h1 =>
      have r := mem_cfgAll pss is h1
      exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem cfgAll_mem (b ps : List Nat) (i : Nat) (pss : List (List Nat)) (is : List Nat) (hp : ps ∈ pss)
    (hi : i ∈ is) : ∀ {bs : List (List Nat)}, b ∈ bs → (b, ps, i) ∈ cfgAll bs pss is
  | [], h => nomatch h
  | _ :: _, h => by
    cases h with
    | head => exact mem_app_l _ (triB_mem b ps i is hi hp)
    | tail _ h2 => exact mem_app_r _ (cfgAll_mem b ps i pss is hp hi h2)

theorem nd_tri (b ps : List Nat) : ∀ is : List Nat, ND is → ND (tri b ps is)
  | [], _ => trivial
  | i :: is, nd => by
    refine ⟨fun h => ?_, nd_tri b ps is nd.2⟩
    have r := mem_tri b ps h
    exact nd.1 r.2

theorem nd_triB (b : List Nat) (is : List Nat) (hi : ND is) : ∀ pss : List (List Nat), ND pss → ND (triB b pss is)
  | [], _ => trivial
  | ps :: pss, nd => by
    apply nd_app' _ _ (nd_tri b ps is hi) (nd_triB b is hi pss nd.2)
    intro x h1 h2
    have r1 := mem_tri b ps h1
    have r2 := mem_triB b is h2
    have e : x.2.1 = ps := by rw [r1.1]
    rw [e] at r2
    exact nd.1 r2.2.1

theorem nd_cfgAll (pss : List (List Nat)) (is : List Nat) (hp : ND pss) (hi : ND is) :
    ∀ bs : List (List Nat), ND bs → ND (cfgAll bs pss is)
  | [], _ => trivial
  | b :: bs, nd => by
    apply nd_app' _ _ (nd_triB b is hi pss hp) (nd_cfgAll pss is hp hi bs nd.2)
    intro x h1 h2
    have r1 := mem_triB b is h1
    have r2 := mem_cfgAll pss is h2
    rw [r1.1] at r2
    exact nd.1 r2.1

/-! Permutations. -/

/-- f k = true for every k < n. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

theorem allBelow_of (f : Nat → Bool) : ∀ n, allBelow f n = true → ∀ k, k < n → f k = true
  | 0, _, _, hk => absurd hk (Nat.not_succ_le_zero _)
  | n + 1, h, k, hk => by
    have h' : (f n && allBelow f n) = true := h
    cases hf : f n with
    | false =>
      rw [hf] at h'
      exact Bool.noConfusion h'
    | true =>
      rw [hf] at h'
      cases Nat.lt_or_ge k n with
      | inl hl => exact allBelow_of f n h' k hl
      | inr hg =>
        have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) hg
        rw [e]
        exact hf

theorem of_allBelow (f : Nat → Bool) : ∀ n, (∀ k, k < n → f k = true) → allBelow f n = true
  | 0, _ => rfl
  | n + 1, h => by
    show (f n && allBelow f n) = true
    rw [h n (Nat.lt_succ_self n), of_allBelow f n (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n)))]
    rfl

/-- Every k < n occurs once. -/
def permB (n : Nat) (ps : List Nat) : Bool := allBelow (fun k => Nat.beq (cnt k ps) 1) n

/-- The permutations of 0, …, n − 1. -/
def perms (n : Nat) : List (List Nat) := filterL (permB n) (allL n n)

theorem cnt_rngD_ge (k : Nat) : ∀ n : Nat, n ≤ k → cnt k (rngD n) = 0
  | 0, _ => rfl
  | n + 1, h => by
    have hb : Nat.beq n k = false := by
      cases hb : Nat.beq n k with
      | false => rfl
      | true =>
        have e := eq_of_beq n k hb
        rw [e] at h
        exact absurd h (Nat.not_succ_le_self k)
    show cnt k (n :: rngD n) = 0
    rw [cnt_cons_f k n (rngD n) hb]
    exact cnt_rngD_ge k n (Nat.le_trans (Nat.le_succ n) h)

theorem cnt_rngD_lt (k : Nat) : ∀ n : Nat, k < n → cnt k (rngD n) = 1
  | 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, h => by
    cases Nat.lt_or_ge k n with
    | inl hl =>
      have hb : Nat.beq n k = false := by
        cases hb : Nat.beq n k with
        | false => rfl
        | true =>
          have e := eq_of_beq n k hb
          rw [e] at hl
          exact absurd hl (Nat.lt_irrefl k)
      show cnt k (n :: rngD n) = 1
      rw [cnt_cons_f k n (rngD n) hb]
      exact cnt_rngD_lt k n hl
    | inr hg =>
      have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]
      show cnt n (n :: rngD n) = 1
      rw [cnt_cons_t n n (rngD n) (beq_self n)]
      exact congrArg (fun m => m + 1) (cnt_rngD_ge n n (Nat.le_refl n))

/-- Lists of entries < n do not contain k ≥ n. -/
theorem cnt_ge (n k : Nat) (hk : n ≤ k) : ∀ ps : List Nat, AllLt n ps → cnt k ps = 0
  | [], _ => rfl
  | x :: ps, h => by
    have hb : Nat.beq x k = false := by
      cases hb : Nat.beq x k with
      | false => rfl
      | true =>
        have e := eq_of_beq x k hb
        have hx := h.1
        rw [e] at hx
        exact absurd (Nat.lt_of_lt_of_le hx hk) (Nat.lt_irrefl k)
    rw [cnt_cons_f k x ps hb]
    exact cnt_ge n k hk ps h.2

/-- If no k ≥ n occurs, the entries are < n. -/
theorem allLt_of_cnt (n : Nat) : ∀ ps : List Nat, (∀ k, n ≤ k → cnt k ps = 0) → AllLt n ps
  | [], _ => trivial
  | x :: ps, h => by
    refine ⟨?_, allLt_of_cnt n ps (fun k hk => ?_)⟩
    · cases Nat.lt_or_ge x n with
      | inl hl => exact hl
      | inr hg =>
        have h1 := h x hg
        rw [cnt_cons_t x x ps (beq_self x)] at h1
        exact Nat.noConfusion h1
    · have h1 := h k hk
      cases hb : Nat.beq x k with
      | true =>
        rw [cnt_cons_t k x ps hb] at h1
        exact Nat.noConfusion h1
      | false =>
        rw [cnt_cons_f k x ps hb] at h1
        exact h1

theorem perm_cnt (n : Nat) (ps : List Nat) (hp : ps ∈ perms n) : (∀ k, cnt k ps = cnt k (rngD n)) ∧ ps.length = n := by
  have r := mem_filter (permB n) hp
  have ha := mem_allL n n ps r.1
  refine ⟨fun k => ?_, ha.1⟩
  cases Nat.lt_or_ge k n with
  | inl hl =>
    rw [cnt_rngD_lt k n hl]
    exact eq_of_beq _ _ (allBelow_of _ n r.2 k hl)
  | inr hg =>
    rw [cnt_rngD_ge k n hg, cnt_ge n k hg ps ha.2]

theorem cnt_perm (n : Nat) (ps : List Nat) (hc : ∀ k, cnt k ps = cnt k (rngD n)) (hl : ps.length = n) :
    ps ∈ perms n := by
  have ha : AllLt n ps := allLt_of_cnt n ps (fun k hk => (hc k).trans (cnt_rngD_ge k n hk))
  apply filter_mem (permB n) _ (allL_mem n n ps hl ha)
  apply of_allBelow
  intro k hk
  exact (congrArg (fun m => Nat.beq m 1) ((hc k).trans (cnt_rngD_lt k n hk))).trans (beq_self 1)

/-! Configurations. -/

/-- All valid configurations of the Kuhn triangulation of {0, …, M}ⁿ. -/
def cfgs (M n : Nat) : List Cfg := cfgAll (allL M n) (perms n) (rngD (n + 1))

theorem atN_lt (M : Nat) (hM : 0 < M) : ∀ (b : List Nat), AllLt M b → ∀ q, Nat.blt (atN b q) M = true
  | [], _, _ => Nat.ble_eq_true_of_le hM
  | _ :: _, h, 0 => Nat.ble_eq_true_of_le h.1
  | _ :: b, h, q + 1 => atN_lt M hM b h.2 q

theorem allLt_of_at (M : Nat) : ∀ (b : List Nat), (∀ q, Nat.blt (atN b q) M = true) → AllLt M b
  | [], _ => trivial
  | _ :: b, h => ⟨Nat.le_of_ble_eq_true (h 0), allLt_of_at M b (fun q => h (q + 1))⟩

/-- **Members are valid.** -/
theorem mem_cfgs (M n : Nat) (hM : 0 < M) (x : Cfg) (h : x ∈ cfgs M n) : Valid M n x := by
  have r := mem_cfgAll (perms n) (rngD (n + 1)) h
  have hb := mem_allL M n x.1 r.1
  have hp := perm_cnt n x.2.1 r.2.1
  exact ⟨hb.1, atN_lt M hM x.1 hb.2, hp.1, hp.2, Nat.le_of_lt_succ (mem_rngD (n + 1) x.2.2 r.2.2)⟩

/-- **Valid configurations are members.** -/
theorem cfgs_mem (M n : Nat) (b ps : List Nat) (i : Nat) (h : Valid M n (b, ps, i)) : (b, ps, i) ∈ cfgs M n :=
  cfgAll_mem b ps i (perms n) (rngD (n + 1)) (cnt_perm n ps h.2.2.1 h.2.2.2.1)
    (rngD_mem (n + 1) i (Nat.lt_succ_of_le h.2.2.2.2)) (allL_mem M n b h.1 (allLt_of_at M b h.2.1))

theorem nd_cfgs (M n : Nat) : ND (cfgs M n) :=
  nd_cfgAll (perms n) (rngD (n + 1)) (nd_filter _ _ (nd_allL n n)) (nd_rngD (n + 1)) (allL M n) (nd_allL M n)

end Kuhn10

#print axioms Kuhn10.filterL
#print axioms Kuhn10.mem_filter
#print axioms Kuhn10.filter_mem
#print axioms Kuhn10.nd_filter
#print axioms Kuhn10.nd_app'
#print axioms Kuhn10.tri
#print axioms Kuhn10.triB
#print axioms Kuhn10.cfgAll
#print axioms Kuhn10.mem_tri
#print axioms Kuhn10.tri_mem
#print axioms Kuhn10.mem_triB
#print axioms Kuhn10.triB_mem
#print axioms Kuhn10.mem_cfgAll
#print axioms Kuhn10.cfgAll_mem
#print axioms Kuhn10.nd_tri
#print axioms Kuhn10.nd_triB
#print axioms Kuhn10.nd_cfgAll
#print axioms Kuhn10.allBelow
#print axioms Kuhn10.allBelow_of
#print axioms Kuhn10.of_allBelow
#print axioms Kuhn10.permB
#print axioms Kuhn10.perms
#print axioms Kuhn10.cnt_rngD_lt
#print axioms Kuhn10.cnt_rngD_ge
#print axioms Kuhn10.cnt_ge
#print axioms Kuhn10.allLt_of_cnt
#print axioms Kuhn10.perm_cnt
#print axioms Kuhn10.cnt_perm
#print axioms Kuhn10.cfgs
#print axioms Kuhn10.atN_lt
#print axioms Kuhn10.allLt_of_at
#print axioms Kuhn10.mem_cfgs
#print axioms Kuhn10.cfgs_mem
#print axioms Kuhn10.nd_cfgs
