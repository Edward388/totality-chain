/-
  bsd/HeckeSplit.lean — T39 goal BB-1q-5b-5b-3 (the Hecke coefficient at a split prime): the filtered box of
  bsd/HeckeCoef has no repeated entries (the integers of absolute value at most n, the box of pairs and the filter
  keep distinct entries), so at a prime p with a primary pi of norm p its sum is
      hc p = pi + conj pi                                                         (hc_split)
  by bsd/GaussNormP.norm_p (the primary elements of norm p are pi and conj pi) and pi /= conj pi.
    ND, flt_sub, nd_flt, mem_app_or, nd_app       lists without repeats
    mem_row_inv, nd_row, mem_box_inv, nd_box      the box of pairs has no repeats
    bd, mem_bd, nd_ints                           the integers of absolute value at most n have no repeats
    gadd_zero, gadd_comm, only_one, two_sum       a two-element list without repeats sums to a + b
    pi_ne_conj                                    pi /= conj pi for a prime norm
    hc_split                                      the statement
  Lean 4 core plus bsd/HeckeCoef, bsd/GaussNormP. Proofs by hand.
-/
import bsd.HeckeCoef
import bsd.GaussNormP

namespace HeckeSplit
open LibInt EulerMatch GaussEuclid GaussBox GaussNorm HeckeCoef

/-- A list without repeated entries. -/
def ND {α : Type} : List α → Prop
  | [] => True
  | x :: l => ¬ (x ∈ l) ∧ ND l

theorem flt_sub {α : Type} (f : α → Bool) (x : α) : ∀ l : List α, x ∈ flt f l → x ∈ l
  | [], h => nomatch h
  | y :: l, h => by
    revert h
    show x ∈ cond (f y) (y :: flt f l) (flt f l) → x ∈ y :: l
    cases hy : f y with
    | true =>
      intro h
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (flt_sub f x l h')
    | false => exact fun h => List.Mem.tail _ (flt_sub f x l h)

theorem nd_flt {α : Type} (f : α → Bool) : ∀ l : List α, ND l → ND (flt f l)
  | [], _ => trivial
  | x :: l, h => by
    show ND (cond (f x) (x :: flt f l) (flt f l))
    cases hx : f x with
    | true => exact ⟨fun hm => h.1 (flt_sub f x l hm), nd_flt f l h.2⟩
    | false => exact nd_flt f l h.2

theorem mem_app_or {α : Type} : ∀ (l1 l2 : List α) {x : α}, x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2
  | [], _, _, h => Or.inr h
  | y :: l1, l2, x, h => by
    have h2 : x ∈ y :: (l1 ++ l2) := h
    cases h2 with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' => exact (mem_app_or l1 l2 h').elim (fun a => Or.inl (List.Mem.tail _ a)) Or.inr

theorem nd_app {α : Type} : ∀ (l1 l2 : List α), ND l1 → ND l2 → (∀ x, x ∈ l1 → ¬ (x ∈ l2)) → ND (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | x :: l1, l2, h1, h2, hd =>
    ⟨fun hm => (mem_app_or l1 l2 hm).elim h1.1 (hd x (List.Mem.head _)),
     nd_app l1 l2 h1.2 h2 (fun y hy => hd y (List.Mem.tail _ hy))⟩

theorem mem_row_inv (x : Int) : ∀ (ys : List Int) (p : Int × Int), p ∈ rowL x ys → p.1 = x ∧ p.2 ∈ ys
  | [], _, h => nomatch h
  | y :: ys, p, h => by
    have h' : p ∈ (x, y) :: rowL x ys := h
    cases h' with
    | head => exact ⟨rfl, List.Mem.head _⟩
    | tail _ h2 =>
      have r := mem_row_inv x ys p h2
      exact ⟨r.1, List.Mem.tail _ r.2⟩

theorem nd_row (x : Int) : ∀ ys : List Int, ND ys → ND (rowL x ys)
  | [], _ => trivial
  | y :: ys, h => ⟨fun hm => h.1 (mem_row_inv x ys (x, y) hm).2, nd_row x ys h.2⟩

theorem mem_box_inv (ys : List Int) : ∀ (xs : List Int) (p : Int × Int), p ∈ boxL ys xs → p.1 ∈ xs
  | [], _, h => nomatch h
  | x :: xs, p, h => by
    cases mem_app_or (rowL x ys) (boxL ys xs) h with
    | inl a =>
      rw [(mem_row_inv x ys p a).1]
      exact List.Mem.head _
    | inr b => exact List.Mem.tail _ (mem_box_inv ys xs p b)

theorem nd_box (ys : List Int) (hy : ND ys) : ∀ xs : List Int, ND xs → ND (boxL ys xs)
  | [], _ => trivial
  | x :: xs, h => nd_app _ _ (nd_row x ys hy) (nd_box ys hy xs h.2) (fun p hp hp2 => by
      have a := (mem_row_inv x ys p hp).1
      have b := mem_box_inv ys xs p hp2
      rw [a] at b
      exact h.1 b)

/-- The bound on the entries of intsL k. -/
def bd (k : Nat) : Int → Prop
  | Int.ofNat j => j ≤ k
  | Int.negSucc j => j ≤ k

theorem mem_bd : ∀ (k : Nat) (x : Int), x ∈ intsL k → bd k x
  | 0, x, h => by
    have h' : x ∈ [Int.ofNat 0, Int.negSucc 0] := h
    cases h' with
    | head => exact Nat.le_refl 0
    | tail _ h2 =>
      cases h2 with
      | head => exact Nat.le_refl 0
      | tail _ h3 => exact nomatch h3
  | k + 1, x, h => by
    have h' : x ∈ Int.ofNat (k + 1) :: Int.negSucc (k + 1) :: intsL k := h
    cases h' with
    | head => exact Nat.le_refl (k + 1)
    | tail _ h2 =>
      cases h2 with
      | head => exact Nat.le_refl (k + 1)
      | tail _ h3 =>
        have b := mem_bd k x h3
        cases x with
        | ofNat j => exact Nat.le_succ_of_le b
        | negSucc j => exact Nat.le_succ_of_le b

theorem nd_ints : ∀ k : Nat, ND (intsL k)
  | 0 => ⟨(fun h => by
      have h' : Int.ofNat 0 ∈ [Int.negSucc 0] := h
      cases h' with
      | tail _ h3 => exact nomatch h3), ⟨(fun h => nomatch h), trivial⟩⟩
  | k + 1 => ⟨(fun h => by
      have h' : Int.ofNat (k + 1) ∈ Int.negSucc (k + 1) :: intsL k := h
      cases h' with
      | tail _ h3 => exact Nat.lt_irrefl k (mem_bd k _ h3)),
    ⟨fun h3 => Nat.lt_irrefl k (mem_bd k _ h3), nd_ints k⟩⟩

theorem gadd_zero (b : Int × Int) : gadd b (0, 0) = b := by
  show (b.1 + 0, b.2 + 0) = b
  have e1 : b.1 + 0 = b.1 := by lib_int
  have e2 : b.2 + 0 = b.2 := by lib_int
  rw [e1, e2]

theorem gadd_comm (a b : Int × Int) : gadd a b = gadd b a := by
  show (a.1 + b.1, a.2 + b.2) = (b.1 + a.1, b.2 + a.2)
  have e1 : a.1 + b.1 = b.1 + a.1 := by lib_int
  have e2 : a.2 + b.2 = b.2 + a.2 := by lib_int
  rw [e1, e2]

theorem only_one (c : Int × Int) : ∀ l : List (Int × Int), ND l → (∀ y, y ∈ l → y = c) → c ∈ l → l = [c]
  | [], _, _, h => nomatch h
  | [x], _, hy, _ => by rw [hy x (List.Mem.head _)]
  | x :: z :: l, hn, hy, _ => by
    have ex := hy x (List.Mem.head _)
    have ez := hy z (List.Mem.tail _ (List.Mem.head _))
    exact absurd (show x ∈ z :: l by rw [ex, ← ez]; exact List.Mem.head _) hn.1

/-- **A list without repeats whose entries are a or b, containing both, sums to a + b.** -/
theorem two_sum (a b : Int × Int) (hab : a ≠ b) : ∀ l : List (Int × Int), ND l → (∀ y, y ∈ l → y = a ∨ y = b) →
    a ∈ l → b ∈ l → gsumL l = gadd a b
  | [], _, _, h, _ => nomatch h
  | x :: l, hn, hy, ha, hb => by
    cases hy x (List.Mem.head _) with
    | inl e =>
      have bl : b ∈ l := by
        cases hb with
        | head => exact absurd e.symm hab
        | tail _ h => exact h
      have hl : l = [b] := only_one b l hn.2 (fun y hy' => (hy y (List.Mem.tail _ hy')).elim
        (fun ya => absurd (show x ∈ l by rw [e, ← ya]; exact hy') hn.1) id) bl
      rw [hl, e]
      exact congrArg (gadd a) (gadd_zero b)
    | inr e =>
      have al : a ∈ l := by
        cases ha with
        | head => exact absurd e hab
        | tail _ h => exact h
      have hl : l = [a] := only_one a l hn.2 (fun y hy' => (hy y (List.Mem.tail _ hy')).elim id
        (fun yb => absurd (show x ∈ l by rw [e, ← yb]; exact hy') hn.1)) al
      rw [hl, e]
      exact (congrArg (gadd b) (gadd_zero a)).trans (gadd_comm b a)

theorem pi_ne_conj (p : Nat) (hp : ∀ x y : Nat, x * y = p → x = 1 ∨ y = 1) (h1 : 1 < p) (pi : Int × Int)
    (npi : normN pi = p) : pi ≠ conj pi := by
  intro h
  have h2 : pi.2 = -pi.2 := congrArg Prod.snd h
  have h3 : pi.2 + pi.2 = 0 :=
    (congrArg (fun z => pi.2 + z) h2).trans (by lib_int)
  have h4 : Int.ofNat 2 * pi.2 = 0 := (by lib_int : Int.ofNat 2 * pi.2 = pi.2 + pi.2).trans h3
  have h0 : pi.2 = 0 := GaussDvdDec.mul_eq_zero_nat 2 (Nat.zero_lt_succ 1) pi.2 h4
  have e : absN pi.1 * absN pi.1 + absN (0 : Int) * absN (0 : Int) = p := by
    rw [← h0]
    exact npi
  have e2 : absN pi.1 * absN pi.1 = p := e
  cases hp (absN pi.1) (absN pi.1) e2 with
  | inl a =>
    rw [a] at e2
    have h5 : 1 < 1 * 1 := by
      rw [e2]
      exact h1
    exact Nat.lt_irrefl 1 h5
  | inr a =>
    rw [a] at e2
    have h5 : 1 < 1 * 1 := by
      rw [e2]
      exact h1
    exact Nat.lt_irrefl 1 h5

/-- **At a prime p with a primary pi of norm p, the Hecke coefficient is pi + conj pi.** -/
theorem hc_split (p : Nat) (hp : ∀ x y : Nat, x * y = p → x = 1 ∨ y = 1) (h1 : 1 < p) (pi : Int × Int)
    (hpi : GaussPrimFac.Primary pi) (npi : normN pi = p) : hc p = gadd pi (conj pi) := by
  have gpi : gnormI pi = Int.ofNat p := (norm_eq pi).trans (congrArg Int.ofNat npi)
  have ncj : normN (conj pi) = p :=
    Int.ofNat.inj (((norm_eq (conj pi)).symm.trans (GaussNormP.norm_conj pi)).trans gpi)
  exact two_sum pi (conj pi) (pi_ne_conj p hp h1 pi npi) (primL p)
    (nd_flt _ _ (nd_box _ (nd_ints p) _ (nd_ints p)))
    (fun y hy => GaussNormP.norm_p p hp h1 pi y hpi ((mem_primL p y).1 hy).2 gpi
      ((norm_eq y).trans (congrArg Int.ofNat ((mem_primL p y).1 hy).1)))
    ((mem_primL p pi).2 ⟨npi, hpi⟩)
    ((mem_primL p (conj pi)).2 ⟨ncj, GaussNormP.conj_primary pi hpi⟩)

end HeckeSplit

#print axioms HeckeSplit.ND
#print axioms HeckeSplit.flt_sub
#print axioms HeckeSplit.nd_flt
#print axioms HeckeSplit.mem_app_or
#print axioms HeckeSplit.nd_app
#print axioms HeckeSplit.mem_row_inv
#print axioms HeckeSplit.nd_row
#print axioms HeckeSplit.mem_box_inv
#print axioms HeckeSplit.nd_box
#print axioms HeckeSplit.bd
#print axioms HeckeSplit.mem_bd
#print axioms HeckeSplit.nd_ints
#print axioms HeckeSplit.gadd_zero
#print axioms HeckeSplit.gadd_comm
#print axioms HeckeSplit.only_one
#print axioms HeckeSplit.two_sum
#print axioms HeckeSplit.pi_ne_conj
#print axioms HeckeSplit.hc_split
