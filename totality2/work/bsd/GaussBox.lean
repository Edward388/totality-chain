/-
  bsd/GaussBox.lean — T39 goal BB-1q-4c-3 (toward the irreducible divisor of a Gaussian integer): every divisor of a
  Gaussian integer a of norm n > 0 lies in the finite box of pairs with coordinates of absolute value at most n, and a
  property decided on each element of a list is decided on the list. The norm is computed in Nat (normN, with
  x x = |x|^2); a divisor d of a has n = N(d) C with C > 0 (div_norm), so |d1|, |d2| <= N(d) <= n (mem_box_div).
    absN, sq_absN, normN, norm_eq     the norm in Nat
    intsL, mem_intsL, mem_ints        the integers of absolute value at most n
    rowL, boxL, mem_row, mem_box      the box of pairs
    mem_app_l, mem_app_r              membership in appended lists
    le_sq, le_mul_pos                 a <= a a, D <= D C for C > 0
    div_norm, mem_box_div             divisors lie in the box
    list_dec                          decision over a list
  Lean 4 core plus bsd/GaussNorm. Proofs by hand.
-/
import bsd.GaussNorm

namespace GaussBox
open LibInt EulerMatch GaussEuclid GaussNorm

/-- The absolute value of an integer as a natural number. -/
def absN : Int → Nat
  | Int.ofNat j => j
  | Int.negSucc j => j + 1

theorem sq_absN : ∀ x : Int, x * x = Int.ofNat (absN x * absN x)
  | Int.ofNat _ => rfl
  | Int.negSucc _ => rfl

/-- The norm as a natural number. -/
def normN (u : Int × Int) : Nat := absN u.1 * absN u.1 + absN u.2 * absN u.2

theorem norm_eq (u : Int × Int) : gnormI u = Int.ofNat (normN u) := by
  show u.1 * u.1 + u.2 * u.2 = Int.ofNat (absN u.1 * absN u.1 + absN u.2 * absN u.2)
  rw [sq_absN u.1, sq_absN u.2]
  rfl

/-- The integers of absolute value at most n (and -(n+1)). -/
def intsL : Nat → List Int
  | 0 => [Int.ofNat 0, Int.negSucc 0]
  | k + 1 => Int.ofNat (k + 1) :: Int.negSucc (k + 1) :: intsL k

theorem mem_intsL : ∀ (n j : Nat), j ≤ n → Int.ofNat j ∈ intsL n ∧ Int.negSucc j ∈ intsL n
  | 0, j, h => by
    cases j with
    | zero => exact ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
    | succ j' => exact absurd h (Nat.not_succ_le_zero j')
  | n + 1, j, h => by
    cases Nat.lt_or_ge j (n + 1) with
    | inl hl =>
      have r := mem_intsL n j (Nat.le_of_lt_succ hl)
      exact ⟨List.Mem.tail _ (List.Mem.tail _ r.1), List.Mem.tail _ (List.Mem.tail _ r.2)⟩
    | inr hg =>
      have e : j = n + 1 := Nat.le_antisymm h hg
      rw [e]
      exact ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩

theorem mem_ints (n : Nat) (x : Int) (h : absN x ≤ n) : x ∈ intsL n := by
  cases x with
  | ofNat j => exact (mem_intsL n j h).1
  | negSucc j => exact (mem_intsL n j (Nat.le_trans (Nat.le_succ j) h)).2

/-- The pairs (x, y) with y in a list. -/
def rowL (x : Int) : List Int → List (Int × Int)
  | [] => []
  | y :: ys => (x, y) :: rowL x ys

/-- The pairs (x, y) with x in the second list and y in the first. -/
def boxL (ys : List Int) : List Int → List (Int × Int)
  | [] => []
  | x :: xs => rowL x ys ++ boxL ys xs

theorem mem_row (x y : Int) : ∀ ys : List Int, y ∈ ys → (x, y) ∈ rowL x ys
  | [], h => nomatch h
  | z :: zs, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_row x y zs h')

theorem mem_app_l {α : Type} (a : α) : ∀ (l1 l2 : List α), a ∈ l1 → a ∈ l1 ++ l2
  | [], _, h => nomatch h
  | b :: l1, l2, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l a l1 l2 h')

theorem mem_app_r {α : Type} (a : α) : ∀ (l1 l2 : List α), a ∈ l2 → a ∈ l1 ++ l2
  | [], _, h => h
  | _ :: l1, l2, h => List.Mem.tail _ (mem_app_r a l1 l2 h)

theorem mem_box (x y : Int) (ys : List Int) (hy : y ∈ ys) : ∀ xs : List Int, x ∈ xs → (x, y) ∈ boxL ys xs
  | [], h => nomatch h
  | z :: zs, h => by
    cases h with
    | head => exact mem_app_l _ _ _ (mem_row x y ys hy)
    | tail _ h' => exact mem_app_r _ _ _ (mem_box x y ys hy zs h')

theorem le_sq (a : Nat) : a ≤ a * a := by
  cases a with
  | zero => exact Nat.le_refl 0
  | succ a' => exact LibMod.le_add_l (a' + 1) ((a' + 1) * a')

theorem le_mul_pos (D C : Nat) (hC : 0 < C) : D ≤ D * C := by
  cases C with
  | zero => exact absurd hC (Nat.lt_irrefl 0)
  | succ C' => exact LibMod.le_add_l D (D * C')

/-- **A divisor of a has n = N(d) C with C > 0, so N(d) <= n.** -/
theorem div_norm (d a : Int × Int) (h : GDvd d a) (n : Nat) (hn : 0 < n) (ha : gnormI a = Int.ofNat n) :
    ∃ C, 0 < C ∧ n = normN d * C := by
  obtain ⟨c, hc⟩ := dvd_norm d a h
  rw [ha, norm_eq d, norm_eq c] at hc
  have e : n = normN d * normN c := Int.ofNat.inj hc
  refine ⟨normN c, ?_, e⟩
  revert e
  generalize normN c = C
  intro e
  cases C with
  | zero => rw [e] at hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ C' => exact Nat.succ_le_succ (Nat.zero_le C')

/-- **Every divisor of a lies in the box of side n = N(a).** -/
theorem mem_box_div (d a : Int × Int) (h : GDvd d a) (n : Nat) (hn : 0 < n) (ha : gnormI a = Int.ofNat n) :
    d ∈ boxL (intsL n) (intsL n) := by
  obtain ⟨C, hC, e⟩ := div_norm d a h n hn ha
  have hD : normN d ≤ n := by rw [e]; exact le_mul_pos _ _ hC
  have h1 : absN d.1 ≤ n :=
    Nat.le_trans (Nat.le_trans (le_sq _) (Nat.le_add_right _ (absN d.2 * absN d.2))) hD
  have h2 : absN d.2 ≤ n :=
    Nat.le_trans (Nat.le_trans (le_sq _) (LibMod.le_add_l _ (absN d.1 * absN d.1))) hD
  exact mem_box d.1 d.2 _ (mem_ints n d.2 h2) _ (mem_ints n d.1 h1)

/-- **A property decided on each element of a list is decided on the list.** -/
theorem list_dec {α : Type} (P : α → Prop) : ∀ (l : List α), (∀ x, x ∈ l → P x ∨ ¬ P x) →
    (∃ x, x ∈ l ∧ P x) ∨ ∀ x, x ∈ l → ¬ P x
  | [], _ => Or.inr (fun _ hx => nomatch hx)
  | y :: ys, h => by
    cases h y (List.Mem.head _) with
    | inl hy => exact Or.inl ⟨y, List.Mem.head _, hy⟩
    | inr hy =>
      cases list_dec P ys (fun x hx => h x (List.Mem.tail _ hx)) with
      | inl e =>
        obtain ⟨x, hx, px⟩ := e
        exact Or.inl ⟨x, List.Mem.tail _ hx, px⟩
      | inr hn =>
        refine Or.inr (fun x hx => ?_)
        cases hx with
        | head => exact hy
        | tail _ hx' => exact hn x hx'

end GaussBox

#print axioms GaussBox.absN
#print axioms GaussBox.sq_absN
#print axioms GaussBox.normN
#print axioms GaussBox.norm_eq
#print axioms GaussBox.intsL
#print axioms GaussBox.mem_intsL
#print axioms GaussBox.mem_ints
#print axioms GaussBox.rowL
#print axioms GaussBox.boxL
#print axioms GaussBox.mem_row
#print axioms GaussBox.mem_app_l
#print axioms GaussBox.mem_app_r
#print axioms GaussBox.mem_box
#print axioms GaussBox.le_sq
#print axioms GaussBox.le_mul_pos
#print axioms GaussBox.div_norm
#print axioms GaussBox.mem_box_div
#print axioms GaussBox.list_dec
