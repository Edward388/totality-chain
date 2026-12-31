/-
  lib/NormList.lean — T46 shared library (G2437, for agent1 T48 (a(n) as a finite sum)):
  the finite list of normalized elements of norm n in O = ℤ[θ] (θ² = θ − K, K = k + 2, d = 4K − 1 = e + 1).
    ints          the integers z with |z| ≤ m (own recursion, membership both ways)
    collect, grid filtering a box by a Boolean test (own recursion, no List library lemmas)
    nrmL          the box |x| ≤ 2n, |y| ≤ n filtered by N(x, y) = n and nrmB (lib/NrmDec)
    nrmL_iff      g ∈ nrmL ↔ N(g) = n ∧ g normalized
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NrmDec
import lib.BoxBound

namespace LibNormList
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec LibBoxBound

def ints : Nat → List Int
  | 0 => [0]
  | m + 1 => ((m + 1 : Nat) : Int) :: (-((m + 1 : Nat) : Int)) :: ints m

theorem ints_complete : ∀ (m : Nat) (z : Int), z.natAbs ≤ m → z ∈ ints m
  | 0, Int.ofNat a, h => by
    have : a = 0 := Nat.le_antisymm h (Nat.zero_le a)
    rw [this]; exact List.Mem.head _
  | 0, Int.negSucc a, h => absurd h (Nat.not_succ_le_zero a)
  | m + 1, z, h => by
    cases Nat.decEq z.natAbs (m + 1) with
    | isTrue e =>
      cases z with
      | ofNat a =>
        have : a = m + 1 := e
        rw [this]; exact List.Mem.head _
      | negSucc a =>
        have : a + 1 = m + 1 := e
        have ha : a = m := Nat.succ.inj this
        rw [ha]; exact List.Mem.tail _ (List.Mem.head _)
    | isFalse ne =>
      have hm : z.natAbs ≤ m := by
        cases Nat.lt_or_ge z.natAbs (m + 1) with
        | inl l => exact Nat.le_of_lt_succ l
        | inr g => exact absurd (Nat.le_antisymm h g) ne
      exact List.Mem.tail _ (List.Mem.tail _ (ints_complete m z hm))

/-- own append membership (List.mem_append uses propext). -/
theorem mem_app_l {α : Type} {x : α} : ∀ {l1 : List α} (l2 : List α), x ∈ l1 → x ∈ l1 ++ l2
  | _ :: _, _, List.Mem.head _ => List.Mem.head _
  | a :: _, l2, List.Mem.tail _ h => List.Mem.tail a (mem_app_l l2 h)

theorem mem_app_r {α : Type} {x : α} : ∀ (l1 : List α) {l2 : List α}, x ∈ l2 → x ∈ l1 ++ l2
  | [], _, h => h
  | a :: l1, _, h => List.Mem.tail a (mem_app_r l1 h)

theorem mem_app_or {α : Type} {x : α} : ∀ (l1 l2 : List α), x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2
  | [], _, h => Or.inr h
  | a :: l1, l2, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_or l1 l2 h' with
      | inl h1 => exact Or.inl (List.Mem.tail a h1)
      | inr h2 => exact Or.inr h2

def collect (f : Int → Int → Bool) (y : Int) : List Int → List (Int × Int)
  | [] => []
  | x :: xs => cond (f x y) ((x, y) :: collect f y xs) (collect f y xs)

def grid (f : Int → Int → Bool) (xs : List Int) : List Int → List (Int × Int)
  | [] => []
  | y :: ys => collect f y xs ++ grid f xs ys

theorem collect_sound (f : Int → Int → Bool) (y : Int) : ∀ (xs : List Int) (g : Int × Int), g ∈ collect f y xs →
    g.2 = y ∧ f g.1 g.2 = true
  | [], _, h => nomatch h
  | x :: xs, g, h => by
    cases hf : f x y with
    | false =>
      have h' : g ∈ collect f y xs := by
        have : collect f y (x :: xs) = collect f y xs := by show cond (f x y) _ _ = _; rw [hf]; rfl
        rw [this] at h; exact h
      exact collect_sound f y xs g h'
    | true =>
      have : collect f y (x :: xs) = (x, y) :: collect f y xs := by show cond (f x y) _ _ = _; rw [hf]; rfl
      rw [this] at h
      cases h with
      | head => exact ⟨rfl, hf⟩
      | tail _ h' => exact collect_sound f y xs g h'

theorem collect_complete (f : Int → Int → Bool) (y : Int) : ∀ (xs : List Int) (x : Int), x ∈ xs → f x y = true →
    (x, y) ∈ collect f y xs
  | _ :: xs, _, List.Mem.head _, hf => by
    show (_, y) ∈ cond (f _ y) _ _
    rw [hf]; exact List.Mem.head _
  | a :: xs, x, List.Mem.tail _ h, hf => by
    have ih := collect_complete f y xs x h hf
    show (x, y) ∈ cond (f a y) _ _
    cases f a y with
    | false => exact ih
    | true => exact List.Mem.tail _ ih

theorem grid_sound (f : Int → Int → Bool) (xs : List Int) : ∀ (ys : List Int) (g : Int × Int), g ∈ grid f xs ys →
    f g.1 g.2 = true
  | [], _, h => nomatch h
  | y :: ys, g, h => by
    cases mem_app_or _ _ h with
    | inl h1 => exact (collect_sound f y xs g h1).2
    | inr h2 => exact grid_sound f xs ys g h2

theorem grid_complete (f : Int → Int → Bool) (xs : List Int) : ∀ (ys : List Int) (x y : Int), x ∈ xs → y ∈ ys →
    f x y = true → (x, y) ∈ grid f xs ys
  | _ :: _, x, _, hx, List.Mem.head _, hf => mem_app_l _ (collect_complete f _ xs x hx hf)
  | _ :: ys, x, y, hx, List.Mem.tail _ hy, hf => mem_app_r _ (grid_complete f xs ys x y hx hy hf)

def test (k e n : Nat) (x y : Int) : Bool :=
  decide (N ((k + 2 : Nat) : Int) x y = (n : Int)) && nrmB e ((k + 2 : Nat) : Int) (x, y)

/-- the normalized elements of norm n. -/
def nrmL (k e n : Nat) : List (Int × Int) := grid (test k e n) (ints (2 * n)) (ints n)

/-- **Membership in nrmL.** -/
theorem nrmL_iff (k e n : Nat) (g : Int × Int) :
    g ∈ nrmL k e n ↔ (Nm ((k + 2 : Nat) : Int) g = (n : Int) ∧ Nrm (e + 1) ((k + 2 : Nat) : Int) g) := by
  obtain ⟨x, y⟩ := g
  constructor
  · intro h
    have ht := grid_sound _ _ _ _ h
    obtain ⟨h1, h2⟩ := and_split ht
    exact ⟨of_decide_eq_true h1, (nrmB_iff e _ (x, y)).1 h2⟩
  · intro ⟨h1, h2⟩
    have hN : N ((k + 2 : Nat) : Int) x y = (n : Int) := h1
    refine grid_complete _ _ _ x y (ints_complete _ x (box_x k x y n hN)) (ints_complete _ y (box_y k x y n hN)) ?_
    show (decide (N ((k + 2 : Nat) : Int) x y = (n : Int)) && nrmB e ((k + 2 : Nat) : Int) (x, y)) = true
    rw [decide_eq_true hN, (nrmB_iff e _ (x, y)).2 h2]; rfl

/-- d = 163, n = 41: exactly two normalized elements, a conjugate pair π = (−1, 1), π̄ = (0, −1). -/
theorem ex41 : nrmL 39 162 41 = [(-1, 1), (0, -1)] := by decide +kernel

end LibNormList

#print axioms LibNormList.ints_complete
#print axioms LibNormList.mem_app_or
#print axioms LibNormList.collect_sound
#print axioms LibNormList.collect_complete
#print axioms LibNormList.grid_sound
#print axioms LibNormList.grid_complete
#print axioms LibNormList.nrmL_iff
#print axioms LibNormList.ex41

#print axioms LibNormList.mem_app_l
#print axioms LibNormList.mem_app_r
