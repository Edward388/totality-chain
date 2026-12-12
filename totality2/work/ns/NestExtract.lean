/-
  ns/NestExtract.lean — T37 cycle 1746 (goal G852d): finite-depth extraction on nested grids. Given box indices
  b ℓ i < N for levels ℓ and indices i (truncations) in S, if |S| ≥ m·N^d + 1 then some S' ⊆ S with |S'| ≥ m + 1
  has all its members in the same box at every level ℓ < d — by d applications of the generalized pigeonhole.
  With BoxClose and CloseInterp on grids δ_ℓ this is the finite form of the diagonal (Cauchy) extraction.
  Lean 4 core, hand proofs, no axioms.
-/
import ns.PigeonMany

namespace NestExtract
open Pigeon PigeonMany

def filt (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: l => cond (p x) (x :: filt p l) (filt p l)

theorem mem_filt (p : Nat → Bool) (x : Nat) : ∀ l : List Nat, x ∈ filt p l → x ∈ l ∧ p x = true
  | [], h => nomatch h
  | y :: l, h => by
    cases e : p y with
    | true =>
      have h' : x ∈ y :: filt p l := by
        have : filt p (y :: l) = y :: filt p l := by show cond (p y) _ _ = _; rw [e]; rfl
        rw [this] at h; exact h
      cases h' with
      | head => exact ⟨List.Mem.head l, e⟩
      | tail _ h2 => exact ⟨List.Mem.tail y (mem_filt p x l h2).1, (mem_filt p x l h2).2⟩
    | false =>
      have h' : x ∈ filt p l := by
        have : filt p (y :: l) = filt p l := by show cond (p y) _ _ = _; rw [e]; rfl
        rw [this] at h; exact h
      exact ⟨List.Mem.tail y (mem_filt p x l h').1, (mem_filt p x l h').2⟩

theorem cnt_map (b : Nat → Nat) (v : Nat) : ∀ l : List Nat,
    cnt v (l.map b) = (filt (fun i => Nat.beq v (b i)) l).length
  | [] => rfl
  | y :: l => by
    show cond (Nat.beq v (b y)) 1 0 + cnt v (l.map b) = (cond (Nat.beq v (b y)) (y :: filt _ l) (filt _ l)).length
    rw [cnt_map b v l]
    cases Nat.beq v (b y) with
    | true => show 1 + _ = _ + 1; exact Nat.add_comm _ _
    | false => exact Nat.zero_add _

theorem allLt_map (N : Nat) (b : Nat → Nat) : ∀ l : List Nat, (∀ i, i ∈ l → b i < N) → allLt N (l.map b)
  | [], _ => True.intro
  | y :: l, h => ⟨h y (List.Mem.head l), allLt_map N b l (fun i hi => h i (List.Mem.tail y hi))⟩

theorem len_map (f : Nat → Nat) : ∀ l : List Nat, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_map f l)

theorem lt_cases {l d : Nat} (h : l < d + 1) : l < d ∨ l = d := by
  cases Nat.lt_or_ge l d with
  | inl hl => exact Or.inl hl
  | inr hg => exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ h) hg)

/-- **Nested extraction.** -/
theorem extract (N m : Nat) (b : Nat → Nat → Nat) : ∀ (d : Nat) (S : List Nat),
    (∀ l i, i ∈ S → b l i < N) → m * N ^ d + 1 ≤ S.length →
    ∃ S' : List Nat, (∀ i, i ∈ S' → i ∈ S) ∧ m + 1 ≤ S'.length ∧
      ∀ i j, i ∈ S' → j ∈ S' → ∀ l, l < d → b l i = b l j
  | 0, S, _, hl => ⟨S, fun _ h => h, by
      have e : m * N ^ 0 = m := by show m * 0 + m = m; rw [Nat.mul_zero, Nat.zero_add]
      rw [e] at hl; exact hl,
      fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | d + 1, S, hb, hl => by
    have hl' : m * N ^ d * N + 1 ≤ S.length := by
      have e : m * N ^ (d + 1) = m * N ^ d * N := by show m * (N ^ d * N) = m * N ^ d * N; lib_nat
      rw [← e]; exact hl
    cases pigeon_many (m * N ^ d) N (S.map (b d)) (by rw [len_map]; exact hl')
        (allLt_map N (b d) S (fun i hi => hb d i hi)) with
    | intro v hv =>
      rw [cnt_map] at hv
      let S1 := filt (fun i => Nat.beq v (b d i)) S
      have hS1 : ∀ i, i ∈ S1 → i ∈ S ∧ Nat.beq v (b d i) = true := fun i hi => mem_filt _ i S hi
      cases extract N m b d S1 (fun l i hi => hb l i (hS1 i hi).1) hv.2 with
      | intro S' hS' =>
        refine ⟨S', fun i hi => (hS1 i (hS'.1 i hi)).1, hS'.2.1, ?_⟩
        intro i j hi hj l hl2
        cases lt_cases hl2 with
        | inl hlt => exact hS'.2.2 i j hi hj l hlt
        | inr heq =>
          rw [heq]
          have ei := beq_eq _ _ (hS1 i (hS'.1 i hi)).2
          have ej := beq_eq _ _ (hS1 j (hS'.1 j hj)).2
          rw [← ei, ← ej]

end NestExtract

#print axioms NestExtract.mem_filt
#print axioms NestExtract.cnt_map
#print axioms NestExtract.extract
