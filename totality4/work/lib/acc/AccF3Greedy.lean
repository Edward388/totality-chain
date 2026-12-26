/-
  lib/acc/AccF3Greedy.lean — T46 shared library, P vs NP cell 5' (round 1265, ladder J2 part 2: greedy basis mod 3).
  gb v m N: scan v 0, ..., v (N-1) and keep each vector not in the span of those kept (spanB). gb_indep: the kept
  vectors are independent mod 3 (indep_step); gb_le: at most m of them; gb_cover: every v j is kept or in the span
  of the kept ones; gb_mono: kept indices are below N and strictly increasing.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF3Span
namespace LibAccF3Greedy
open LibMod (md md_add md_mul_l md_mul_r md_lt md_md)
open LibAccCoverB (sumN)
open LibAccF3Span (lc spanB coef coef_spec coef_lt span_false Indep indep_le three_pos lc_congr md3_sum)
open LibAccTernPar (sum_congr)

/-- Extend the basis map b by j at position r. -/
def ext (b : Nat → Nat) (r j : Nat) (p : Nat) : Nat := cond (Nat.beq p r) j (b p)

/-- Greedy basis of v 0, ..., v (N-1) mod 3 on m coordinates: (size, basis map). -/
def gb (v : Nat → Nat → Nat) (m : Nat) : Nat → Nat × (Nat → Nat)
  | 0 => (0, fun _ => 0)
  | N + 1 => cond (spanB v (gb v m N).2 (gb v m N).1 m (v N)) (gb v m N) ((gb v m N).1 + 1, ext (gb v m N).2 (gb v m N).1 N)

theorem sum_mul_l (c : Nat) (f : Nat → Nat) : ∀ n : Nat, c * sumN f n = sumN (fun i => c * f i) n
  | 0 => Nat.mul_zero c
  | n + 1 => by
    show c * (sumN f n + f n) = sumN (fun i => c * f i) n + c * f n
    rw [← sum_mul_l c f n]; lib_nat

theorem lc_ext (v : Nat → Nat → Nat) (b : Nat → Nat) (r j : Nat) (a : Nat → Nat) (t : Nat) :
    lc v (ext b r j) (r + 1) a t = lc v b r a t + a r * v j t := by
  show sumN (fun p => a p * v (ext b r j p) t) r + a r * v (ext b r j r) t = sumN (fun p => a p * v (b p) t) r + a r * v j t
  have e1 : ext b r j r = j := by unfold ext; rw [LibMod.beq_self]; rfl
  rw [e1, sum_congr _ _ r (fun p hp => by
    show a p * v (cond (Nat.beq p r) j (b p)) t = a p * v (b p) t
    rw [LibAccTypeWiresN.beq_ne (Nat.ne_of_lt hp)]; rfl)]

theorem tbl : ∀ L, L < 3 → ∀ V, V < 3 → ∀ x, x < 3 → x ≠ 0 → (L + x * V) % 3 = 0 → V = (2 * x * L) % 3 := by
  decide

theorem lt3_zero (x : Nat) (h : x < 3) (h0 : md 3 x = 0) : x = 0 := by
  rw [LibMod.md_of_lt three_pos h] at h0; exact h0

/-- **indep_step.** If w is not in the span of an independent family, adding w keeps it independent. -/
theorem indep_step (v : Nat → Nat → Nat) (b : Nat → Nat) (r m j : Nat) (hi : Indep v b r m)
    (hs : spanB v b r m (v j) = false) : Indep v (ext b r j) (r + 1) m := by
  intro a ha hz
  have ar3 : a r < 3 := ha r (Nat.lt_succ_self r)
  have hz' : ∀ t, t < m → md 3 (lc v b r a t + a r * v j t) = 0 := fun t ht => by rw [← lc_ext]; exact hz t ht
  cases Nat.decEq (a r) 0 with
  | isTrue h0 =>
    have hb : ∀ t, t < m → md 3 (lc v b r a t) = 0 := fun t ht => by
      have := hz' t ht; rw [h0, Nat.zero_mul, Nat.add_zero] at this; exact this
    have hpa := hi a (fun p hp => ha p (Nat.lt_succ_of_lt hp)) hb
    intro p hp
    cases Nat.lt_or_ge p r with
    | inl l => exact hpa p l
    | inr g => rw [Nat.le_antisymm (Nat.le_of_lt_succ hp) g]; exact h0
  | isFalse h0 =>
    exfalso
    refine span_false v b r m (v j) hs (fun p => 2 * a r * a p) (fun t ht => ?_)
    have h1 := hz' t ht
    rw [LibMod.md_add three_pos, ← LibMod.md_mul_r three_pos] at h1
    have h1' : md 3 (md 3 (lc v b r a t) + a r * md 3 (v j t)) = 0 := by
      rw [LibMod.md_add three_pos, LibMod.md_md three_pos]; exact h1
    have e := tbl (md 3 (lc v b r a t)) (md_lt three_pos _) (md 3 (v j t)) (md_lt three_pos _) (a r) ar3 h0
      (by rw [LibNatMod.mod_eq_md three_pos]; exact h1')
    have e2 : md 3 (lc v b r (fun p => 2 * a r * a p) t) = md 3 (2 * a r * lc v b r a t) := by
      unfold lc; rw [sum_mul_l]
      exact congrArg (md 3) (sum_congr _ _ r (fun p _ => by show 2 * a r * a p * v (b p) t = 2 * a r * (a p * v (b p) t); lib_nat))
    rw [e2, ← LibMod.md_mul_r three_pos, ← LibNatMod.mod_eq_md three_pos, ← e]

theorem ext_lt (b : Nat → Nat) (r j : Nat) (p : Nat) (hp : p < r) : ext b r j p = b p := by
  unfold ext; rw [LibAccTypeWiresN.beq_ne (Nat.ne_of_lt hp)]; rfl

theorem gb_indep (v : Nat → Nat → Nat) (m : Nat) : ∀ N : Nat, Indep v (gb v m N).2 (gb v m N).1 m
  | 0 => fun _ _ _ p hp => absurd hp (Nat.not_lt_zero p)
  | N + 1 => by
    show Indep v (cond (spanB v (gb v m N).2 (gb v m N).1 m (v N)) (gb v m N) _).2
      (cond (spanB v (gb v m N).2 (gb v m N).1 m (v N)) (gb v m N) _).1 m
    cases hs : spanB v (gb v m N).2 (gb v m N).1 m (v N)
    · exact indep_step v _ _ m N (gb_indep v m N) hs
    · exact gb_indep v m N

theorem gb_le (v : Nat → Nat → Nat) (m N : Nat) : (gb v m N).1 ≤ m := indep_le v _ _ m (gb_indep v m N)

/-- Index j is one of b 0, ..., b (r-1). -/
def inB (b : Nat → Nat) (r j : Nat) : Bool := LibAccOddCore.anyN (fun p => Nat.beq (b p) j) r

theorem inB_ext (b : Nat → Nat) (r j i : Nat) (h : inB b r i = true) : inB (ext b r j) (r + 1) i = true := by
  obtain ⟨p, hp, e⟩ := LibAccOddCore.anyN_true _ r h
  show (inB (ext b r j) r i || Nat.beq (ext b r j r) i) = true
  have : inB (ext b r j) r i = true := by
    cases hc : inB (ext b r j) r i
    · have := LibAccOddCore.anyN_false _ r hc p hp
      rw [ext_lt b r j p hp, e] at this
      exact Bool.noConfusion this
    · rfl
  rw [this]; rfl

theorem inB_new (b : Nat → Nat) (r j : Nat) : inB (ext b r j) (r + 1) j = true := by
  show (inB (ext b r j) r j || Nat.beq (ext b r j r) j) = true
  have e : ext b r j r = j := by unfold ext; rw [LibMod.beq_self]; rfl
  rw [e, LibMod.beq_self]; cases inB (ext b r j) r j <;> rfl

theorem span_ext (v : Nat → Nat → Nat) (b : Nat → Nat) (r m j : Nat) (w : Nat → Nat) (h : spanB v b r m w = true) :
    spanB v (ext b r j) (r + 1) m w = true := by
  cases hc : spanB v (ext b r j) (r + 1) m w
  · exfalso
    have hs := coef_spec v b r m w h
    refine span_false v (ext b r j) (r + 1) m w hc (fun p => cond (Nat.beq p r) 0 (coef v b r m w p)) (fun t ht => ?_)
    rw [lc_ext]
    rw [LibMod.beq_self]
    show md 3 (lc v b r (fun p => cond (Nat.beq p r) 0 (coef v b r m w p)) t + 0 * v j t) = md 3 (w t)
    rw [Nat.zero_mul, Nat.add_zero, ← hs t ht]
    exact congrArg (md 3) (sum_congr _ _ r (fun p hp => by
      show cond (Nat.beq p r) 0 (coef v b r m w p) * v (b p) t = coef v b r m w p * v (b p) t
      rw [LibAccTypeWiresN.beq_ne (Nat.ne_of_lt hp)]; rfl))
  · rfl

/-- **gb_cover.** Every v j (j < N) is a basis vector or in the span of the greedy basis. -/
theorem gb_cover (v : Nat → Nat → Nat) (m : Nat) : ∀ N j : Nat, j < N →
    inB (gb v m N).2 (gb v m N).1 j = true ∨ spanB v (gb v m N).2 (gb v m N).1 m (v j) = true
  | 0, j, hj => absurd hj (Nat.not_lt_zero j)
  | N + 1, j, hj => by
    show inB (cond (spanB v (gb v m N).2 (gb v m N).1 m (v N)) (gb v m N) _).2 (cond (spanB v (gb v m N).2 (gb v m N).1 m (v N)) (gb v m N) _).1 j = true ∨
      spanB v (cond (spanB v (gb v m N).2 (gb v m N).1 m (v N)) (gb v m N) _).2 (cond (spanB v (gb v m N).2 (gb v m N).1 m (v N)) (gb v m N) _).1 m (v j) = true
    cases hs : spanB v (gb v m N).2 (gb v m N).1 m (v N)
    · cases Nat.lt_or_ge j N with
      | inl l =>
        cases gb_cover v m N j l with
        | inl h => exact Or.inl (inB_ext _ _ N j h)
        | inr h => exact Or.inr (span_ext v _ _ m N _ h)
      | inr g =>
        rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) g]; exact Or.inl (inB_new _ _ N)
    · cases Nat.lt_or_ge j N with
      | inl l => exact gb_cover v m N j l
      | inr g => rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) g]; exact Or.inr hs

/-- **gb_mono.** The greedy basis indices are below N and strictly increasing. -/
theorem gb_mono (v : Nat → Nat → Nat) (m : Nat) : ∀ N : Nat,
    (∀ p, p < (gb v m N).1 → (gb v m N).2 p < N) ∧ (∀ p q, p < q → q < (gb v m N).1 → (gb v m N).2 p < (gb v m N).2 q)
  | 0 => ⟨fun p hp => absurd hp (Nat.not_lt_zero p), fun _ q _ hq => absurd hq (Nat.not_lt_zero q)⟩
  | N + 1 => by
    show (∀ p, p < (cond (spanB v (gb v m N).2 (gb v m N).1 m (v N)) (gb v m N) _).1 → (cond (spanB v (gb v m N).2 (gb v m N).1 m (v N)) (gb v m N) _).2 p < N + 1) ∧
      (∀ p q, p < q → q < (cond (spanB v (gb v m N).2 (gb v m N).1 m (v N)) (gb v m N) _).1 →
        (cond (spanB v (gb v m N).2 (gb v m N).1 m (v N)) (gb v m N) _).2 p < (cond (spanB v (gb v m N).2 (gb v m N).1 m (v N)) (gb v m N) _).2 q)
    have ih := gb_mono v m N
    cases spanB v (gb v m N).2 (gb v m N).1 m (v N)
    · refine ⟨fun p hp => ?_, fun p q hpq hq => ?_⟩
      · show ext (gb v m N).2 (gb v m N).1 N p < N + 1
        cases Nat.lt_or_ge p (gb v m N).1 with
        | inl l => rw [ext_lt _ _ _ p l]; exact Nat.lt_succ_of_lt (ih.1 p l)
        | inr g =>
          rw [Nat.le_antisymm (Nat.le_of_lt_succ hp) g]
          unfold ext; rw [LibMod.beq_self]; exact Nat.lt_succ_self N
      · show ext (gb v m N).2 (gb v m N).1 N p < ext (gb v m N).2 (gb v m N).1 N q
        have hp : p < (gb v m N).1 := Nat.lt_of_lt_of_le hpq (Nat.le_of_lt_succ hq)
        rw [ext_lt _ _ _ p hp]
        cases Nat.lt_or_ge q (gb v m N).1 with
        | inl l => rw [ext_lt _ _ _ q l]; exact ih.2 p q hpq l
        | inr g =>
          rw [Nat.le_antisymm (Nat.le_of_lt_succ hq) g]
          unfold ext; rw [LibMod.beq_self]; exact ih.1 p hp
    · exact ⟨fun p hp => Nat.lt_succ_of_lt (ih.1 p hp), ih.2⟩

end LibAccF3Greedy

#print axioms LibAccF3Greedy.sum_mul_l
#print axioms LibAccF3Greedy.lc_ext
#print axioms LibAccF3Greedy.tbl
#print axioms LibAccF3Greedy.lt3_zero
#print axioms LibAccF3Greedy.indep_step
#print axioms LibAccF3Greedy.ext_lt
#print axioms LibAccF3Greedy.gb_indep
#print axioms LibAccF3Greedy.gb_le
#print axioms LibAccF3Greedy.inB_ext
#print axioms LibAccF3Greedy.inB_new
#print axioms LibAccF3Greedy.span_ext
#print axioms LibAccF3Greedy.gb_cover
#print axioms LibAccF3Greedy.gb_mono
