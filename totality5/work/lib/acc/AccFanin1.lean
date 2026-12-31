/-
  lib/acc/AccFanin1.lean — T46 shared library, P vs NP cell 5' (round 991, W66mix / W66cube base case).
  **Single-input gates cannot separate AND mod 6 on six or more inputs.** If every gate reads one input, the count of
  gates that are on is a sum of per-input contributions f k (y k). With d k = f k false + 5 f k true (the change mod 6
  when input k goes to 0), pigeonhole on the seven prefix sums of d (AccPhpEq.php_eq) gives a run [i, j) with zero
  sum mod 6 (zsum: the run sum plus the prefix to i is the prefix to j), so setting that run to 0 keeps the count mod 6
  (fanin1_notSep; md6_cancel removes a common summand mod 6). This is why the Sep circuits of PNP_MAG 989 need a block
  gate from n = 6 on. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMix3
import lib.acc.AccPhpEq
import lib.acc.AccW66Cube
namespace LibAccFanin1
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum)

/-- Zero positions [i, j). -/
def inZ (i j k : Nat) : Bool := Nat.blt k j && !Nat.blt k i

theorem blt_t {k j : Nat} (h : k < j) : Nat.blt k j = true := Nat.ble_eq_true_of_le h
theorem blt_f {k j : Nat} (h : j ≤ k) : Nat.blt k j = false := by
  cases e : Nat.blt k j
  · rfl
  · exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true e) h) (Nat.not_succ_le_self k)

/-- The zero-range sum: below i nothing, then the prefix sums grow, after j they stop. -/
theorem zsum (d : Nat → Nat) (i j : Nat) (hij : i ≤ j) : ∀ m,
    (m ≤ i → gsum (fun k => cond (inZ i j k) (d k) 0) m = 0) ∧
    (i ≤ m → m ≤ j → gsum (fun k => cond (inZ i j k) (d k) 0) m + gsum d i = gsum d m) ∧
    (j ≤ m → gsum (fun k => cond (inZ i j k) (d k) 0) m + gsum d i = gsum d j)
  | 0 => ⟨fun _ => rfl, fun h0 _ => by
      have e : i = 0 := Nat.le_antisymm h0 (Nat.zero_le i)
      rw [e]; rfl, fun h0 => by
      have e : j = 0 := Nat.le_antisymm h0 (Nat.zero_le j)
      have e2 : i = 0 := Nat.le_antisymm (by rw [← e]; exact hij) (Nat.zero_le i)
      rw [e, e2]; rfl⟩
  | m + 1 => by
    obtain ⟨A, B, C⟩ := zsum d i j hij m
    have step : gsum (fun k => cond (inZ i j k) (d k) 0) (m + 1)
        = gsum (fun k => cond (inZ i j k) (d k) 0) m + cond (inZ i j m) (d m) 0 := rfl
    refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
    · rw [step, A (Nat.le_of_succ_le h)]
      show 0 + cond (Nat.blt m j && !Nat.blt m i) (d m) 0 = 0
      rw [blt_t (Nat.lt_of_succ_le h), Bool.not_true, Bool.and_false]; rfl
    · rw [step]
      show gsum (fun k => cond (inZ i j k) (d k) 0) m + cond (Nat.blt m j && !Nat.blt m i) (d m) 0 + gsum d i
        = gsum d m + d m
      rw [blt_t (Nat.lt_of_succ_le h2)]
      match Nat.lt_or_ge m i with
      | .inl hl =>
        have e : i = m + 1 := Nat.le_antisymm h1 hl
        rw [blt_t hl, A (Nat.le_of_lt hl), e]
        show 0 + 0 + (gsum d m + d m) = gsum d m + d m
        rw [Nat.zero_add]
      | .inr hg =>
        rw [blt_f hg]
        show gsum (fun k => cond (inZ i j k) (d k) 0) m + d m + gsum d i = gsum d m + d m
        rw [Nat.add_right_comm, B hg (Nat.le_of_succ_le h2)]
    · rw [step]
      match Nat.lt_or_ge m j with
      | .inl hl =>
        have e : j = m + 1 := Nat.le_antisymm h hl
        match Nat.lt_or_ge m i with
        | .inl hi =>
          have ei : i = m + 1 := Nat.le_antisymm (by rw [← e]; exact hij) hi
          show gsum (fun k => cond (inZ i j k) (d k) 0) m + cond (Nat.blt m j && !Nat.blt m i) (d m) 0 + gsum d i = gsum d j
          rw [blt_t hi, Bool.not_true, Bool.and_false, A (Nat.le_of_lt hi), e, ei]
          show 0 + 0 + gsum d (m + 1) = gsum d (m + 1)
          rw [Nat.zero_add]
        | .inr hg =>
          show gsum (fun k => cond (inZ i j k) (d k) 0) m + cond (Nat.blt m j && !Nat.blt m i) (d m) 0 + gsum d i = gsum d j
          rw [blt_t hl, blt_f hg]
          have ej : gsum d j = gsum d m + d m := by rw [e]; rfl
          show gsum (fun k => cond (inZ i j k) (d k) 0) m + d m + gsum d i = gsum d j
          rw [ej, Nat.add_right_comm, B hg (Nat.le_of_lt hl)]
      | .inr hg =>
        show gsum (fun k => cond (inZ i j k) (d k) 0) m + cond (Nat.blt m j && !Nat.blt m i) (d m) 0 + gsum d i = gsum d j
        rw [blt_f hg, Bool.false_and]
        show gsum (fun k => cond (inZ i j k) (d k) 0) m + 0 + gsum d i = gsum d j
        rw [Nat.add_zero]; exact C hg

theorem md6_cancel (x y p : Nat) (h : md 6 (x + p) = md 6 (y + p)) : md 6 x = md 6 y := by
  have ex : md 6 x = md 6 (md 6 (x + p) + 5 * p) := by
    rw [LibMod.md_add_l (by decide), show x + p + 5 * p = x + 6 * p by generalize p = q; lib_nat, LibMod.md_add_mul (by decide)]
  have ey : md 6 y = md 6 (md 6 (y + p) + 5 * p) := by
    rw [LibMod.md_add_l (by decide), show y + p + 5 * p = y + 6 * p by generalize p = q; lib_nat, LibMod.md_add_mul (by decide)]
  rw [ex, ey, h]

/-- **Single-input gates cannot separate AND mod 6 on six or more inputs.** If the count of gates that are on is a
    sum of per-input contributions f k (y k) (every gate reads one input), then for n >= 6 some input with a zero has
    the same count mod 6 as the all-ones input: a run [i, j) of inputs set to 0 has a zero-sum change (pigeonhole on
    the seven prefix sums of the changes f k false + 5 f k true). -/
theorem fanin1_notSep (f : Nat → Bool → Nat) (n : Nat) (hn : 6 ≤ n) :
    ∃ y : Nat → Bool, (∃ k, k < n ∧ y k = false) ∧
      md 6 (gsum (fun k => f k (y k)) n) = md 6 (gsum (fun k => f k true) n) := by
  let d : Nat → Nat := fun k => f k false + 5 * f k true
  obtain ⟨i, j, hij, hj6, he⟩ := LibAccPhpEq.php_eq 6 (fun m => md 6 (gsum d m)) (fun m _ => LibMod.md_lt (by decide) _)
  let y : Nat → Bool := fun k => !inZ i j k
  have hjn : j ≤ n := Nat.le_trans hj6 hn
  refine ⟨y, ⟨i, Nat.lt_of_lt_of_le hij hjn, ?_⟩, ?_⟩
  · show (!(Nat.blt i j && !Nat.blt i i)) = false
    rw [blt_t hij, blt_f (Nat.le_refl i)]; rfl
  · -- pointwise: f k (y k) + 6 [k in Z] f k true = f k true + [k in Z] d k
    have pt : ∀ k, f k (y k) + 6 * cond (inZ i j k) (f k true) 0 = f k true + cond (inZ i j k) (d k) 0 := fun k => by
      show f k (!inZ i j k) + 6 * cond (inZ i j k) (f k true) 0 = f k true + cond (inZ i j k) (f k false + 5 * f k true) 0
      cases inZ i j k
      · show f k true + 6 * 0 = f k true + 0; rfl
      · show f k false + 6 * f k true = f k true + (f k false + 5 * f k true)
        generalize f k false = u; generalize f k true = v; lib_nat
    have tot : gsum (fun k => f k (y k)) n + 6 * gsum (fun k => cond (inZ i j k) (f k true) 0) n
        = gsum (fun k => f k true) n + gsum (fun k => cond (inZ i j k) (d k) 0) n := by
      rw [← LibAccW65Sum.gs_mull, ← LibAccW66Cube.gs_add, ← LibAccW66Cube.gs_add]
      exact LibAccW66Cube.gs_eq _ _ n (fun k _ => pt k)
    have zs := (zsum d i j (Nat.le_of_lt hij) n).2.2 hjn
    apply md6_cancel _ _ (gsum d i)
    have s1 := (LibMod.md_add_mul (n := 6) (by decide) (gsum (fun k => f k (y k)) n + gsum d i)
      (gsum (fun k => cond (inZ i j k) (f k true) 0) n)).symm
    have s2 : gsum (fun k => f k (y k)) n + gsum d i + 6 * gsum (fun k => cond (inZ i j k) (f k true) 0) n
        = gsum (fun k => f k true) n + gsum d j := by
      rw [Nat.add_right_comm, tot, Nat.add_assoc, zs]
    have he' : md 6 (gsum d i) = md 6 (gsum d j) := he
    rw [s1, s2, ← LibMod.md_add_r (by decide), ← he', LibMod.md_add_r (by decide)]

end LibAccFanin1

#print axioms LibAccFanin1.inZ
#print axioms LibAccFanin1.blt_t
#print axioms LibAccFanin1.blt_f
#print axioms LibAccFanin1.zsum
#print axioms LibAccFanin1.md6_cancel
#print axioms LibAccFanin1.fanin1_notSep
