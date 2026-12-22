import lib.acc.AccSpanLe
/-
  lib/acc/AccSpanW.lean — T46 shared library, P vs NP cell 5' (round 442, Smolensky lemma part 6: weighted spanning).
  Only the selected functions count: if every function on K points is mod 3 a combination of the functions b_m with
  bm m = true (m < M), then K is at most the number of selected indices (span_w). The selected indices are listed by
  gl (gl_len), sums over the selection become list sums (gsum_gl) and index sums (lsumL_idx, gsum_shift), and
  LibAccSpanLe.span_le finishes.
    gl_len, gsum_shift, gsum_gl, lsumL_idx, span_w   (nth: list access without core getD)
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSpanW
open LibMod
open LibAccDep2Sep (gsum)

def gl (bm : Nat → Bool) : Nat → List Nat
  | 0 => []
  | M + 1 => cond (bm M) (M :: gl bm M) (gl bm M)

def nth : List Nat → Nat → Nat
  | [] => fun _ => 0
  | a :: L => fun j => match j with
    | 0 => a
    | j + 1 => nth L j

def lsumL (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: L => f a + lsumL f L

theorem gl_len (bm : Nat → Bool) : ∀ M, (gl bm M).length = gsum (fun m => cond (bm m) 1 0) M
  | 0 => rfl
  | M + 1 => by
    show (cond (bm M) (M :: gl bm M) (gl bm M)).length = gsum (fun m => cond (bm m) 1 0) M + cond (bm M) 1 0
    cases bm M with
    | true =>
      show (gl bm M).length + 1 = _
      rw [gl_len bm M]
      rfl
    | false =>
      show (gl bm M).length = _ + 0
      rw [gl_len bm M]
      rfl

theorem gsum_shift (g : Nat → Nat) : ∀ n, gsum g (n + 1) = g 0 + gsum (fun j => g (j + 1)) n
  | 0 => by
    show 0 + g 0 = g 0 + 0
    rw [Nat.zero_add, Nat.add_zero]
  | n + 1 => by
    show gsum g (n + 1) + g (n + 1) = g 0 + (gsum (fun j => g (j + 1)) n + g (n + 1))
    rw [gsum_shift g n, Nat.add_assoc]

theorem gsum_gl (bm : Nat → Bool) (f : Nat → Nat) : ∀ M,
    gsum (fun m => cond (bm m) (f m) 0) M = lsumL f (gl bm M)
  | 0 => rfl
  | M + 1 => by
    show gsum (fun m => cond (bm m) (f m) 0) M + cond (bm M) (f M) 0 = lsumL f (cond (bm M) (M :: gl bm M) (gl bm M))
    rw [gsum_gl bm f M]
    cases bm M with
    | true =>
      show lsumL f (gl bm M) + f M = f M + lsumL f (gl bm M)
      exact Nat.add_comm _ _
    | false => rfl

theorem lsumL_idx (f : Nat → Nat) : ∀ L : List Nat, lsumL f L = gsum (fun j => f (nth L j)) L.length
  | [] => rfl
  | a :: L => by
    show f a + lsumL f L = gsum (fun j => f (nth (a :: L) j)) (L.length + 1)
    rw [gsum_shift, lsumL_idx f L]
    rfl

/-- **Weighted spanning count: only the selected functions count.** -/
theorem span_w (K M : Nat) (bm : Nat → Bool) (b : Nat → Nat → Nat)
    (h : ∀ g : Nat → Nat, ∃ c : Nat → Nat, ∀ k, k < K →
      md 3 (g k) = md 3 (gsum (fun m => cond (bm m) (c m * b m k) 0) M)) :
    K ≤ gsum (fun m => cond (bm m) 1 0) M := by
  rw [← gl_len bm M]
  apply LibAccSpanLe.span_le K (gl bm M).length (fun j k => b (nth (gl bm M) j) k)
  intro g
  match h g with
  | ⟨c, hc⟩ =>
    refine ⟨fun j => c (nth (gl bm M) j), fun k hk => ?_⟩
    have e := gsum_gl bm (fun m => c m * b m k) M
    have e2 := lsumL_idx (fun m => c m * b m k) (gl bm M)
    exact (hc k hk).trans (congrArg (md 3) (e.trans e2))

end LibAccSpanW

#print axioms LibAccSpanW.gl_len
#print axioms LibAccSpanW.gsum_shift
#print axioms LibAccSpanW.gsum_gl
#print axioms LibAccSpanW.lsumL_idx
#print axioms LibAccSpanW.span_w
