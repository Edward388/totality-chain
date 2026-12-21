/-
  lib/CompanionChar.lean — T46 shared library, cycle 371 (G41): characteristic polynomial of the companion matrix.

    xc c n x       xI − C ((n+1)×(n+1)):  diagonal x, subdiagonal −1, c_i added to the last column
    diag_const     all diagonal entries d ⇒ diagProd = d^n
    char_comp      det (xI − C) = x^{n+1} + Σ_{i ≤ n} c_i x^i
  (first-row expansion: the column-0 minor has the same form for c(·+1), the column-n minor is upper-triangular with diagonal −1 (DetUpper.det_upper).)
  Lean 4 core only, no axioms.
-/
import lib.Companion

namespace LibCompanionChar
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R)

/-- xI − C, C = LibCompanion.comp c n. -/
def xc (c : Nat → R) (n : Nat) (x : R) : Nat → Nat → R := fun i j =>
  K.add (K.add (cond (Nat.beq j n) (c i) K.zero) (cond (Nat.beq i j) x K.zero))
    (K.neg (cond (Nat.beq i (j + 1)) K.one K.zero))

theorem diag_const (d : R) : ∀ (n : Nat) (A : Nat → Nat → R), (∀ i, i < n → A i i = d) → diagProd K A n = pw K d n
  | 0, _, _ => rfl
  | n + 1, A, h => by
    show K.mul (A 0 0) (diagProd K (fun i k => A (i + 1) (k + 1)) n) = K.mul (pw K d n) d
    rw [h 0 (Nat.zero_lt_succ n), diag_const d n _ (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]
    exact K.mul_comm _ _

theorem sg_sq (n : Nat) : K.mul (sg K n) (sg K n) = K.one := by
  induction n with
  | zero => show K.mul K.one K.one = K.one; lib_ring
  | succ m ih =>
    show K.mul (K.mul (sg K m) (K.neg K.one)) (K.mul (sg K m) (K.neg K.one)) = K.one
    rw [show K.mul (K.mul (sg K m) (K.neg K.one)) (K.mul (sg K m) (K.neg K.one)) = K.mul (sg K m) (sg K m) by lib_ring, ih]

/-- **det (xI − C) = x^{n+1} + Σ_{i<n+1} c_i x^i.** -/
theorem char_comp : ∀ (n : Nat) (c : Nat → R) (x : R),
    det K (n + 1) (xc K c n x) = K.add (pw K x (n + 1)) (sum (toSemi K) (fun i => K.mul (c i) (pw K x i)) (rng (n + 1)))
  | 0, c, x => by
    show K.add (K.mul (K.mul K.one (K.add (K.add (c 0) x) (K.neg K.zero))) K.one) K.zero
      = K.add (K.mul K.one x) (K.add (K.mul (c 0) K.one) K.zero)
    lib_ring
  | n + 1, c, x => by
    rw [LibDetUpper.det_split0]
    -- column-0 minor
    have h0 : det K (n + 1) (minor (xc K c (n + 1) x) 0) = det K (n + 1) (xc K (fun i => c (i + 1)) n x) :=
      det_ext K (n + 1) _ _ (fun i k _ _ => rfl)
    -- remaining columns: only column n survives
    have hn : det K (n + 1) (minor (xc K c (n + 1) x) (1 + n)) = sg K (n + 1) := by
      rw [show 1 + n = n + 1 by lib_nat]
      rw [LibDetUpper.det_upper K (n + 1) _ (fun i j hji hi => by
        show xc K c (n + 1) x (i + 1) (cond (Nat.blt j (n + 1)) j (j + 1)) = K.zero
        rw [LibDetAlt.blt_true (Nat.lt_trans hji hi)]
        show K.add (K.add (cond (Nat.beq j (n + 1)) (c (i + 1)) K.zero) (cond (Nat.beq (i + 1) j) x K.zero))
          (K.neg (cond (Nat.beq i j) K.one K.zero)) = K.zero
        rw [LibDetAlt.beq_ne (Nat.ne_of_lt (Nat.lt_trans hji hi)),
          LibDetAlt.beq_ne (fun e => by subst e; exact Nat.lt_irrefl _ (Nat.lt_trans hji (Nat.lt_succ_self i))),
          LibDetAlt.beq_ne (fun e => by subst e; exact Nat.lt_irrefl _ hji)]
        show K.add (K.add K.zero K.zero) (K.neg K.zero) = K.zero; lib_ring)]
      apply diag_const K (K.neg K.one) (n + 1)
      intro i hi
      show xc K c (n + 1) x (i + 1) (cond (Nat.blt i (n + 1)) i (i + 1)) = K.neg K.one
      rw [LibDetAlt.blt_true hi]
      show K.add (K.add (cond (Nat.beq i (n + 1)) (c (i + 1)) K.zero) (cond (Nat.beq (i + 1) i) x K.zero))
          (K.neg (cond (Nat.beq i i) K.one K.zero)) = K.neg K.one
      rw [LibDetAlt.beq_ne (Nat.ne_of_lt hi), LibDetAlt.beq_ne (Nat.succ_ne_self i), LibMod.beq_self]
      show K.add (K.add K.zero K.zero) (K.neg K.one) = K.neg K.one; lib_ring
    have hrest : sum (toSemi K) (fun i => K.mul (K.mul (sg K (1 + i)) (xc K c (n + 1) x 0 (1 + i)))
        (det K (n + 1) (minor (xc K c (n + 1) x) (1 + i)))) (rng (n + 1)) = c 0 := by
      rw [sum_ext_mem (toSemi K) _ (fun i => K.mul (indK (toSemi K) (decide (i = n)))
          (K.mul (K.mul (sg K (1 + i)) (xc K c (n + 1) x 0 (1 + i))) (det K (n + 1) (minor (xc K c (n + 1) x) (1 + i)))))
          (rng (n + 1)) (fun i hi => by
        cases Nat.decEq i n with
        | isTrue e => rw [e, decide_eq_true rfl]; show _ = K.mul K.one _; lib_ring
        | isFalse e =>
          have hz : xc K c (n + 1) x 0 (1 + i) = K.zero := by
            rw [show 1 + i = i + 1 by lib_nat]
            show K.add (K.add (cond (Nat.beq i n) (c 0) K.zero) (cond (Nat.beq 0 (i + 1)) x K.zero))
              (K.neg (cond (Nat.beq 0 (i + 1 + 1)) K.one K.zero)) = K.zero
            rw [LibDetAlt.beq_ne e]
            show K.add (K.add K.zero K.zero) (K.neg K.zero) = K.zero; lib_ring
          rw [hz, decide_eq_false e]; show _ = K.mul K.zero _; lib_ring)]
      rw [LibDetKernel.pick_rng K (n + 1) n (Nat.lt_succ_self n), hn]
      have ha : xc K c (n + 1) x 0 (1 + n) = c 0 := by
        rw [show 1 + n = n + 1 by lib_nat]
        show K.add (K.add (cond (Nat.beq n n) (c 0) K.zero) (cond (Nat.beq 0 (n + 1)) x K.zero))
          (K.neg (cond (Nat.beq 0 (n + 1 + 1)) K.one K.zero)) = c 0
        rw [LibMod.beq_self]
        show K.add (K.add (c 0) K.zero) (K.neg K.zero) = c 0; lib_ring
      rw [ha, show 1 + n = n + 1 by lib_nat]
      rw [show K.mul (K.mul (sg K (n + 1)) (c 0)) (sg K (n + 1)) = K.mul (c 0) (K.mul (sg K (n + 1)) (sg K (n + 1))) by lib_ring,
        sg_sq]; lib_ring
    have hx : xc K c (n + 1) x 0 0 = x := by
      show K.add (K.add (cond (Nat.beq 0 (n + 1)) (c 0) K.zero) (cond (Nat.beq 0 0) x K.zero))
        (K.neg (cond (Nat.beq 0 (0 + 1)) K.one K.zero)) = x
      show K.add (K.add K.zero x) (K.neg K.zero) = x; lib_ring
    rw [hx, h0, hrest, char_comp n (fun i => c (i + 1)) x, LibDetKernel.sum_split0 K (n + 1)]
    have hS : sum (toSemi K) (fun k => K.mul (c (k + 1)) (pw K x (k + 1))) (rng (n + 1))
        = K.mul x (sum (toSemi K) (fun i => K.mul (c (i + 1)) (pw K x i)) (rng (n + 1))) := by
      refine Eq.trans ?_ (mul_sum (toSemi K) x (fun i => K.mul (c (i + 1)) (pw K x i)) (rng (n + 1))).symm
      exact sum_ext (toSemi K) _ _ (fun k => by show K.mul (c (k + 1)) (K.mul (pw K x k) x) = K.mul x (K.mul (c (k + 1)) (pw K x k)); lib_ring) _
    rw [hS]
    generalize sum (toSemi K) (fun i => K.mul (c (i + 1)) (pw K x i)) (rng (n + 1)) = S
    show K.add (K.mul x (K.add (pw K x (n + 1)) S)) (c 0) = K.add (K.mul (pw K x (n + 1)) x) (K.add (K.mul (c 0) K.one) (K.mul x S))
    lib_ring

end LibCompanionChar

#print axioms LibCompanionChar.diag_const
#print axioms LibCompanionChar.sg_sq
#print axioms LibCompanionChar.char_comp
