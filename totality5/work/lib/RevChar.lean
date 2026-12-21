/-
  lib/RevChar.lean — T46 shared library, cycle 438 (G102): reversed characteristic polynomial det(I − xC).

  C = LibCompanion.comp c n, any commutative ring:
    im c n x        I − xC  (diagonal 1, subdiagonal −x, x c_i added to the last column)
    rv c n x        1 + c_n x + c_{n−1} x² + … + c_0 x^{n+1}   (rv c 0 = 1 + c_0 x, rv c (n+1) = rv (c∘succ) n + c_0 x^{n+2})
    sg_negpow       (−1)^k (−x)^k = x^k
    det_rev         det(I − xC) = rv c n x
    rv_char         xy = 1 ⇒ y^{n+1} rv c n x = y^{n+1} + Σ_{i≤n} c_i y^i      (= p(y): reversed polynomial)
  (local L-factor det(1 − A X): same first-row expansion as CompanionChar.)
  Lean 4 core only, no axioms.
-/
import lib.EulerFactor2

namespace LibRevChar
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanionChar

variable {R : Type} (K : CRing R)

def im (c : Nat → R) (n : Nat) (x : R) : Nat → Nat → R := fun i j =>
  K.add (K.add (cond (Nat.beq j n) (K.mul x (c i)) K.zero) (cond (Nat.beq i j) K.one K.zero))
    (K.neg (cond (Nat.beq i (j + 1)) x K.zero))

def rv (x : R) : (Nat → R) → Nat → R
  | c, 0 => K.add K.one (K.mul (c 0) x)
  | c, n + 1 => K.add (rv x (fun i => c (i + 1)) n) (K.mul (c 0) (pw K x (n + 2)))

theorem sg_negpow (x : R) : ∀ k, K.mul (sg K k) (pw K (K.neg x) k) = pw K x k
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | k + 1 => by
    show K.mul (K.mul (sg K k) (K.neg K.one)) (K.mul (pw K (K.neg x) k) (K.neg x)) = K.mul (pw K x k) x
    rw [← sg_negpow x k]; lib_ring

/-- **det(I − xC) = 1 + c_n x + … + c_0 x^{n+1}.** -/
theorem det_rev : ∀ (n : Nat) (c : Nat → R) (x : R), det K (n + 1) (im K c n x) = rv K x c n
  | 0, c, x => by
    show K.add (K.mul (K.mul K.one (K.add (K.add (K.mul x (c 0)) K.one) (K.neg K.zero))) K.one) K.zero
      = K.add K.one (K.mul (c 0) x)
    lib_ring
  | n + 1, c, x => by
    rw [LibDetUpper.det_split0]
    have h0 : det K (n + 1) (minor (im K c (n + 1) x) 0) = det K (n + 1) (im K (fun i => c (i + 1)) n x) :=
      det_ext K (n + 1) _ _ (fun i k _ _ => rfl)
    have hn : det K (n + 1) (minor (im K c (n + 1) x) (1 + n)) = pw K (K.neg x) (n + 1) := by
      rw [show 1 + n = n + 1 by lib_nat]
      rw [LibDetUpper.det_upper K (n + 1) _ (fun i j hji hi => by
        show im K c (n + 1) x (i + 1) (cond (Nat.blt j (n + 1)) j (j + 1)) = K.zero
        rw [LibDetAlt.blt_true (Nat.lt_trans hji hi)]
        show K.add (K.add (cond (Nat.beq j (n + 1)) (K.mul x (c (i + 1))) K.zero) (cond (Nat.beq (i + 1) j) K.one K.zero))
          (K.neg (cond (Nat.beq i j) x K.zero)) = K.zero
        rw [LibDetAlt.beq_ne (Nat.ne_of_lt (Nat.lt_trans hji hi)),
          LibDetAlt.beq_ne (fun e => by subst e; exact Nat.lt_irrefl _ (Nat.lt_trans hji (Nat.lt_succ_self i))),
          LibDetAlt.beq_ne (fun e => by subst e; exact Nat.lt_irrefl _ hji)]
        show K.add (K.add K.zero K.zero) (K.neg K.zero) = K.zero; lib_ring)]
      apply diag_const K (K.neg x) (n + 1)
      intro i hi
      show im K c (n + 1) x (i + 1) (cond (Nat.blt i (n + 1)) i (i + 1)) = K.neg x
      rw [LibDetAlt.blt_true hi]
      show K.add (K.add (cond (Nat.beq i (n + 1)) (K.mul x (c (i + 1))) K.zero) (cond (Nat.beq (i + 1) i) K.one K.zero))
          (K.neg (cond (Nat.beq i i) x K.zero)) = K.neg x
      rw [LibDetAlt.beq_ne (Nat.ne_of_lt hi), LibDetAlt.beq_ne (Nat.succ_ne_self i), LibMod.beq_self]
      show K.add (K.add K.zero K.zero) (K.neg x) = K.neg x; lib_ring
    have hrest : sum (toSemi K) (fun i => K.mul (K.mul (sg K (1 + i)) (im K c (n + 1) x 0 (1 + i)))
        (det K (n + 1) (minor (im K c (n + 1) x) (1 + i)))) (rng (n + 1)) = K.mul (c 0) (pw K x (n + 2)) := by
      rw [sum_ext_mem (toSemi K) _ (fun i => K.mul (indK (toSemi K) (decide (i = n)))
          (K.mul (K.mul (sg K (1 + i)) (im K c (n + 1) x 0 (1 + i))) (det K (n + 1) (minor (im K c (n + 1) x) (1 + i)))))
          (rng (n + 1)) (fun i hi => by
        cases Nat.decEq i n with
        | isTrue e => rw [e, decide_eq_true rfl]; show _ = K.mul K.one _; lib_ring
        | isFalse e =>
          have hz : im K c (n + 1) x 0 (1 + i) = K.zero := by
            rw [show 1 + i = i + 1 by lib_nat]
            show K.add (K.add (cond (Nat.beq i n) (K.mul x (c 0)) K.zero) (cond (Nat.beq 0 (i + 1)) K.one K.zero))
              (K.neg (cond (Nat.beq 0 (i + 1 + 1)) x K.zero)) = K.zero
            rw [LibDetAlt.beq_ne e]
            show K.add (K.add K.zero K.zero) (K.neg K.zero) = K.zero; lib_ring
          rw [hz, decide_eq_false e]; show _ = K.mul K.zero _; lib_ring)]
      rw [LibDetKernel.pick_rng K (n + 1) n (Nat.lt_succ_self n), hn]
      have ha : im K c (n + 1) x 0 (1 + n) = K.mul x (c 0) := by
        rw [show 1 + n = n + 1 by lib_nat]
        show K.add (K.add (cond (Nat.beq n n) (K.mul x (c 0)) K.zero) (cond (Nat.beq 0 (n + 1)) K.one K.zero))
          (K.neg (cond (Nat.beq 0 (n + 1 + 1)) x K.zero)) = _
        rw [LibMod.beq_self]
        show K.add (K.add (K.mul x (c 0)) K.zero) (K.neg K.zero) = _; lib_ring
      rw [ha, show 1 + n = n + 1 by lib_nat]
      rw [show K.mul (K.mul (sg K (n + 1)) (K.mul x (c 0))) (pw K (K.neg x) (n + 1))
          = K.mul (K.mul x (c 0)) (K.mul (sg K (n + 1)) (pw K (K.neg x) (n + 1))) by lib_ring, sg_negpow]
      show _ = K.mul (c 0) (K.mul (pw K x (n + 1)) x); lib_ring
    have hx : im K c (n + 1) x 0 0 = K.one := by
      show K.add (K.add (cond (Nat.beq 0 (n + 1)) (K.mul x (c 0)) K.zero) (cond (Nat.beq 0 0) K.one K.zero))
        (K.neg (cond (Nat.beq 0 (0 + 1)) x K.zero)) = K.one
      show K.add (K.add K.zero K.one) (K.neg K.zero) = K.one; lib_ring
    rw [hx, h0, hrest, det_rev n (fun i => c (i + 1)) x]
    show _ = K.add (rv K x (fun i => c (i + 1)) n) (K.mul (c 0) (pw K x (n + 2)))
    lib_ring

/-- **xy = 1 ⇒ y^{n+1} rv(x) = y^{n+1} + Σ c_i y^i.** -/
theorem rv_char (x y : R) (hxy : K.mul x y = K.one) : ∀ (n : Nat) (c : Nat → R),
    K.mul (pw K y (n + 1)) (rv K x c n) = K.add (pw K y (n + 1)) (sum (toSemi K) (fun i => K.mul (c i) (pw K y i)) (rng (n + 1)))
  | 0, c => by
    show K.mul (K.mul K.one y) (K.add K.one (K.mul (c 0) x)) = K.add (K.mul K.one y) (K.add (K.mul (c 0) K.one) K.zero)
    rw [show K.mul (K.mul K.one y) (K.add K.one (K.mul (c 0) x)) = K.add y (K.mul (c 0) (K.mul x y)) by lib_ring, hxy]; lib_ring
  | n + 1, c => by
    show K.mul (K.mul (pw K y (n + 1)) y) (K.add (rv K x (fun i => c (i + 1)) n) (K.mul (c 0) (K.mul (pw K x (n + 1)) x))) = _
    have ih := rv_char x y hxy n (fun i => c (i + 1))
    have hp : K.mul (pw K y (n + 1)) (pw K x (n + 1)) = K.one := by
      rw [← LibCentralBinom2.pw_mul, K.mul_comm, hxy, LibFinFourier.pw_one]
    rw [LibDetKernel.sum_split0 K (n + 1)]
    have hS : sum (toSemi K) (fun k => K.mul (c (k + 1)) (pw K y (k + 1))) (rng (n + 1))
        = K.mul y (sum (toSemi K) (fun i => K.mul (c (i + 1)) (pw K y i)) (rng (n + 1))) := by
      refine Eq.trans ?_ (mul_sum (toSemi K) y (fun i => K.mul (c (i + 1)) (pw K y i)) (rng (n + 1))).symm
      exact sum_ext (toSemi K) _ _ (fun k => by show K.mul (c (k + 1)) (K.mul (pw K y k) y) = K.mul y (K.mul (c (k + 1)) (pw K y k)); lib_ring) _
    rw [hS]
    rw [show K.mul (K.mul (pw K y (n + 1)) y) (K.add (rv K x (fun i => c (i + 1)) n) (K.mul (c 0) (K.mul (pw K x (n + 1)) x)))
        = K.add (K.mul y (K.mul (pw K y (n + 1)) (rv K x (fun i => c (i + 1)) n)))
          (K.mul (c 0) (K.mul (K.mul (pw K y (n + 1)) (pw K x (n + 1))) (K.mul x y))) by lib_ring, ih, hp, hxy]
    generalize sum (toSemi K) (fun i => K.mul (c (i + 1)) (pw K y i)) (rng (n + 1)) = S
    show _ = K.add (K.mul (pw K y (n + 1)) y) (K.add (K.mul (c 0) K.one) (K.mul y S))
    lib_ring

end LibRevChar

#print axioms LibRevChar.sg_negpow
#print axioms LibRevChar.det_rev
#print axioms LibRevChar.rv_char
