/-
  ym/PosSolve — T45, CL1-b3 (Band0, region of BandP, step 47m-11e): a linear system with a definite symmetric matrix has a solution over the field itself.
  The classical path from δ to 0 for the quadratic form of the box is the solution of such a system; no eigenvalues are needed, so it is a path of rational numbers.
    An       definite: q_M(a) = 0 only for a = 0 on the first n indices
    piv      then M_00 is not 0
    low      and the Schur complement of ym/PsdSos is definite too
    solve    **for every b there is x with Σ_k x_k M_jk = b_j for j < n**
    comb     **for a symmetric biadditive form B and vectors E_0, …, E_(n-1): if B is definite on their combinations, then for every b a combination x has
             B(x, E_j) = b_j for j < n**
  A commutative ring in which every number ≠ 0 has an inverse.  Lean 4 core only, no axioms.
-/
import ym.PsdSos

namespace PosSolve

open PsdSos

variable {R : Type} (K : DetChain.CRing R)

theorem sum0 : ∀ (n : Nat) (f : Nat → R), (∀ j, f j = K.zero) → sumN K f n = K.zero
  | 0, _, _ => rfl
  | n + 1, f, h => by
    show K.add (f 0) (sumN K (fun j => f (j + 1)) n) = K.zero
    rw [h 0, sum0 n _ (fun j => h (j + 1))]
    lib_ring

/-- **definite** -/
def An (M : Nat → Nat → R) (n : Nat) : Prop := ∀ a, qf K M n a = K.zero → ∀ i, i < n → a i = K.zero

/-- a first entry -/
def cs (x : R) (b : Nat → R) : Nat → R
  | 0 => x
  | i + 1 => b i

theorem piv (h10 : K.one ≠ K.zero) (M : Nat → Nat → R) (hs : ∀ j k, M j k = M k j) (n : Nat) (h : An K M (n + 1)) : M 0 0 ≠ K.zero := fun e =>
  h10 (h (cs K.one (fun _ => K.zero)) (by
    rw [qf_peel K M hs n]
    have a : crossS K M n (cs K.one (fun _ => K.zero)) = K.zero := sum0 K n _ (fun j => by
      show K.mul K.zero (M 0 (j + 1)) = K.zero
      lib_ring)
    have b : qf K (lowM M) n (fun j => cs K.one (fun _ => K.zero) (j + 1)) = K.zero := sum0 K n _ (fun j => by
      show K.mul K.zero _ = K.zero
      generalize sumN K (fun k => K.mul (cs K.one (fun _ => K.zero) (k + 1)) (lowM M j k)) n = x
      lib_ring)
    rw [a, b, e]
    show K.add (K.add (K.mul (K.mul K.one K.one) K.zero) (K.mul (K.add K.zero K.zero) K.one)) K.zero = K.zero
    lib_ring) 0 (Nat.succ_pos n))

/-- the Schur complement -/
theorem low (M : Nat → Nat → R) (hs : ∀ j k, M j k = M k j) (im : R) (hmi : K.mul (M 0 0) im = K.one) (n : Nat) (h : An K M (n + 1)) : An K (schur K M im) n := fun b hb i hi => by
  have q := h (cs (K.neg (K.mul im (crossB K M n b))) b) (by
    rw [qf_schur K M hs im hmi n]
    have e : crossS K M n (cs (K.neg (K.mul im (crossB K M n b))) b) = crossB K M n b := rfl
    rw [e]
    show K.add (K.mul (M 0 0) (K.mul (K.add (K.neg (K.mul im (crossB K M n b))) (K.mul im (crossB K M n b))) (K.add (K.neg (K.mul im (crossB K M n b))) (K.mul im (crossB K M n b))))) (qf K (schur K M im) n b) = K.zero
    rw [hb]
    generalize crossB K M n b = x
    generalize M 0 0 = y
    lib_ring) (i + 1) (Nat.succ_lt_succ hi)
  exact q

theorem sch_sy (M : Nat → Nat → R) (hs : ∀ j k, M j k = M k j) (im : R) (j k : Nat) : schur K M im j k = schur K M im k j := by
  unfold schur
  rw [hs (j + 1) (k + 1), K.mul_comm (M 0 (j + 1))]

/-- **the solution** -/
theorem solve (h10 : K.one ≠ K.zero) (inv : ∀ a : R, a ≠ K.zero → ∃ c, K.mul a c = K.one) :
    ∀ n (M : Nat → Nat → R), (∀ j k, M j k = M k j) → An K M n → ∀ b : Nat → R, ∃ x : Nat → R, ∀ j, j < n → sumN K (fun k => K.mul (x k) (M j k)) n = b j
  | 0, _, _, _, _ => ⟨fun _ => K.zero, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, M, hs, h, b => by
    obtain ⟨im, hmi⟩ := inv (M 0 0) (piv K h10 M hs n h)
    obtain ⟨x, hx⟩ := solve h10 inv n (schur K M im) (sch_sy K M hs im) (low K M hs im hmi n h) (fun j => K.add (b (j + 1)) (K.neg (K.mul (K.mul (M 0 (j + 1)) im) (b 0))))
    refine ⟨cs (K.mul im (K.add (b 0) (K.neg (crossB K M n x)))) x, fun j hj => ?_⟩
    cases j with
    | zero =>
      show K.add (K.mul (K.mul im (K.add (b 0) (K.neg (crossB K M n x)))) (M 0 0)) (crossB K M n x) = b 0
      generalize crossB K M n x = c
      refine Eq.trans (b := K.add (K.mul (K.mul (M 0 0) im) (K.add (b 0) (K.neg c))) c) (by lib_ring) ?_
      rw [hmi]
      lib_ring
    | succ j =>
      have q := hx j (Nat.lt_of_succ_lt_succ hj)
      have e : sumN K (fun k => K.mul (x k) (schur K M im j k)) n = K.add (sumN K (fun k => K.mul (x k) (M (j + 1) (k + 1))) n) (K.mul (K.neg (K.mul (M 0 (j + 1)) im)) (crossB K M n x)) := by
        unfold crossB
        rw [← sumN_mul, ← sumN_add]
        refine sumN_congr K n _ _ (fun k => ?_)
        unfold schur
        generalize M (j + 1) (k + 1) = x1
        generalize M 0 (j + 1) = x2
        generalize M 0 (k + 1) = x3
        lib_ring
      rw [e] at q
      show K.add (K.mul (K.mul im (K.add (b 0) (K.neg (crossB K M n x)))) (M (j + 1) 0)) (sumN K (fun k => K.mul (x k) (M (j + 1) (k + 1))) n) = b (j + 1)
      rw [hs (j + 1) 0]
      generalize sumN K (fun k => K.mul (x k) (M (j + 1) (k + 1))) n = s at q ⊢
      generalize crossB K M n x = c at q ⊢
      have q' : s = K.add (K.add (b (j + 1)) (K.neg (K.mul (K.mul (M 0 (j + 1)) im) (b 0)))) (K.mul (K.mul (M 0 (j + 1)) im) c) := by
        rw [← q]
        lib_ring
      rw [q']
      lib_ring

section
variable {X : Type} (ad : X → X → X) (sc : R → X → X) (ze : X) (B : X → X → R) (sy : ∀ x y, B x y = B y x) (al : ∀ x y z, B (ad x y) z = K.add (B x z) (B y z))
  (sl : ∀ c x z, B (sc c x) z = K.mul c (B x z)) (zl : ∀ z, B ze z = K.zero)

/-- a combination of the first n vectors -/
def cb (a : Nat → R) (E : Nat → X) : Nat → X
  | 0 => ze
  | n + 1 => ad (cb a E n) (sc (a n) (E n))

/-- the sum from the other end -/
theorem sum_s : ∀ (n : Nat) (f : Nat → R), sumN K f (n + 1) = K.add (sumN K f n) (f n)
  | 0, f => by
    show K.add (f 0) K.zero = K.add K.zero (f 0)
    lib_ring
  | n + 1, f => by
    show K.add (f 0) (sumN K (fun j => f (j + 1)) (n + 1)) = K.add (K.add (f 0) (sumN K (fun j => f (j + 1)) n)) (f (n + 1))
    rw [sum_s n (fun j => f (j + 1))]
    generalize sumN K (fun j => f (j + 1)) n = s
    lib_ring

include al sl zl in
theorem cb_l (a : Nat → R) (E : Nat → X) (z : X) : ∀ n, B (cb ad sc ze a E n) z = sumN K (fun k => K.mul (a k) (B (E k) z)) n
  | 0 => zl z
  | n + 1 => by
    show B (ad (cb ad sc ze a E n) (sc (a n) (E n))) z = _
    rw [al, sl, cb_l a E z n, sum_s]

include sy al sl zl in
/-- **the solution as a combination of vectors** -/
theorem comb (h10 : K.one ≠ K.zero) (inv : ∀ a : R, a ≠ K.zero → ∃ c, K.mul a c = K.one) (E : Nat → X) (n : Nat)
    (h : ∀ a, B (cb ad sc ze a E n) (cb ad sc ze a E n) = K.zero → ∀ i, i < n → a i = K.zero) (b : Nat → R) : ∃ a, ∀ j, j < n → B (cb ad sc ze a E n) (E j) = b j := by
  obtain ⟨x, hx⟩ := solve K h10 inv n (fun j k => B (E k) (E j)) (fun j k => sy _ _) (fun a e => h a (by
    refine Eq.trans ?_ e
    rw [cb_l K ad sc ze B al sl zl a E _ n]
    refine sumN_congr K n _ _ (fun j => congrArg (K.mul (a j)) ?_)
    rw [sy, cb_l K ad sc ze B al sl zl a E _ n])) b
  refine ⟨x, fun j hj => ?_⟩
  rw [cb_l K ad sc ze B al sl zl x E _ n]
  exact hx j hj
end

end PosSolve
#print axioms PosSolve.sum0
#print axioms PosSolve.piv
#print axioms PosSolve.low
#print axioms PosSolve.sch_sy
#print axioms PosSolve.solve
#print axioms PosSolve.sum_s
#print axioms PosSolve.cb_l
#print axioms PosSolve.comb
