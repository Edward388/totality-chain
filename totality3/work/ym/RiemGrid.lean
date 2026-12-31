/-
  ym/RiemGrid — T45, CL1-b3 (Band0, region of BandP, step 47m-15bh): the sum of a weight over a grid does not depend on the step, up to a small error.
  The bounds of the grid sums of ym/GridAve need one Gaussian sum for every link, with a ratio near 1: a constant factor for each link would be a power with the volume.
  The step of the grid is free, so it is taken small.  Neither an integral nor the number π is used: two steps p η and q η are compared directly.
    Li      |w x − w y| ≤ L b if |x − y| ≤ b
    one     p Σ_{i < qN} a_i ≤ q (Σ_{i < pN} b_i + p N e) if a_i ≤ b_i' + e in each block
    cmp     **|p η Σ_{i < qN} w(x + i p η) − q η Σ_{i < pN} w(y + i q η)| ≤ (N p q η) L (s + p q η)** if |x − y| ≤ s
    mv      the sum does not change if the start moves by one step and the weight is 0 at both ends
  N p q η is the length of the interval and p q η the length of one block.  No Gaussian weight is treated here; BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BlockSum
import ym.RadMom
import ym.PickTw
import ym.CellDbl
import ym.GridCon

namespace RiemGrid

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open BlockSum (sN sN_ad bl_le)
open RadMom (ab)

/-- a weight with a bounded slope -/
def Li (w : Q → Q) (L : Q) : Prop := ∀ x y b, ab ratR ratO (ratR.add x (ratR.neg y)) b → ab ratR ratO (ratR.add (w x) (ratR.neg (w y))) (ratR.mul L b)

theorem c0 (n : Nat) : ratO.le ratR.zero (cN ratR n) := SU2CharExp.cN_nn ratR ratO RootLow.o1 n

theorem s_ad (b : Nat → Q) (e : Q) : ∀ n, sN ratR (fun i => ratR.add (b i) e) n = ratR.add (sN ratR b n) (ratR.mul (cN ratR n) e)
  | 0 => by
    show ratR.zero = ratR.add ratR.zero (ratR.mul ratR.zero e)
    lib_ring
  | n + 1 => by
    show ratR.add (sN ratR (fun i => ratR.add (b i) e) n) (ratR.add (b n) e) = ratR.add (ratR.add (sN ratR b n) (b n)) (ratR.mul (ratR.add ratR.one (cN ratR n)) e)
    rw [s_ad b e n]
    generalize sN ratR b n = s
    generalize b n = t
    generalize cN ratR n = c
    lib_ring

/-- one side -/
theorem one (a b : Nat → Q) (e : Q) (p q N : Nat) (h : ∀ j, j < N → ∀ i, i < q → ∀ i', i' < p → ratO.le (a (q * j + i)) (ratR.add (b (p * j + i')) e)) :
    ratO.le (ratR.mul (cN ratR p) (sN ratR a (q * N))) (ratR.mul (cN ratR q) (ratR.add (sN ratR b (p * N)) (ratR.mul (cN ratR (p * N)) e))) := by
  have t := bl_le ratR ratO a (fun i => ratR.add (b i) e) ratR.one p q N (fun j hj i hi i' hi' => by
    rw [ratR.one_mul]
    exact h j hj i hi i' hi')
  rw [ratR.one_mul, s_ad] at t
  exact t

/-- the difference of two numbers in [0, c] -/
theorem dif (u v c : Q) (u0 : ratO.le ratR.zero u) (v0 : ratO.le ratR.zero v) (hu : ratO.le u c) (hv : ratO.le v c) : ab ratR ratO (ratR.add u (ratR.neg v)) c := by
  constructor
  · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hu) v0) ?_
    lib_ring
  · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hv) u0) ?_
    lib_ring

section
variable (w : Q → Q) (L : Q) (hw : Li w L) (η : Q) (h0 : ratO.le ratR.zero η)

/-- the points -/
def pt (x : Q) (p i : Nat) : Q := ratR.add x (ratR.mul (cN ratR i) (ratR.mul (cN ratR p) η))

/-- the length of one block -/
def bk (p q : Nat) : Q := ratR.mul (ratR.mul (cN ratR p) (cN ratR q)) η

include h0 in
theorem in_bk (p q i : Nat) (hi : i < q) : ratO.le ratR.zero (ratR.mul (ratR.mul (cN ratR i) (cN ratR p)) η) ∧ ratO.le (ratR.mul (ratR.mul (cN ratR i) (cN ratR p)) η) (bk η p q) := by
  refine ⟨ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (c0 i) (c0 p)) h0, ?_⟩
  have m := PickTw.cN_mo i q (Nat.le_of_lt hi)
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ m) (c0 p)) h0) ?_
  unfold bk
  generalize cN ratR p = a
  generalize cN ratR q = b
  generalize cN ratR i = c
  lib_ring

include h0 in
/-- two points of the same block -/
theorem near (x y s : Q) (hs : ab ratR ratO (ratR.add x (ratR.neg y)) s) (p q j i i' : Nat) (hi : i < q) (hi' : i' < p) :
    ab ratR ratO (ratR.add (pt η x p (q * j + i)) (ratR.neg (pt η y q (p * j + i')))) (ratR.add s (bk η p q)) := by
  obtain ⟨u0, u1⟩ := in_bk η h0 p q i hi
  obtain ⟨v0, v1⟩ := in_bk η h0 q p i' hi'
  have v2 : ratO.le (ratR.mul (ratR.mul (cN ratR i') (cN ratR q)) η) (bk η p q) := ratO.le_trans _ _ _ v1 (R2aAbs.leq ratR ratO _ _ (by
    unfold bk
    rw [ratR.mul_comm (cN ratR q)]))
  have t := RadMom.ab_add ratR ratO _ _ _ _ hs (dif _ _ _ u0 v0 u1 v2)
  have e : ratR.add (ratR.add x (ratR.neg y)) (ratR.add (ratR.mul (ratR.mul (cN ratR i) (cN ratR p)) η) (ratR.neg (ratR.mul (ratR.mul (cN ratR i') (cN ratR q)) η)))
      = ratR.add (pt η x p (q * j + i)) (ratR.neg (pt η y q (p * j + i'))) := by
    unfold pt
    rw [SU2Char.cN_add, SU2Char.cN_add, SU2CharExp.cN_mul, SU2CharExp.cN_mul]
    generalize cN ratR p = a
    generalize cN ratR q = b
    generalize cN ratR i = c
    generalize cN ratR i' = d
    generalize cN ratR j = f
    lib_ring
  rw [e] at t
  exact t

include hw h0 in
theorem half (x y s : Q) (hs : ab ratR ratO (ratR.add x (ratR.neg y)) s) (p q N : Nat) :
    ratO.le (ratR.mul (cN ratR p) (sN ratR (fun i => w (pt η x p i)) (q * N)))
      (ratR.mul (cN ratR q) (ratR.add (sN ratR (fun i => w (pt η y q i)) (p * N)) (ratR.mul (cN ratR (p * N)) (ratR.mul L (ratR.add s (bk η p q)))))) :=
  one _ _ _ p q N (fun j _ i hi i' hi' => by
    have t := (hw _ _ _ (near η h0 x y s hs p q j i i' hi hi')).1
    show ratO.le (w (pt η x p (q * j + i))) (ratR.add (w (pt η y q (p * j + i'))) (ratR.mul L (ratR.add s (bk η p q))))
    generalize w (pt η x p (q * j + i)) = u at t ⊢
    generalize w (pt η y q (p * j + i')) = v at t ⊢
    refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ t) ?_
    generalize ratR.mul L (ratR.add s (bk η p q)) = c
    lib_ring)

/-- the sum with the step p η, times the step -/
def Rs (x : Q) (p n : Nat) : Q := ratR.mul (ratR.mul (cN ratR p) η) (sN ratR (fun i => w (pt η x p i)) n)

include hw h0 in
theorem up1 (x y s : Q) (hs : ab ratR ratO (ratR.add x (ratR.neg y)) s) (p q N : Nat) :
    ratO.le (ratR.add (Rs w η x p (q * N)) (ratR.neg (Rs w η y q (p * N)))) (ratR.mul (ratR.mul (cN ratR N) (bk η p q)) (ratR.mul L (ratR.add s (bk η p q)))) := by
  have t := ratO.mul_nonneg _ _ h0 (to_sub ratR ratO _ _ (half w L hw η h0 x y s hs p q N))
  refine of_cert ratR ratO _ _ _ t ?_
  unfold Rs
  rw [SU2CharExp.cN_mul ratR p N]
  generalize ratR.mul L (ratR.add s (bk η p q)) = c
  unfold bk
  generalize sN ratR (fun i => w (pt η x p i)) (q * N) = u
  generalize sN ratR (fun i => w (pt η y q i)) (p * N) = v
  generalize cN ratR p = a
  generalize cN ratR q = b
  generalize cN ratR N = n
  lib_ring

include hw h0 in
/-- **two steps** -/
theorem cmp (x y s : Q) (hs : ab ratR ratO (ratR.add x (ratR.neg y)) s) (p q N : Nat) :
    ab ratR ratO (ratR.add (Rs w η x p (q * N)) (ratR.neg (Rs w η y q (p * N)))) (ratR.mul (ratR.mul (cN ratR N) (bk η p q)) (ratR.mul L (ratR.add s (bk η p q)))) := by
  refine ⟨up1 w L hw η h0 x y s hs p q N, ?_⟩
  have hs' : ab ratR ratO (ratR.add y (ratR.neg x)) s := by
    have e : ratR.neg (ratR.add x (ratR.neg y)) = ratR.add y (ratR.neg x) := by lib_ring
    have e' : ratR.neg (ratR.add y (ratR.neg x)) = ratR.add x (ratR.neg y) := by lib_ring
    refine ⟨?_, ?_⟩
    · rw [← e]
      exact hs.2
    · rw [e']
      exact hs.1
  have t := up1 w L hw η h0 y x s hs' q p N
  have b : bk η q p = bk η p q := by
    unfold bk
    rw [ratR.mul_comm (cN ratR q)]
  rw [b] at t
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) t
  generalize Rs w η x p (q * N) = u
  generalize Rs w η y q (p * N) = v
  lib_ring

/-- the start moves by one step -/
theorem st (f : Nat → Q) : ∀ n, ratR.add (sN ratR (fun i => f (i + 1)) n) (f 0) = ratR.add (sN ratR f n) (f n)
  | 0 => rfl
  | n + 1 => by
    show ratR.add (ratR.add (sN ratR (fun i => f (i + 1)) n) (f (n + 1))) (f 0) = ratR.add (ratR.add (sN ratR f n) (f n)) (f (n + 1))
    rw [← st f n]
    generalize sN ratR (fun i => f (i + 1)) n = s
    generalize f (n + 1) = a
    generalize f 0 = b
    lib_ring

/-- **the start moves by one step and the weight is 0 at both ends** -/
theorem mv (x : Q) (p n : Nat) (h : w (pt η x p 0) = ratR.zero) (h' : w (pt η x p n) = ratR.zero) : Rs w η (ratR.add x (ratR.mul (cN ratR p) η)) p n = Rs w η x p n := by
  have e : sN ratR (fun i => w (pt η (ratR.add x (ratR.mul (cN ratR p) η)) p i)) n = sN ratR (fun i => w (pt η x p (i + 1))) n :=
    GridCon.sN_cg _ _ (fun i => congrArg w (by
      show ratR.add (ratR.add x (ratR.mul (cN ratR p) η)) (ratR.mul (cN ratR i) (ratR.mul (cN ratR p) η)) = ratR.add x (ratR.mul (ratR.add ratR.one (cN ratR i)) (ratR.mul (cN ratR p) η))
      generalize cN ratR p = a
      generalize cN ratR i = b
      lib_ring)) n
  have t := st (fun i => w (pt η x p i)) n
  have a : ∀ z : Q, ratR.add z ratR.zero = z := fun z => by lib_ring
  have t' : ratR.add (sN ratR (fun i => w (pt η x p (i + 1))) n) (w (pt η x p 0)) = ratR.add (sN ratR (fun i => w (pt η x p i)) n) (w (pt η x p n)) := t
  rw [h, h', a, a] at t'
  unfold Rs
  rw [e, t']
end

end RiemGrid
#print axioms RiemGrid.c0
#print axioms RiemGrid.s_ad
#print axioms RiemGrid.one
#print axioms RiemGrid.dif
#print axioms RiemGrid.in_bk
#print axioms RiemGrid.near
#print axioms RiemGrid.half
#print axioms RiemGrid.up1
#print axioms RiemGrid.cmp
#print axioms RiemGrid.st
#print axioms RiemGrid.mv
