/-
  ym/TwErr — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 47): errors which stay bounded in the sum over the
  modes of a cube.
  F is a function of the modes, ν ≥ 0 with ν (N + 1)² ≤ 1 (one over the square of the side), r_j = 1/(j + 1).
    shl      F ≤ C (ν r_j + r_j⁴) on the shell j gives Σ over the shell ≤ 26 C (ν (j + 1) + r_j²)
    lin, sec Σ_{j<N} (j + 1) ≤ N², Σ_{j≤N} r_j² ≤ 2 − r_N
    both     **F ≤ A at the origin and F ≤ C (ν r_j + r_j⁴) on all shells: cube F (N + 1) ≤ A + 78 C**, C ≥ 0
    net      so for a main term with cube H (N + 1) ≥ L: **cube (H − F) (N + 1) ≥ L − (A + 78 C)**
  The first kind is the error of ym/TwPert (κ of the size |k|²/N², the error κ/|k|³), the second that of the shift in ym/TwWgt.  That the errors have
  these sizes on the shells is a hypothesis here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwPert

namespace TwErr

open YMChain QBinom UVRec GaussLoss GaussSum
open SU2Char (cN)
open TwLog (Hr)
open TwOrbAll (cube)
open TwOnion (On sh)
open TwGroup (mul2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j))

/-- 26 -/
def c26 : R := K.add (K.mul (fo K) (K.mul (tw K) (K.add K.one (tw K)))) (tw K)

theorem c260 (h1 : O.le K.zero K.one) : O.le K.zero (c26 K) := nn_add K O _ _ (TwGrow.c240 K O h1) (nn_add K O _ _ h1 h1)

include hr in
theorem hr' (j : Nat) : K.mul (K.add (cN K j) K.one) (r j) = K.one := by
  refine Eq.trans ?_ (hr j)
  show _ = K.mul (K.add K.one (cN K j)) (r j)
  generalize cN K j = n
  lib_ring

/-- the bound of a shell -/
def bd (C ν : R) (j : Nat) : R := K.mul C (K.add (K.mul ν (r j)) (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j))))

include hr r0 in
/-- **one shell** -/
theorem shl (h1 : O.le K.zero K.one) (F : R → R → R → R) (C ν : R) (C0 : O.le K.zero C) (ν0 : O.le K.zero ν) (j : Nat) (h : ∀ a b c, On K j a b c → O.le (F a b c) (bd K r C ν j)) :
    O.le (sh K F j) (K.mul (K.mul (c26 K) C) (K.add (K.mul ν (cN K (j + 1))) (K.mul (r j) (r j)))) := by
  have b0 : O.le K.zero (bd K r C ν j) := O.mul_nonneg _ _ C0 (nn_add K O _ _ (O.mul_nonneg _ _ ν0 (r0 j)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (r0 j) (r0 j)) (O.mul_nonneg _ _ (r0 j) (r0 j))))
  refine O.le_trans _ _ _ (TwOnion.le K O h1 F _ b0 j h) (R2aAbs.leq K O _ _ ?_)
  have e := hr' K r hr j
  have n1 : cN K (j + 1) = K.add (cN K j) K.one := by
    show K.add K.one (cN K j) = _
    generalize cN K j = n
    lib_ring
  rw [n1]
  show K.mul (K.mul (c26 K) (K.mul (K.add (cN K j) K.one) (K.add (cN K j) K.one))) (bd K r C ν j) = _
  unfold bd
  revert e
  generalize K.add (cN K j) K.one = n
  generalize r j = u
  generalize c26 K = c
  intro e
  have f : K.mul (K.mul c (K.mul n n)) (K.mul C (K.add (K.mul ν u) (K.mul (K.mul u u) (K.mul u u)))) =
      K.mul (K.mul c C) (K.add (K.mul (K.mul ν n) (K.mul n u)) (K.mul (K.mul (K.mul n u) (K.mul n u)) (K.mul u u))) := by lib_ring
  rw [f, e]
  lib_ring

/-- Σ_{j<N} (j + 1) ≤ N² -/
theorem lin (h1 : O.le K.zero K.one) : ∀ N, O.le (Hr K (fun j => cN K (j + 1)) N) (K.mul (cN K N) (cN K N))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.zero = K.mul K.zero K.zero
      lib_ring)
  | N + 1 => by
    have a := lin h1 N
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (SU2CharExp.cN_nn K O h1 N)) ?_
    show K.add (K.mul (K.add K.one (cN K N)) (K.add K.one (cN K N))) (K.neg (K.add (Hr K (fun j => cN K (j + 1)) N) (K.add K.one (cN K N)))) = _
    generalize Hr K (fun j => cN K (j + 1)) N = s
    generalize cN K N = n
    lib_ring

include hr r0 in
/-- Σ_{j≤N} 1/(j + 1)² ≤ 2 − 1/(N + 1) -/
theorem sec (h1 : O.le K.zero K.one) : ∀ N, O.le (Hr K (fun j => K.mul (r j) (r j)) (N + 1)) (K.add (tw K) (K.neg (r N)))
  | 0 => by
    have e1 : r 0 = K.one := by
      rw [← hr 0]
      show r 0 = K.mul (K.add K.one K.zero) (r 0)
      generalize r 0 = u
      lib_ring
    show O.le (K.add K.zero (K.mul (r 0) (r 0))) _
    rw [e1]
    refine R2aAbs.leq K O _ _ ?_
    unfold tw
    lib_ring
  | N + 1 => by
    have a := sec h1 N
    have e := hr N
    have e' : K.mul (K.add (cN K (N + 1)) K.one) (r (N + 1)) = K.one := hr' K r hr (N + 1)
    have d : K.add (r N) (K.neg (r (N + 1))) = K.mul (r N) (r (N + 1)) := by
      revert e e'
      generalize cN K (N + 1) = m
      generalize r N = p
      generalize r (N + 1) = u
      intro e e'
      have f : K.mul p u = K.add (K.mul p (K.mul (K.add m K.one) u)) (K.neg (K.mul u (K.mul m p))) := by lib_ring
      rw [f, e, e']
      lib_ring
    have q : O.le (r (N + 1)) (r N) := of_cert K O _ _ _ (O.mul_nonneg _ _ (r0 N) (r0 (N + 1))) d
    have p := O.mul_nonneg _ _ (r0 (N + 1)) (to_sub K O _ _ q)
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) p) ?_
    show K.add (K.add (tw K) (K.neg (r (N + 1)))) (K.neg (K.add (Hr K (fun j => K.mul (r j) (r j)) (N + 1)) (K.mul (r (N + 1)) (r (N + 1))))) = _
    have z : K.mul (r (N + 1)) (K.add (r N) (K.neg (r (N + 1)))) = K.add (K.mul (r N) (r (N + 1))) (K.neg (K.mul (r (N + 1)) (r (N + 1)))) := by lib_ring
    rw [z, ← d]
    generalize Hr K (fun j => K.mul (r j) (r j)) (N + 1) = s
    generalize tw K = t
    lib_ring

include hr r0 in
/-- **bounded errors** -/
theorem both (h1 : O.le K.zero K.one) (F : R → R → R → R) (A C ν : R) (C0 : O.le K.zero C) (ν0 : O.le K.zero ν) (N : Nat) (hν : O.le (K.mul ν (K.mul (cN K (N + 1)) (cN K (N + 1)))) K.one)
    (o : O.le (F K.zero K.zero K.zero) A) (h : ∀ j, j < N + 1 → ∀ a b c, On K j a b c → O.le (F a b c) (bd K r C ν j)) :
    O.le (cube K F (N + 1)) (K.add A (K.mul (K.mul (c26 K) C) (K.add K.one (tw K)))) := by
  have cc := O.mul_nonneg _ _ (c260 K O h1) C0
  have a := TwOrbAll.Hr_le K O _ _ (N + 1) (N + 1) (Nat.le_refl _) (fun j hj => shl K O r hr r0 h1 F C ν C0 ν0 j (h j hj))
  have m : ∀ n, Hr K (fun j => K.mul (K.mul (c26 K) C) (K.add (K.mul ν (cN K (j + 1))) (K.mul (r j) (r j)))) n =
      K.mul (K.mul (c26 K) C) (K.add (K.mul ν (Hr K (fun j => cN K (j + 1)) n)) (Hr K (fun j => K.mul (r j) (r j)) n)) := fun n => by
    induction n with
    | zero =>
      show K.zero = K.mul (K.mul (c26 K) C) (K.add (K.mul ν K.zero) K.zero)
      lib_ring
    | succ n ih =>
      show K.add (Hr K (fun j => K.mul (K.mul (c26 K) C) (K.add (K.mul ν (cN K (j + 1))) (K.mul (r j) (r j)))) n) (K.mul (K.mul (c26 K) C) (K.add (K.mul ν (cN K (n + 1))) (K.mul (r n) (r n)))) =
        K.mul (K.mul (c26 K) C) (K.add (K.mul ν (K.add (Hr K (fun j => cN K (j + 1)) n) (cN K (n + 1)))) (K.add (Hr K (fun j => K.mul (r j) (r j)) n) (K.mul (r n) (r n))))
      rw [ih]
      generalize Hr K (fun j => cN K (j + 1)) n = s1
      generalize Hr K (fun j => K.mul (r j) (r j)) n = s2
      generalize K.mul (c26 K) C = c
      generalize cN K (n + 1) = n'
      lib_ring
  rw [m] at a
  have b := O.mul_nonneg _ _ ν0 (to_sub K O _ _ (lin K O h1 (N + 1)))
  have s := sec K O r hr r0 h1 N
  rw [TwOnion.tele]
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ o) (to_sub K O _ _ a))
    (O.mul_nonneg _ _ cc (nn_add K O _ _ (nn_add K O _ _ b (to_sub K O _ _ hν)) (nn_add K O _ _ (to_sub K O _ _ s) (r0 N))))) ?_
  generalize Hr K (fun j => cN K (j + 1)) (N + 1) = s1
  generalize Hr K (fun j => K.mul (r j) (r j)) (N + 1) = s2
  generalize Hr K (fun j => sh K F j) (N + 1) = s3
  generalize F K.zero K.zero K.zero = f0
  generalize K.mul (c26 K) C = c
  generalize cN K (N + 1) = n
  generalize r N = u
  generalize tw K = t
  lib_ring

include hr r0 in
/-- **a main term with bounded errors** -/
theorem net (h1 : O.le K.zero K.one) (H F : R → R → R → R) (L A C ν : R) (C0 : O.le K.zero C) (ν0 : O.le K.zero ν) (N : Nat) (hν : O.le (K.mul ν (K.mul (cN K (N + 1)) (cN K (N + 1)))) K.one)
    (hH : O.le L (cube K H (N + 1))) (o : O.le (F K.zero K.zero K.zero) A) (h : ∀ j, j < N + 1 → ∀ a b c, On K j a b c → O.le (F a b c) (bd K r C ν j)) :
    O.le (K.add L (K.neg (K.add A (K.mul (K.mul (c26 K) C) (K.add K.one (tw K)))))) (cube K (fun a b c => K.add (H a b c) (K.neg (F a b c))) (N + 1)) := by
  have b := both K O r hr r0 h1 F A C ν C0 ν0 N hν o h
  have e := TwOrbAll.cube_ad K (fun a b c => K.add (H a b c) (K.neg (F a b c))) F (N + 1)
  rw [TwOrbAll.cube_cg K (fun a b c => K.add (K.add (H a b c) (K.neg (F a b c))) (F a b c)) H (N + 1) (fun a b c => by
    generalize H a b c = x
    generalize F a b c = y
    lib_ring)] at e
  rw [e] at hH
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ hH) (to_sub K O _ _ b)) ?_
  generalize K.add A (K.mul (K.mul (c26 K) C) (K.add K.one (tw K))) = z
  generalize cube K (fun a b c => K.add (H a b c) (K.neg (F a b c))) (N + 1) = z1
  generalize cube K F (N + 1) = z2
  lib_ring

end TwErr
#print axioms TwErr.c260
#print axioms TwErr.hr'
#print axioms TwErr.shl
#print axioms TwErr.lin
#print axioms TwErr.sec
#print axioms TwErr.both
#print axioms TwErr.net
