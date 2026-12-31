/-
  ym/TrRat — T45, CL1-b3 (Band0, region of BandP, step 47m-14a): neighbouring traces of a symmetric kernel, and the sum over all open paths.
  W ≥ 0 is a symmetric kernel, W ≤ K₀, on a finite set with weights of sum 1.  τ_k is the trace of W^(2 k + 2), op n the sum of W^(n+1) over both ends.
    cs       the inequality of Cauchy and Schwarz for weighted sums
    op_s     op (n + 1) ≤ K₀ op n
    op_t     **op (2 k + 1) ≤ τ_k**, from W^T(x,y)² ≤ W^T(x,x) W^T(y,y)
    conv     τ_(k+1)² ≤ τ_k τ_(k+2)
    ratio    **if τ_j ≤ ρ^(2^e) τ_K with K = j + 2^e then τ_(K-1) ≤ ρ τ_K**
    open_le  so op (2 K) ≤ K₀ ρ τ_K
  Why: a closed path with one bad step is at most (the size of the step) op, so only one factor is lost and not one for each step.
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.OneAv
import ym.SemiConv
import ym.StpBox
import ym.LargeCut

namespace TrRat

open YMChain UVRec GaussSum CellLoss PathShift GroupMv PairCube CubeMono
open SemiConv (pw pw_nn pw_mu pw_ad root)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (rt : Rt K O) (h1 : O.le K.zero K.one)

theorem sqn (a : R) : O.le K.zero (K.mul a a) := by
  cases O.le_total K.zero a with
  | inl h => exact O.mul_nonneg _ _ h h
  | inr h =>
    have g := to_sub K O _ _ h
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ g g) ?_
    lib_ring

section
variable {A : Type} (w : A → R) (w0 : ∀ z, O.le K.zero (w z))

include rt w0 in
/-- **the inequality of Cauchy and Schwarz** -/
theorem cs (C F G : A → R) (F0 : ∀ z, O.le K.zero (F z)) (G0 : ∀ z, O.le K.zero (G z)) (h : ∀ z, O.le (K.mul (C z) (C z)) (K.mul (F z) (G z))) :
    ∀ l : List A, O.le (K.mul (I K w l C) (I K w l C)) (K.mul (I K w l F) (I K w l G))
  | [] => R2aAbs.leq K O _ _ (by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    rfl)
  | z :: l => by
    have ih := to_sub K O _ _ (cs C F G F0 G0 h l)
    have Fn : O.le K.zero (I K w l F) := I_nn K O w l w0 F F0
    have Gn : O.le K.zero (I K w l G) := I_nn K O w l w0 G G0
    have hz := to_sub K O _ _ (h z)
    have wz := w0 z
    have fz := F0 z
    have gz := G0 z
    show O.le (K.mul (K.add (K.mul (w z) (C z)) (I K w l C)) (K.add (K.mul (w z) (C z)) (I K w l C))) (K.mul (K.add (K.mul (w z) (F z)) (I K w l F)) (K.add (K.mul (w z) (G z)) (I K w l G)))
    generalize I K w l C = c at *
    generalize I K w l F = a at *
    generalize I K w l G = b at *
    generalize C z = c' at *
    generalize F z = a' at *
    generalize G z = b' at *
    generalize w z = v at *
    have y0 : O.le K.zero (K.add (K.mul a b') (K.mul a' b)) := nn_add K O _ _ (O.mul_nonneg _ _ Fn gz) (O.mul_nonneg _ _ fz Gn)
    have k1 := O.mul_nonneg _ _ ih (O.mul_nonneg _ _ fz gz)
    have k2 := O.mul_nonneg _ _ (sqn K O c) hz
    have k := nn_add K O _ _ k1 k2
    have k4 := nn_add K O _ _ (nn_add K O _ _ k k) (nn_add K O _ _ k k)
    have m : O.le (K.add (K.mul c c') (K.mul c c')) (K.add (K.mul a b') (K.mul a' b)) :=
      rt _ _ y0 (of_cert K O _ _ _ (nn_add K O _ _ (sqn K O (K.add (K.mul a b') (K.neg (K.mul a' b)))) k4) (by lib_ring))
    refine of_cert K O _ _ _ (nn_add K O _ _ ih (nn_add K O _ _ (O.mul_nonneg _ _ wz (to_sub K O _ _ m)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ wz wz) hz))) ?_
    lib_ring

variable (l : List A) (W : A → A → R) (sW : ∀ x y, W x y = W y x) (W0 : ∀ x y, O.le K.zero (W x y)) (U : sm K w l = K.one) (K0 : R) (nK : O.le K.zero K0) (WK : ∀ x y, O.le (W x y) K0)

/-- the open paths -/
def op (n : Nat) : R := I K w l (fun x => I K w l (fun y => pow K w W l n x y))
/-- the closed paths -/
def cl (n : Nat) : R := I K w l (fun x => pow K w W l n x x)
/-- **the traces of the even powers** -/
def ta (k : Nat) : R := cl K w l W (k + k + 1)

include w0 W0 nK WK in
theorem st_le (n : Nat) (x y : A) : O.le (pow K w W l (n + 1) x y) (K.mul K0 (I K w l (fun z => pow K w W l n z y))) := by
  have Pn := pow_nn K O w W l w0 W0
  rw [PowSym.pow_s, ← I_c]
  exact I_mo K O w l w0 _ _ (fun z => of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (WK x z)) (Pn n z y)) (by lib_ring))

include w0 W0 U nK WK in
/-- **one open step** -/
theorem op_s (n : Nat) : O.le (op K w l W (n + 1)) (K.mul K0 (op K w l W n)) := by
  have a := I_mo K O w l w0 _ _ (fun x => I_mo K O w l w0 _ _ (fun y => st_le K O w w0 l W W0 K0 nK WK n x y))
  refine O.le_trans _ _ _ a (R2aAbs.leq K O _ _ ?_)
  rw [LargeCut.av_c K w l U, I_c]
  exact congrArg (K.mul K0) (I_sw K w l (fun y z => pow K w W l n z y))

include w0 W0 U nK WK in
/-- a closed path against open ones -/
theorem cl_s (n : Nat) : O.le (cl K w l W (n + 1)) (K.mul K0 (op K w l W n)) := by
  have a := I_mo K O w l w0 _ _ (fun x => st_le K O w w0 l W W0 K0 nK WK n x x)
  refine O.le_trans _ _ _ a (R2aAbs.leq K O _ _ ?_)
  rw [I_c]
  exact congrArg (K.mul K0) (I_sw K w l (fun y z => pow K w W l n z y))

include w0 W0 in
theorem cl_nn (n : Nat) : O.le K.zero (cl K w l W n) := I_nn K O w l w0 _ (fun x => pow_nn K O w W l w0 W0 n x x)

theorem I_one (f : A → R) : I K w l (fun z => K.mul (f z) K.one) = I K w l f := I_cg K w l _ _ (fun z => (K.mul_comm _ _).trans (K.one_mul _))

include rt h1 w0 W0 U sW in
/-- **the open paths against the closed ones** -/
theorem op_t (k : Nat) : O.le (op K w l W (k + k + 1)) (ta K w l W k) := by
  have Pn := pow_nn K O w W l w0 W0 (k + k + 1)
  have pd := PowSym.pd K O w l W sW rt h1 w0 W0 k
  have t0 := cl_nn K O w w0 l W W0 (k + k + 1)
  have c1 : ∀ z : A, O.le K.zero K.one := fun _ => h1
  have o : I K w l (fun _ => K.one) = K.one := LargeCut.av_c K w l U K.one
  have a : ∀ x, O.le (K.mul (I K w l (fun y => pow K w W l (k + k + 1) x y)) (I K w l (fun y => pow K w W l (k + k + 1) x y))) (K.mul (pow K w W l (k + k + 1) x x) (cl K w l W (k + k + 1))) := fun x => by
    have g := cs K O rt w w0 (fun y => pow K w W l (k + k + 1) x y) (fun y => K.mul (pow K w W l (k + k + 1) x x) (pow K w W l (k + k + 1) y y)) (fun _ => K.one) (fun y => O.mul_nonneg _ _ (Pn x x) (Pn y y)) c1
      (fun y => O.le_trans _ _ _ (pd x y) (R2aAbs.leq K O _ _ ((K.mul_comm _ _).trans (K.one_mul _)).symm)) l
    rw [o, I_c] at g
    exact O.le_trans _ _ _ g (R2aAbs.leq K O _ _ ((K.mul_comm _ _).trans (K.one_mul _)))
  have b := cs K O rt w w0 (fun x => I K w l (fun y => pow K w W l (k + k + 1) x y)) (fun x => pow K w W l (k + k + 1) x x) (fun _ => cl K w l W (k + k + 1)) (fun x => Pn x x) (fun _ => t0) a l
  rw [LargeCut.av_c K w l U] at b
  exact rt _ _ t0 b

include rt w0 W0 sW in
/-- **log-convexity** -/
theorem conv (k : Nat) : O.le (K.mul (ta K w l W (k + 1)) (ta K w l W (k + 1))) (K.mul (ta K w l W k) (ta K w l W (k + 2))) := by
  have Pn := pow_nn K O w W l w0 W0
  have sy := PowSym.sy K w l W sW
  have e : ∀ p q, cl K w l W (p + q + 1) = I K w l (fun x => I K w l (fun y => K.mul (pow K w W l p x y) (pow K w W l q x y))) := fun p q =>
    I_cg K w l _ _ (fun x => (PowSym.sg K w l W q p x x).trans (I_cg K w l _ _ (fun y => congrArg (K.mul _) (sy q y x))))
  have q1 : ta K w l W (k + 1) = I K w l (fun x => I K w l (fun y => K.mul (pow K w W l k x y) (pow K w W l (k + 2) x y))) := by
    show cl K w l W (k + 1 + (k + 1) + 1) = _
    rw [show k + 1 + (k + 1) + 1 = k + (k + 2) + 1 by lib_nat]
    exact e k (k + 2)
  have q2 : ta K w l W k = _ := e k k
  have q3 : ta K w l W (k + 2) = _ := e (k + 2) (k + 2)
  rw [q1, q2, q3]
  refine cs K O rt w w0 _ _ _ (fun x => I_nn K O w l w0 _ (fun y => O.mul_nonneg _ _ (Pn _ x y) (Pn _ x y))) (fun x => I_nn K O w l w0 _ (fun y => O.mul_nonneg _ _ (Pn _ x y) (Pn _ x y))) (fun x => ?_) l
  exact cs K O rt w w0 _ _ _ (fun y => O.mul_nonneg _ _ (Pn _ x y) (Pn _ x y)) (fun y => O.mul_nonneg _ _ (Pn _ x y) (Pn _ x y)) (fun y => R2aAbs.leq K O _ _ (by lib_ring)) l

include rt h1 w0 W0 U sW nK WK in
/-- the traces do not vanish before -/
theorem ta_b (k : Nat) (h : ta K w l W (k + 1) ≠ K.zero) : ta K w l W k ≠ K.zero := fun e => by
  refine h (O.le_antisymm _ _ ?_ (cl_nn K O w w0 l W W0 _))
  have a := cl_s K O w w0 l W W0 U K0 nK WK (k + 1 + (k + 1))
  have b := op_s K O w w0 l W W0 U K0 nK WK (k + k + 1)
  have c := op_t K O rt h1 w w0 l W sW W0 U k
  rw [e] at c
  rw [show k + 1 + (k + 1) = k + k + 1 + 1 by lib_nat] at a
  show O.le (cl K w l W (k + 1 + (k + 1) + 1)) K.zero
  rw [show k + 1 + (k + 1) + 1 = k + k + 1 + 1 + 1 by lib_nat]
  refine O.le_trans _ _ _ a ?_
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ nK (to_sub K O _ _ b)) (O.mul_nonneg _ _ nK (O.mul_nonneg _ _ nK (to_sub K O _ _ c)))) ?_
  generalize op K w l W (k + k + 1 + 1) = x
  generalize op K w l W (k + k + 1) = y
  lib_ring
end

/-! ## log-convex sequences -/

section
variable (z : Nat → R)

include h1 in
theorem pw_mo (x y : R) (x0 : O.le K.zero x) (h : O.le x y) : ∀ n, O.le (pw K x n) (pw K y n)
  | 0 => O.le_refl _
  | n + 1 => by
    have y0 := O.le_trans _ _ _ x0 h
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (to_sub K O _ _ h) (pw_nn K O h1 x x0 n)) (O.mul_nonneg _ _ y0 (to_sub K O _ _ (pw_mo x y x0 h n)))) ?_
    show K.add (K.mul y (pw K y n)) (K.neg (K.mul x (pw K x n))) = _
    generalize pw K x n = a
    generalize pw K y n = b
    lib_ring

include h1 in
/-- a common power -/
theorem pw_can (c : R) (c0 : Pos K O c) : ∀ n a b, O.le (K.mul (pw K c n) a) (K.mul (pw K c n) b) → O.le a b
  | 0, a, b, h => by
    have e : ∀ x, K.mul (pw K c 0) x = x := fun x => K.one_mul x
    rw [e, e] at h
    exact h
  | n + 1, a, b, h => by
    refine pw_can c c0 n a b (B3Box.cancelN K O c _ _ c0 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ h (R2aAbs.leq K O _ _ ?_))))
    · exact (K.mul_assoc _ _ _).symm
    · exact K.mul_assoc _ _ _

include h1 in
/-- **the ratio of the last two against the whole sequence** -/
theorem last (z0 : ∀ i, O.le K.zero (z i)) (hc : ∀ i, O.le (K.mul (z (i + 1)) (z (i + 1))) (K.mul (z i) (z (i + 2)))) (j : Nat) :
    ∀ m, (∀ i, i ≤ m → z (j + i) ≠ K.zero) → O.le (pw K (z (j + m)) (m + 1)) (K.mul (z j) (pw K (z (j + m + 1)) m))
  | 0, _ => R2aAbs.leq K O _ _ rfl
  | m + 1, hz => by
    have ih := last z0 hc j m (fun i hi => hz i (Nat.le_succ_of_le hi))
    have c0 : Pos K O (z (j + m + 1)) := ⟨z0 _, hz (m + 1) (Nat.le_refl _)⟩
    have e0 := z0 (j + m + 2)
    have a := pw_mo K O h1 _ _ (sqn K O (z (j + m + 1))) (hc (j + m)) (m + 1)
    rw [pw_mu, pw_mu, ← pw_ad] at a
    refine pw_can K O h1 _ c0 m _ _ ?_
    show O.le (K.mul (pw K (z (j + m + 1)) m) (pw K (z (j + m + 1)) (m + 1 + 1))) (K.mul (pw K (z (j + m + 1)) m) (K.mul (z j) (pw K (z (j + m + 2)) (m + 1))))
    rw [← pw_ad, show m + (m + 1 + 1) = m + 1 + (m + 1) by lib_nat]
    refine O.le_trans _ _ _ a (of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ ih) (pw_nn K O h1 _ e0 (m + 1))) ?_)
    generalize pw K (z (j + m + 1)) m = x
    generalize pw K (z (j + m + 2)) (m + 1) = y
    generalize pw K (z (j + m)) (m + 1) = v
    lib_ring

include rt h1 in
/-- **neighbouring values** -/
theorem ratio (z0 : ∀ i, O.le K.zero (z i)) (hc : ∀ i, O.le (K.mul (z (i + 1)) (z (i + 1))) (K.mul (z i) (z (i + 2)))) (j m e : Nat) (hm : m + 1 = 2 ^ e) (hz : ∀ i, i ≤ m → z (j + i) ≠ K.zero)
    (ρ : R) (ρ0 : O.le K.zero ρ) (h : O.le (z j) (K.mul (pw K ρ (m + 1)) (z (j + m + 1)))) : O.le (z (j + m)) (K.mul ρ (z (j + m + 1))) := by
  have a := last K O h1 z z0 hc j m hz
  have p := pw_nn K O h1 _ (z0 (j + m + 1)) m
  refine root K O rt h1 _ _ (O.mul_nonneg _ _ ρ0 (z0 _)) e ?_
  rw [← hm, pw_mu]
  refine O.le_trans _ _ _ a (of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ h) p) ?_)
  show K.add (K.mul (pw K ρ (m + 1)) (K.mul (z (j + m + 1)) (pw K (z (j + m + 1)) m))) _ = _
  generalize pw K ρ (m + 1) = x
  generalize pw K (z (j + m + 1)) m = y
  lib_ring
end

section
variable {A : Type} (w : A → R) (w0 : ∀ z, O.le K.zero (w z)) (l : List A) (W : A → A → R) (sW : ∀ x y, W x y = W y x) (W0 : ∀ x y, O.le K.zero (W x y)) (U : sm K w l = K.one) (K0 : R)
  (nK : O.le K.zero K0) (WK : ∀ x y, O.le (W x y) K0)

include rt h1 w0 W0 U sW nK WK in
/-- **the open paths of 2 K + 1 steps against the closed ones of 2 K + 2**, K = j + m + 1 -/
theorem open_le (j m e : Nat) (hm : m + 1 = 2 ^ e) (ht : ta K w l W (j + m + 1) ≠ K.zero) (ρ : R) (ρ0 : O.le K.zero ρ)
    (h : O.le (ta K w l W j) (K.mul (pw K ρ (m + 1)) (ta K w l W (j + m + 1)))) : O.le (op K w l W (j + m + 1 + (j + m + 1))) (K.mul K0 (K.mul ρ (ta K w l W (j + m + 1)))) := by
  have bk : ∀ r k, ta K w l W (k + r) ≠ K.zero → ta K w l W k ≠ K.zero := fun r => by
    induction r with
    | zero => exact fun k h => h
    | succ r ih => exact fun k h => ih k (ta_b K O rt h1 w w0 l W sW W0 U K0 nK WK (k + r) h)
  have hz : ∀ i, i ≤ m → ta K w l W (j + i) ≠ K.zero := fun i hi => by
    obtain ⟨r, hr⟩ := StpBox.le_ex i m hi
    refine bk (r + 1) (j + i) ?_
    rw [show j + i + (r + 1) = j + (i + r) + 1 by lib_nat, ← hr]
    exact ht
  have a := ratio K O rt h1 (ta K w l W) (fun i => cl_nn K O w w0 l W W0 _) (conv K O rt w w0 l W sW W0) j m e hm hz ρ ρ0 h
  have b := op_s K O w w0 l W W0 U K0 nK WK (j + m + (j + m) + 1)
  have c := op_t K O rt h1 w w0 l W sW W0 U (j + m)
  rw [show j + m + 1 + (j + m + 1) = j + m + (j + m) + 1 + 1 by lib_nat]
  refine O.le_trans _ _ _ b (of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ nK (to_sub K O _ _ c)) (O.mul_nonneg _ _ nK (to_sub K O _ _ a))) ?_)
  generalize op K w l W (j + m + (j + m) + 1) = x
  generalize ta K w l W (j + m) = y
  generalize ta K w l W (j + m + 1) = v
  lib_ring
end

end TrRat
#print axioms TrRat.sqn
#print axioms TrRat.cs
#print axioms TrRat.st_le
#print axioms TrRat.op_s
#print axioms TrRat.cl_s
#print axioms TrRat.cl_nn
#print axioms TrRat.I_one
#print axioms TrRat.op_t
#print axioms TrRat.conv
#print axioms TrRat.ta_b
#print axioms TrRat.pw_mo
#print axioms TrRat.pw_can
#print axioms TrRat.last
#print axioms TrRat.ratio
#print axioms TrRat.open_le
