/-
  ym/CBLib — T45, G69b3: generic tools for the fixed-N CB-M certificates (Cauchy–Binet form).
    Mt s e X = sum_i x_{i+s} x_{i+s+e} (ReduceCBM.Mt) is the tail correlation:  mt_sum, mt_step (peel one term), rr_mt;
    the convolution s_k = sum_{a+b=k} x_a x_b as an explicit recursion cs (conv_cs);
    sums of several Cauchy–Binet values are nonnegative when the summed kernel is (cb_multi_nn);
    sq_nn. Lean 4 core only, no axioms.
-/
import ym.CBM2

namespace CBLib

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair QBinom

variable {R : Type} (K : DetChain.CRing R)

/-- the tail correlation as a finite sum -/
theorem mt_sum (s e : Nat) : ∀ (X : List R) (NN : Nat), X.length ≤ NN →
    ReduceCBM.Mt K s e X = sumN K (fun i => K.mul (co K X (i + s)) (co K X (i + s + e))) NN
  | [], NN, _ => by
    rw [sumN_ext K _ (fun _ => K.zero) (fun i => by show K.mul K.zero K.zero = K.zero; lib_ring) NN, CBM2.sum_zero]
    rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x0 :: Y, NN + 1, h => by
    have ih := mt_sum s e Y NN (Nat.le_of_succ_le_succ h)
    rw [sumN_shift K]
    have ee : sumN K (fun k => K.mul (co K (x0 :: Y) (k + 1 + s)) (co K (x0 :: Y) (k + 1 + s + e))) NN
        = sumN K (fun i => K.mul (co K Y (i + s)) (co K Y (i + s + e))) NN := by
      apply sumN_ext K
      intro k
      rw [show k + 1 + s = k + s + 1 by lib_nat, show k + s + 1 + e = k + s + e + 1 by lib_nat]
      rfl
    have e0 : K.mul (co K (x0 :: Y) (0 + s)) (co K (x0 :: Y) (0 + s + e))
        = K.mul (co K (x0 :: Y) s) (co K (x0 :: Y) (s + e)) := by rw [Nat.zero_add]
    show K.add (ReduceCBM.Mt K s e Y) (K.mul (co K (x0 :: Y) s) (co K (x0 :: Y) (s + e))) = _
    rw [ee, e0, ← ih]
    lib_ring

/-- peel one term: Mt s e X = x_s x_{s+e} + Mt (s+1) e X -/
theorem mt_step (s e : Nat) (X : List R) :
    ReduceCBM.Mt K s e X = K.add (K.mul (co K X s) (co K X (s + e))) (ReduceCBM.Mt K (s + 1) e X) := by
  rw [mt_sum K s e X (X.length + 1) (Nat.le_succ _), mt_sum K (s + 1) e X X.length (Nat.le_refl _), sumN_shift K]
  have ee : sumN K (fun k => K.mul (co K X (k + 1 + s)) (co K X (k + 1 + s + e))) X.length
      = sumN K (fun i => K.mul (co K X (i + (s + 1))) (co K X (i + (s + 1) + e))) X.length := by
    apply sumN_ext K
    intro k
    try dsimp only
    rw [show k + 1 + s = k + (s + 1) by lib_nat]
  rw [ee, Nat.zero_add]

theorem rr_mt (e : Nat) : ∀ (X : List R), Corr.rr K e X = ReduceCBM.Mt K 0 e X
  | [] => rfl
  | x0 :: Y => by
    show K.add (Corr.rr K e Y) (K.mul x0 (co K (x0 :: Y) e))
      = K.add (ReduceCBM.Mt K 0 e Y) (K.mul (co K (x0 :: Y) 0) (co K (x0 :: Y) (0 + e)))
    rw [rr_mt e Y, Nat.zero_add]
    rfl

/-- explicit convolution recursion -/
def cs (f : Nat → R) : Nat → R
  | 0 => K.mul (f 0) (f 0)
  | 1 => K.add (K.mul (f 0) (f 1)) (K.mul (f 0) (f 1))
  | k + 2 => K.add (K.add (K.mul (f 0) (f (k + 2))) (K.mul (f 0) (f (k + 2)))) (cs (fun i => f (i + 1)) k)

theorem cs_zero : ∀ (k : Nat), cs K (fun _ => K.zero) k = K.zero
  | 0 => by show K.mul K.zero K.zero = K.zero; lib_ring
  | 1 => by show K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero) = K.zero; lib_ring
  | k + 2 => by
    show K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (cs K (fun _ => K.zero) k) = K.zero
    rw [cs_zero k]; lib_ring

/-- s_k(X) = cs (co X) k -/
theorem conv_cs : ∀ (k : Nat) (X : List R), RhoC.bil K X (fun j l => dl k (j + l)) = cs K (co K X) k
  | 0, [] => by show K.zero = K.mul K.zero K.zero; lib_ring
  | 1, [] => by show K.zero = K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero); lib_ring
  | k + 2, [] => by
    show K.zero = cs K (fun _ => K.zero) (k + 2)
    rw [cs_zero]
  | 0, x0 :: Y => CBM2.conv0 K x0 Y
  | 1, x0 :: Y => CBM2.conv1 K x0 Y
  | k + 2, x0 :: Y => by
    rw [Corr.conv_step K k x0 Y, conv_cs k Y]
    rfl

theorem sq_nn (O : ORing K) (a : R) : O.le K.zero (K.mul a a) := by
  cases O.le_total K.zero a with
  | inl h => exact O.mul_nonneg _ _ h h
  | inr h =>
    have hn := HeatV.sub_nn K O _ _ h
    have e : K.mul a a = K.mul (K.add K.zero (K.neg a)) (K.add K.zero (K.neg a)) := by lib_ring
    rw [e]
    exact O.mul_nonneg _ _ hn hn

/-- **several Cauchy–Binet values**: sum_{j<J} (<f,F_j><g,G_j> - <f,G_j><g,F_j>) is the double sum of
    minor(f,g)(i,k) times the summed kernel sum_{j<J} minor(F_j,G_j)(i,k) -/
def kern (F G : Nat → Nat → R) (J i k : Nat) : R := sumN K (fun j => Lagrange.minor K (F j) (G j) i k) J

def cbv (f g : Nat → R) (F G : Nat → Nat → R) (N J : Nat) : R :=
  sumN K (fun j => K.add (K.mul (CauchyBinet2.ip K f (F j) N) (CauchyBinet2.ip K g (G j) N))
    (K.neg (K.mul (CauchyBinet2.ip K f (G j) N) (CauchyBinet2.ip K g (F j) N)))) J

theorem cb_multi (f g : Nat → R) (F G : Nat → Nat → R) (N : Nat) : ∀ J,
    cbv K f g F G N J = sumN K (fun k => sumN K (fun i => K.mul (Lagrange.minor K f g i k) (kern K F G J i k)) k) N
  | 0 => by
    show K.zero = _
    rw [sumN_ext K _ (fun _ => K.zero) (fun k => by
      show sumN K (fun i => K.mul (Lagrange.minor K f g i k) K.zero) k = K.zero
      rw [sumN_ext K _ (fun _ => K.zero) (fun i => by lib_ring) k, CBM2.sum_zero]) N, CBM2.sum_zero]
  | J + 1 => by
    show K.add (cbv K f g F G N J) _ = _
    try dsimp only
    rw [cb_multi f g F G N J, CauchyBinet2.cauchy_binet K f g (F J) (G J) N]
    unfold CauchyBinet2.mm
    rw [← sumN_add K]
    apply sumN_ext K
    intro k
    try dsimp only
    rw [← sumN_add K]
    apply sumN_ext K
    intro i
    try dsimp only
    show _ = K.mul (Lagrange.minor K f g i k) (K.add (kern K F G J i k) (Lagrange.minor K (F J) (G J) i k))
    lib_ring

theorem cb_multi_nn (O : ORing K) (f g : Nat → R) (F G : Nat → Nat → R) (N J : Nat)
    (h : ∀ i k, i < k → O.le K.zero (K.mul (Lagrange.minor K f g i k) (kern K F G J i k))) :
    O.le K.zero (cbv K f g F G N J) := by
  rw [cb_multi]
  apply CauchyBinet2.sum_nn K O
  intro k
  have t := Lagrange.sum_le_lt K O (fun _ => K.zero) (fun i => K.mul (Lagrange.minor K f g i k) (kern K F G J i k)) k
    (fun i hi => h i k hi)
  rw [CBM2.sum_zero] at t
  exact t

/-- peel the first k terms of a finite sum -/
theorem sumN_peel (f : Nat → R) (k : Nat) : ∀ n, sumN K f (n + k) = K.add (sumN K f k) (sumN K (fun i => f (i + k)) n)
  | 0 => by
    rw [Nat.zero_add]
    show sumN K f k = K.add (sumN K f k) K.zero
    lib_ring
  | n + 1 => by
    rw [show n + 1 + k = n + k + 1 by lib_nat]
    show K.add (sumN K f (n + k)) (f (n + k)) = K.add (sumN K f k) (K.add (sumN K (fun i => f (i + k)) n) (f (n + k)))
    rw [sumN_peel f k n]
    lib_ring

/-- a bundle of tail-correlation summands -/
def lc (X : List R) : List (Nat × Nat) → Nat → R
  | [], _ => K.zero
  | (a, e) :: ps, i => K.add (K.mul (co K X (i + a)) (co K X (i + a + e))) (lc X ps i)

def mts (X : List R) : List (Nat × Nat) → R
  | [] => K.zero
  | (a, e) :: ps => K.add (ReduceCBM.Mt K a e X) (mts X ps)

theorem lc_sum (X : List R) (n : Nat) (hn : X.length ≤ n) : ∀ (ps : List (Nat × Nat)),
    sumN K (lc K X ps) n = mts K X ps
  | [] => CBM2.sum_zero K n
  | (a, e) :: ps => by
    show sumN K (fun i => K.add (K.mul (co K X (i + a)) (co K X (i + a + e))) (lc K X ps i)) n
      = K.add (ReduceCBM.Mt K a e X) (mts K X ps)
    rw [sumN_add K, lc_sum X n hn ps, ← mt_sum K a e X n hn]

end CBLib

#print axioms CBLib.mt_sum
#print axioms CBLib.mt_step
#print axioms CBLib.rr_mt
#print axioms CBLib.cs_zero
#print axioms CBLib.conv_cs
#print axioms CBLib.sq_nn
#print axioms CBLib.cb_multi
#print axioms CBLib.cb_multi_nn
#print axioms CBLib.sumN_peel
#print axioms CBLib.lc_sum
