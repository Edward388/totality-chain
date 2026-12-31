/-
  ym/TwLog — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 25): the sum of m^(-3/2) over the modes of a box has
  one logarithm.
  The box has the sides N = 2h, h = 2^k, and a phase in [0, π] in each of the three directions (ym/TwShell); s m is the inverse square root of the mass
  m, r j the inverse of j + 1.
    har      Σ_{j < 2^k} 1/(j+1) ≤ 1 + k
    one      2 (j+1) s ≤ 4h for a mode of the shell j
    shell    8 Σ s³ ≤ 26 (4h)³ / (j+1) in the shell j
    box      **Σ m^(-3/2) ≤ 26 N³ (1 + k) over all modes other than (0,0,0)**
  This is the sum which is expected to give the cost of a change of the background in the determinant of the transverse chains (ym/TwPiv); its
  logarithm has the form of the change of the coupling with the scale.  The cost itself and its sign are not proved here.
  Over every ordered commutative ring; the inverses and the roots are hypotheses.  Lean 4 core only, no axioms.
-/
import ym.TwSumW

namespace TwLog

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass
open SU2Char (cN cN_add)
open SU2CharExp (cN_nn cN_mono cN_mul)
open TwShell (sh en2 ms Dir low len_sh len_en2)
open TwSumW (sl sl_app sl_ml sl_ct)
open TwGroup (mul2)
open TwistDet (can)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## the harmonic sum -/

section
variable (r : Nat → R)

def Hr : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (Hr n) (r n)

variable (h1 : O.le K.zero K.one) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j))

include h1 hr r0 in
theorem blk (n : Nat) : ∀ i, O.le (K.mul (cN K n) (Hr K r (n + i))) (K.add (K.mul (cN K n) (Hr K r n)) (cN K i))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.mul (cN K n) (Hr K r n) = K.add (K.mul (cN K n) (Hr K r n)) K.zero
      generalize K.mul (cN K n) (Hr K r n) = x
      lib_ring)
  | i + 1 => by
    have q := blk n i
    have a : O.le (K.mul (cN K n) (r (n + i))) K.one := by
      rw [← hr (n + i)]
      exact mul2 K O _ _ _ _ (cN_nn K O h1 n) (r0 _) (cN_mono K O h1 _ _ (Nat.le_succ_of_le (Nat.le_add_right n i))) (O.le_refl _)
    show O.le (K.mul (cN K n) (K.add (Hr K r (n + i)) (r (n + i)))) (K.add (K.mul (cN K n) (Hr K r n)) (K.add K.one (cN K i)))
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ q) (to_sub K O _ _ a)) ?_
    generalize Hr K r (n + i) = x
    generalize r (n + i) = y
    generalize Hr K r n = z
    generalize cN K n = u
    generalize cN K i = v
    lib_ring

theorem two (k : Nat) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  show 2 ^ k * 2 = _
  generalize 2 ^ k = n
  exact congrArg (· + n) (Nat.zero_add n)

theorem pos : ∀ k, 0 < 2 ^ k
  | 0 => Nat.lt_succ_self 0
  | k + 1 => by
    rw [two]
    exact Nat.lt_of_lt_of_le (pos k) (Nat.le_add_right _ _)

include h1 hr r0 in
/-- **the harmonic sum up to a power of two** -/
theorem har : ∀ k, O.le (Hr K r (2 ^ k)) (K.add K.one (cN K k))
  | 0 => by
    have e : r 0 = K.one := by
      have p := hr 0
      have q : K.mul (cN K (0 + 1)) (r 0) = r 0 := by
        show K.mul (K.add K.one K.zero) (r 0) = r 0
        generalize r 0 = x
        lib_ring
      rw [q] at p
      exact p
    show O.le (K.add K.zero (r 0)) (K.add K.one K.zero)
    rw [e]
    exact R2aAbs.leq K O _ _ (by lib_ring)
  | k + 1 => by
    have q := har k
    have b := blk K O r h1 hr r0 (2 ^ k) (2 ^ k)
    have c : O.le (Hr K r (2 ^ k + 2 ^ k)) (K.add (Hr K r (2 ^ k)) K.one) := by
      refine can K O (cN K (2 ^ k)) _ _ (TwSplit.one_le K O h1 _ (pos k)) ?_
      refine of_cert K O _ _ _ (to_sub K O _ _ b) ?_
      generalize Hr K r (2 ^ k + 2 ^ k) = x
      generalize Hr K r (2 ^ k) = y
      generalize cN K (2 ^ k) = u
      lib_ring
    rw [two]
    show O.le _ (K.add K.one (K.add K.one (cN K k)))
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ q) (to_sub K O _ _ c)) ?_
    generalize Hr K r (2 ^ k + 2 ^ k) = x
    generalize Hr K r (2 ^ k) = y
    generalize cN K k = v
    lib_ring
end

/-! ## one mode -/

theorem root (a b : R) (h1 : O.le K.zero K.one) (b1 : O.le K.one b) (h : O.le (K.mul a a) (K.mul b b)) : O.le a b := by
  cases O.le_total a b with
  | inl g => exact g
  | inr g =>
    have a1 := O.le_trans _ _ _ b1 g
    have a0 := O.le_trans _ _ _ h1 a1
    refine can K O a _ _ a1 (O.le_trans _ _ _ h ?_)
    exact mul2 K O _ _ _ _ (O.le_trans _ _ _ h1 b1) (O.le_trans _ _ _ h1 b1) g (O.le_refl _)

/-- the third power -/
def cb (x : R) : R := K.mul x (K.mul x x)

theorem cb_nn (x : R) (h : O.le K.zero x) : O.le K.zero (cb K x) := O.mul_nonneg _ _ h (O.mul_nonneg _ _ h h)

theorem cb_le (x y : R) (h : O.le K.zero x) (g : O.le x y) : O.le (cb K x) (cb K y) :=
  mul2 K O _ _ _ _ h (O.mul_nonneg _ _ h h) g (mul2 K O _ _ _ _ h h g g)

variable (s : R → R)

/-- **the inverse root of a mass** -/
theorem one (h1 : O.le K.zero K.one) (H j : Nat) (hH : 0 < H) (m : R) (lg : BoxModes.Lg K O H j m) (s1 : K.mul m (K.mul (s m) (s m)) = K.one) :
    O.le (K.mul (tw K) (K.mul (cN K (j + 1)) (s m))) (cN K H) := by
  refine root K O _ _ h1 (TwSplit.one_le K O h1 H hH) ?_
  have p := O.mul_nonneg _ _ (to_sub K O _ _ lg.2) (TwistGap.sq0 K O (s m))
  refine of_cert K O _ _ _ p ?_
  revert s1
  generalize s m = x
  generalize cN K (j + 1) = c
  generalize cN K H = b
  intro s1
  have d : fo K = K.mul (tw K) (tw K) := by
    unfold fo tw
    lib_ring
  rw [d]
  generalize tw K = t
  have e : K.mul (K.add (K.mul (K.mul b b) m) (K.neg (K.mul (K.mul t t) (K.mul c c)))) (K.mul x x) =
      K.add (K.mul (K.mul b b) (K.mul m (K.mul x x))) (K.neg (K.mul (K.mul t (K.mul c x)) (K.mul t (K.mul c x)))) := by lib_ring
  rw [e, s1]
  lib_ring

/-- **one shell** -/
theorem shell (h1 : O.le K.zero K.one) (H j : Nat) (hH : 0 < H) (l : List R) (len : l.length ≤ 26 * ((j + 1) * (j + 1))) (lg : ∀ m, m ∈ l → BoxModes.Lg K O H j m)
    (s1 : ∀ m, m ∈ l → K.mul m (K.mul (s m) (s m)) = K.one) (s0 : ∀ m, m ∈ l → O.le K.zero (s m)) (r : R) (hr : K.mul (cN K (j + 1)) r = K.one) (r0 : O.le K.zero r) :
    O.le (K.mul (cb K (tw K)) (sl K (fun m => cb K (s m)) l)) (K.mul (K.mul (cN K 26) (cb K (cN K H))) r) := by
  have c1 : O.le K.one (cN K (j + 1)) := TwSplit.one_le K O h1 (j + 1) (Nat.succ_pos j)
  have c0 := O.le_trans _ _ _ h1 c1
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have H0 : O.le K.zero (cb K (cN K H)) := cb_nn K O _ (cN_nn K O h1 H)
  have D1 : O.le K.one (K.mul (cN K (j + 1)) (cN K (j + 1))) := by
    have p := mul2 K O _ _ _ _ h1 h1 c1 c1
    have e : K.mul K.one K.one = K.one := by lib_ring
    rw [e] at p
    exact p
  have a : ∀ m, m ∈ l → O.le (K.mul (K.mul (cb K (tw K)) (cb K (cN K (j + 1)))) (cb K (s m))) (cb K (cN K H)) := fun m hm => by
    have p := cb_le K O _ _ (O.mul_nonneg _ _ t0 (O.mul_nonneg _ _ c0 (s0 m hm))) (one K O s h1 H j hH m (lg m hm) (s1 m hm))
    refine of_cert K O _ _ _ (to_sub K O _ _ p) ?_
    generalize cb K (cN K H) = b
    generalize s m = x
    generalize cN K (j + 1) = c
    generalize tw K = t
    unfold cb
    lib_ring
  have b := sl_ct K O _ _ l a
  rw [sl_ml] at b
  have c := O.le_trans _ _ _ b (mul2 K O _ _ _ _ (cN_nn K O h1 _) H0 (cN_mono K O h1 _ _ len) (O.le_refl _))
  rw [cN_mul, cN_mul K (j + 1)] at c
  refine can K O (K.mul (cN K (j + 1)) (cN K (j + 1))) _ _ D1 ?_
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ c) r0) ?_
  revert hr
  generalize sl K (fun m => cb K (s m)) l = y
  generalize cb K (cN K H) = b
  generalize cb K (tw K) = t
  generalize cN K 26 = q
  generalize cN K (j + 1) = c
  intro hr
  have e : K.mul (K.add (K.mul (K.mul q (K.mul c c)) b) (K.neg (K.mul (K.mul t (cb K c)) y))) r =
      K.add (K.mul (K.mul c c) (K.mul (K.mul q b) r)) (K.neg (K.mul (K.mul c r) (K.mul (K.mul c c) (K.mul t y)))) := by
    unfold cb
    lib_ring
  rw [e, hr]
  lib_ring

theorem shells (h1 : O.le K.zero K.one) (H : Nat) (hH : 0 < H) (f : Nat → List R) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) : ∀ J,
    (∀ j, j < J → (f j).length ≤ 26 * ((j + 1) * (j + 1))) → (∀ j, j < J → ∀ m, m ∈ f j → BoxModes.Lg K O H j m) →
    (∀ j, j < J → ∀ m, m ∈ f j → K.mul m (K.mul (s m) (s m)) = K.one) → (∀ j, j < J → ∀ m, m ∈ f j → O.le K.zero (s m)) →
    O.le (K.mul (cb K (tw K)) (sl K (fun m => cb K (s m)) (flat f J))) (K.mul (K.mul (cN K 26) (cb K (cN K H))) (Hr K r J))
  | 0, _, _, _, _ => R2aAbs.leq K O _ _ (by
      show K.mul (cb K (tw K)) K.zero = K.mul (K.mul (cN K 26) (cb K (cN K H))) K.zero
      generalize cb K (tw K) = t
      generalize K.mul (cN K 26) (cb K (cN K H)) = b
      lib_ring)
  | J + 1, a, b, c, d => by
    have g : ∀ j, j < J → j < J + 1 := fun j hj => Nat.lt_succ_of_lt hj
    have p := shell K O s h1 H J hH (f J) (a J (Nat.lt_succ_self J)) (b J (Nat.lt_succ_self J)) (c J (Nat.lt_succ_self J)) (d J (Nat.lt_succ_self J)) (r J) (hr J) (r0 J)
    have q := shells h1 H hH f r hr r0 J (fun j hj => a j (g j hj)) (fun j hj => b j (g j hj)) (fun j hj => c j (g j hj)) (fun j hj => d j (g j hj))
    show O.le (K.mul (cb K (tw K)) (sl K (fun m => cb K (s m)) (f J ++ flat f J))) (K.mul _ (K.add (Hr K r J) (r J)))
    rw [sl_app]
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ p) (to_sub K O _ _ q)) ?_
    generalize sl K (fun m => cb K (s m)) (f J) = x
    generalize sl K (fun m => cb K (s m)) (flat f J) = y
    generalize K.mul (cN K 26) (cb K (cN K H)) = b
    generalize Hr K r J = u
    generalize r J = v
    generalize cb K (tw K) = t
    lib_ring

variable (A B C : Nat → R)

/-- **the sum over the box** -/
theorem box (h1 : O.le K.zero K.one) (k : Nat) (DA : Dir K O (2 ^ k) A) (DB : Dir K O (2 ^ k) B) (DC : Dir K O (2 ^ k) C)
    (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j))
    (s1 : ∀ j, j < 2 ^ k → ∀ m, m ∈ sh (en2 (2 ^ k)) (ms K A B C) j → K.mul m (K.mul (s m) (s m)) = K.one)
    (s0 : ∀ j, j < 2 ^ k → ∀ m, m ∈ sh (en2 (2 ^ k)) (ms K A B C) j → O.le K.zero (s m)) :
    O.le (sl K (fun m => cb K (s m)) (flat (sh (en2 (2 ^ k)) (ms K A B C)) (2 ^ k))) (K.mul (K.mul (cN K 26) (cb K (cN K (2 ^ k + 2 ^ k)))) (K.add K.one (cN K k))) := by
  have hH : 0 < 2 ^ k + 2 ^ k + (2 ^ k + 2 ^ k) := Nat.lt_of_lt_of_le (pos k) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have p := shells K O s h1 _ hH (sh (en2 (2 ^ k)) (ms K A B C)) r hr r0 (2 ^ k) (fun j _ => len_sh (en2 (2 ^ k)) (len_en2 (2 ^ k)) (ms K A B C) j)
    (fun j hj m hm => low K O A B C h1 (2 ^ k) DA DB DC j hj m hm) s1 s0
  have B0 : O.le K.zero (K.mul (cN K 26) (cb K (cN K (2 ^ k + 2 ^ k + (2 ^ k + 2 ^ k))))) := O.mul_nonneg _ _ (cN_nn K O h1 26) (cb_nn K O _ (cN_nn K O h1 _))
  have q := O.add_le_add _ _ _ _ p (O.mul_nonneg _ _ B0 (to_sub K O _ _ (har K O r h1 hr r0 k)))
  have t1 : O.le K.one (cb K (tw K)) := by
    have t : O.le K.one (tw K) := of_cert K O _ _ _ h1 (by
      unfold tw
      lib_ring)
    have c := cb_le K O _ _ h1 t
    have e : cb K K.one = K.one := by
      unfold cb
      lib_ring
    rw [e] at c
    exact c
  refine can K O (cb K (tw K)) _ _ t1 ?_
  refine of_cert K O _ _ _ (to_sub K O _ _ q) ?_
  have d : cN K (2 ^ k + 2 ^ k + (2 ^ k + 2 ^ k)) = K.mul (tw K) (cN K (2 ^ k + 2 ^ k)) := by
    rw [cN_add K (2 ^ k + 2 ^ k)]
    generalize cN K (2 ^ k + 2 ^ k) = n
    unfold tw
    lib_ring
  rw [d]
  generalize sl K (fun m => cb K (s m)) (flat (sh (en2 (2 ^ k)) (ms K A B C)) (2 ^ k)) = x
  generalize Hr K r (2 ^ k) = y
  generalize cN K (2 ^ k + 2 ^ k) = n
  generalize cN K 26 = c
  generalize cN K k = v
  generalize tw K = t
  unfold cb
  lib_ring

end TwLog
#print axioms TwLog.blk
#print axioms TwLog.two
#print axioms TwLog.pos
#print axioms TwLog.har
#print axioms TwLog.root
#print axioms TwLog.cb_nn
#print axioms TwLog.cb_le
#print axioms TwLog.one
#print axioms TwLog.shell
#print axioms TwLog.shells
#print axioms TwLog.box
