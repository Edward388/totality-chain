/-
  ym/PlaqMove — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 16): the second difference of a spatial plaquette of SU(2)
  when all its links are moved to the two sides.
  A word is a product a_1 g_1 a_2 g_2 … b of unit quaternions; P is the word without the g_i, P⁺ with them, P⁻ with the inverses g_i*.
  t bounds the displacements: 1 − re g ≤ t², |vector part of g|² ≤ t².
    Nb x a    |x| ≤ a, written |x|² ≤ a², a ≥ 0;  nb_add, nb_mul: the triangle inequality and products
    word      after k displacements |P⁺ + P⁻ − 2P| ≤ k (k+1) t² and |P⁺ − P⁻| ≤ 2 k t
    move      **re P⁺ + re P⁻ ≥ 2 re P − k (k+1) t²**, for a plaquette k = 4: the cost is at most 20 t², whatever the configuration
  Together with ym/StepCost this is the step condition of ym/PathShift for the whole action, with a cost that does not see the
  configuration (the assembly for a lattice is not in this file).  Rt, that squares determine nonnegative numbers, holds in ordered fields
  (PathShift.rt_f).  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.StepCost
import ym.QuadLow

namespace PlaqMove

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def Nb (x : H4 R) (a : R) : Prop := O.le K.zero a ∧ O.le (qn K x) (K.mul a a)

theorem w_sq (q : H4 R) : O.le (K.mul q.w q.w) (qn K q) := of_cert K O _ _ _ (nr0 K O q.v) (by
  unfold qn
  generalize nr K q.v = n
  generalize q.w = w
  lib_ring)

/-- the inner product -/
def ip (x y : H4 R) : R := (qm K (qc K x) y).w

theorem qn_add (x y : H4 R) : qn K (qa K x y) = K.add (K.add (qn K x) (qn K y)) (K.add (ip K x y) (ip K x y)) := by
  cases x with | mk a v =>
  cases v
  cases y with | mk b u =>
  cases u
  dsimp only [qn, qa, ip, qm, qc, nr, dot, ad, ng]
  lib_ring

variable (rt : Rt K O)

include rt in
theorem w_le (x : H4 R) (a : R) (h : Nb K O x a) : O.le x.w a := rt _ _ h.1 (O.le_trans _ _ _ (w_sq K O x) h.2)

theorem mul_sq (p q a b : R) (p0 : O.le K.zero p) (b0 : O.le K.zero b) (h : O.le p a) (h' : O.le q b) : O.le (K.mul p q) (K.mul a b) :=
  of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (to_sub K O _ _ h) b0) (O.mul_nonneg _ _ p0 (to_sub K O _ _ h'))) (by lib_ring)

theorem nb_mul (x y : H4 R) (a b : R) (h : Nb K O x a) (h' : Nb K O y b) : Nb K O (qm K x y) (K.mul a b) := by
  refine ⟨O.mul_nonneg _ _ h.1 h'.1, ?_⟩
  rw [qn_mul]
  have m := mul_sq K O _ _ _ _ (qn0 K O x) (sq0 K O b) h.2 h'.2
  have e : K.mul (K.mul a a) (K.mul b b) = K.mul (K.mul a b) (K.mul a b) := by lib_ring
  rw [e] at m
  exact m

theorem nb_qc (x : H4 R) (a : R) (h : Nb K O x a) : Nb K O (qc K x) a := ⟨h.1, by
  rw [qn_qc]
  exact h.2⟩

include rt in
/-- **the triangle inequality** -/
theorem nb_add (x y : H4 R) (a b : R) (h : Nb K O x a) (h' : Nb K O y b) : Nb K O (qa K x y) (K.add a b) := by
  refine ⟨nn_add K O _ _ h.1 h'.1, ?_⟩
  have i : O.le (ip K x y) (K.mul a b) := w_le K O rt _ _ (nb_mul K O _ _ _ _ (nb_qc K O x a h) h')
  rw [qn_add]
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ h.2) (to_sub K O _ _ h'.2)) (nn_add K O _ _ (to_sub K O _ _ i) (to_sub K O _ _ i))) ?_
  generalize ip K x y = z
  generalize qn K x = p
  generalize qn K y = q
  lib_ring

theorem nb_one (h1 : O.le K.zero K.one) (q : H4 R) (h : qn K q = K.one) : Nb K O q K.one := ⟨h1, by
  rw [h, K.one_mul]
  exact O.le_refl _⟩

/-- a real number as a quaternion, and the vector part -/
def rl (c : R) : H4 R := ⟨c, ⟨K.zero, K.zero, K.zero⟩⟩
def vc (g : H4 R) : H4 R := ⟨K.zero, g.v⟩

theorem qn_rl (c : R) : qn K (rl K c) = K.mul c c := by
  dsimp only [qn, rl, nr, dot]
  lib_ring

theorem qn_vc (g : H4 R) : qn K (vc K g) = nr K g.v := by
  dsimp only [qn, vc]
  generalize nr K g.v = n
  lib_ring

/-- the second and first differences of three quaternions -/
def E2 (P A B : H4 R) : H4 R := qa K (qa K A B) (qm K (rl K (K.neg (K.add K.one K.one))) P)
def D1 (A B : H4 R) : H4 R := qa K A (qg K B)

theorem E2_mul (P A B a : H4 R) : E2 K (qm K P a) (qm K A a) (qm K B a) = qm K (E2 K P A B) a := by
  apply h4_ext <;>
  · cases P with | mk p0 p =>
    cases p
    cases A with | mk a0 u =>
    cases u
    cases B with | mk b0 v =>
    cases v
    cases a with | mk c0 w =>
    cases w
    dsimp only [E2, rl, qa, qm, dot, cr, ad, sc, ng]
    lib_ring

theorem D1_mul (A B a : H4 R) : D1 K (qm K A a) (qm K B a) = qm K (D1 K A B) a := by
  apply h4_ext <;>
  · cases A with | mk a0 u =>
    cases u
    cases B with | mk b0 v =>
    cases v
    cases a with | mk c0 w =>
    cases w
    dsimp only [D1, qa, qg, qm, dot, cr, ad, sc, ng]
    lib_ring

/-- **one displacement** -/
theorem E2_g (P A B g : H4 R) : E2 K P (qm K A g) (qm K B (qc K g)) =
    qa K (qa K (qm K (E2 K P A B) (rl K g.w)) (qm K (rl K (K.add (K.add K.one (K.neg g.w)) (K.add K.one (K.neg g.w)))) (qg K P))) (qm K (D1 K A B) (vc K g)) := by
  apply h4_ext <;>
  · cases P with | mk p0 p =>
    cases p
    cases A with | mk a0 u =>
    cases u
    cases B with | mk b0 v =>
    cases v
    cases g with | mk c0 w =>
    cases w
    dsimp only [E2, D1, vc, rl, qa, qg, qc, qm, dot, cr, ad, sc, ng]
    lib_ring

theorem D1_g (A B g : H4 R) : D1 K (qm K A g) (qm K B (qc K g)) = qa K (qm K (D1 K A B) (rl K g.w)) (qm K (qa K A B) (vc K g)) := by
  apply h4_ext <;>
  · cases A with | mk a0 u =>
    cases u
    cases B with | mk b0 v =>
    cases v
    cases g with | mk c0 w =>
    cases w
    dsimp only [D1, vc, rl, qa, qg, qc, qm, dot, cr, ad, sc, ng]
    lib_ring

/-- a small displacement -/
structure Dp (t : R) (g : H4 R) : Prop where
  un : qn K g = K.one
  re : O.le (K.add K.one (K.neg g.w)) (K.mul t t)
  ve : O.le (nr K g.v) (K.mul t t)

/-- the three words -/
def wP : List (H4 R × H4 R) → H4 R
  | [] => qo K
  | x :: l => qm K (wP l) x.1
def wA : List (H4 R × H4 R) → H4 R
  | [] => qo K
  | x :: l => qm K (qm K (wA l) x.1) x.2
def wB : List (H4 R × H4 R) → H4 R
  | [] => qo K
  | x :: l => qm K (qm K (wB l) x.1) (qc K x.2)

theorem qo1 : qn K (qo K) = K.one := by
  dsimp only [qn, qo, nr, dot]
  lib_ring

include rt in
/-- **the first and second differences of a word** -/
theorem word (h1 : O.le K.zero K.one) (t : R) (t0 : O.le K.zero t) : ∀ l : List (H4 R × H4 R), (∀ x, x ∈ l → qn K x.1 = K.one ∧ Dp K O t x.2) →
    (qn K (wP K l) = K.one ∧ qn K (wA K l) = K.one ∧ qn K (wB K l) = K.one) ∧
    Nb K O (E2 K (wP K l) (wA K l) (wB K l)) (K.mul (cN K (l.length * (l.length + 1))) (K.mul t t)) ∧
    Nb K O (D1 K (wA K l) (wB K l)) (K.mul (cN K (l.length + l.length)) t)
  | [], _ => by
    refine ⟨⟨qo1 K, qo1 K, qo1 K⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show O.le K.zero (K.mul K.zero (K.mul t t))
      exact O.mul_nonneg _ _ (O.le_refl _) (sq0 K O t)
    · refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
      show K.add (K.mul (K.mul K.zero (K.mul t t)) (K.mul K.zero (K.mul t t))) (K.neg (qn K (E2 K (qo K) (qo K) (qo K)))) = K.zero
      dsimp only [E2, rl, qn, nr, qo, qa, qm, dot, cr, ad, sc]
      lib_ring
    · show O.le K.zero (K.mul K.zero t)
      exact O.mul_nonneg _ _ (O.le_refl _) t0
    · refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
      show K.add (K.mul (K.mul K.zero t) (K.mul K.zero t)) (K.neg (qn K (D1 K (qo K) (qo K)))) = K.zero
      dsimp only [D1, qg, qn, nr, qo, qa, dot, ad, ng]
      lib_ring
  | x :: l, h => by
    obtain ⟨⟨p1, a1, b1⟩, e, d⟩ := word h1 t t0 l (fun y hy => h y (List.Mem.tail _ hy))
    obtain ⟨u, g⟩ := h x (List.Mem.head _)
    have ug : qn K (qc K x.2) = K.one := by
      rw [qn_qc]
      exact g.un
    have p2 := un_mul K _ _ p1 u
    have a2 := un_mul K _ _ a1 u
    have b2 := un_mul K _ _ b1 u
    refine ⟨⟨p2, un_mul K _ _ a2 g.un, un_mul K _ _ b2 ug⟩, ?_, ?_⟩
    · have e' := nb_mul K O _ _ _ _ e (nb_one K O h1 x.1 u)
      rw [← E2_mul] at e'
      have d' := nb_mul K O _ _ _ _ d (nb_one K O h1 x.1 u)
      rw [← D1_mul] at d'
      have c1 : Nb K O (rl K x.2.w) K.one := ⟨h1, by
        rw [qn_rl, K.one_mul, ← g.un]
        exact w_sq K O x.2⟩
      have r0 := to_sub K O _ _ (StepCost.re_le K O h1 x.2 g.un)
      have r1 := to_sub K O _ _ g.re
      have c2 : Nb K O (rl K (K.add (K.add K.one (K.neg x.2.w)) (K.add K.one (K.neg x.2.w)))) (K.add (K.mul t t) (K.mul t t)) := by
        refine ⟨nn_add K O _ _ (sq0 K O t) (sq0 K O t), ?_⟩
        rw [qn_rl]
        have s := nn_add K O _ _ r0 r0
        have m : O.le (K.add (K.add K.one (K.neg x.2.w)) (K.add K.one (K.neg x.2.w))) (K.add (K.mul t t) (K.mul t t)) :=
          of_cert K O _ _ _ (nn_add K O _ _ r1 r1) (by
            generalize K.add K.one (K.neg x.2.w) = z
            lib_ring)
        exact mul_sq K O _ _ _ _ s (nn_add K O _ _ (sq0 K O t) (sq0 K O t)) m m
      have np : Nb K O (qg K (qm K (wP K l) x.1)) K.one := nb_one K O h1 _ (by
        rw [QuadLow.qg_qn]
        exact p2)
      have c3 : Nb K O (vc K x.2) t := ⟨t0, by
        rw [qn_vc]
        exact g.ve⟩
      have r := nb_add K O rt _ _ _ _ (nb_add K O rt _ _ _ _ (nb_mul K O _ _ _ _ e' c1) (nb_mul K O _ _ _ _ c2 np)) (nb_mul K O _ _ _ _ d' c3)
      rw [← E2_g] at r
      have q : K.add (K.add (K.mul (K.mul (K.mul (cN K (l.length * (l.length + 1))) (K.mul t t)) K.one) K.one) (K.mul (K.add (K.mul t t) (K.mul t t)) K.one))
          (K.mul (K.mul (K.mul (cN K (l.length + l.length)) t) K.one) t) = K.mul (cN K ((l.length + 1) * (l.length + 1 + 1))) (K.mul t t) := by
        have i : (l.length + 1) * (l.length + 1 + 1) = l.length * (l.length + 1) + (l.length + l.length) + 1 + 1 := by lib_nat
        rw [i, SU2Char.cN_add K (l.length * (l.length + 1) + (l.length + l.length) + 1) 1, SU2Char.cN_add K (l.length * (l.length + 1) + (l.length + l.length)) 1,
          SU2Char.cN_add K (l.length * (l.length + 1)) (l.length + l.length), show cN K 1 = K.one from SU2CharExp.cN_one K]
        generalize cN K (l.length * (l.length + 1)) = y
        generalize cN K (l.length + l.length) = z
        lib_ring
      rw [q] at r
      exact r
    · have d' := nb_mul K O _ _ _ _ d (nb_one K O h1 x.1 u)
      rw [← D1_mul] at d'
      have c1 : Nb K O (rl K x.2.w) K.one := ⟨h1, by
        rw [qn_rl, K.one_mul, ← g.un]
        exact w_sq K O x.2⟩
      have c3 : Nb K O (vc K x.2) t := ⟨t0, by
        rw [qn_vc]
        exact g.ve⟩
      have s := nb_add K O rt _ _ _ _ (nb_one K O h1 _ a2) (nb_one K O h1 _ b2)
      have r := nb_add K O rt _ _ _ _ (nb_mul K O _ _ _ _ d' c1) (nb_mul K O _ _ _ _ s c3)
      rw [← D1_g] at r
      have q : K.add (K.mul (K.mul (K.mul (cN K (l.length + l.length)) t) K.one) K.one) (K.mul (K.add K.one K.one) t) = K.mul (cN K (l.length + 1 + (l.length + 1))) t := by
        have i : l.length + 1 + (l.length + 1) = l.length + l.length + 1 + 1 := by lib_nat
        rw [i, SU2Char.cN_add K (l.length + l.length + 1) 1, SU2Char.cN_add K (l.length + l.length) 1, show cN K 1 = K.one from SU2CharExp.cN_one K]
        generalize cN K (l.length + l.length) = z
        lib_ring
      rw [q] at r
      exact r

include rt in
/-- **the cost of moving a plaquette**, with a last factor b -/
theorem move (h1 : O.le K.zero K.one) (t : R) (t0 : O.le K.zero t) (l : List (H4 R × H4 R)) (h : ∀ x, x ∈ l → qn K x.1 = K.one ∧ Dp K O t x.2) (b : H4 R) (hb : qn K b = K.one) :
    O.le (K.add (K.add (qm K (wP K l) b).w (qm K (wP K l) b).w) (K.neg (K.mul (cN K (l.length * (l.length + 1))) (K.mul t t))))
      (K.add (qm K (wA K l) b).w (qm K (wB K l) b).w) := by
  have e := nb_mul K O _ _ _ _ (word K O rt h1 t t0 l h).2.1 (nb_one K O h1 b hb)
  rw [← E2_mul] at e
  have n : Nb K O (qg K (E2 K (qm K (wP K l) b) (qm K (wA K l) b) (qm K (wB K l) b))) (K.mul (K.mul (cN K (l.length * (l.length + 1))) (K.mul t t)) K.one) := ⟨e.1, by
    rw [QuadLow.qg_qn]
    exact e.2⟩
  have m := to_sub K O _ _ (w_le K O rt _ _ n)
  refine of_cert K O _ _ _ m ?_
  have z : (qg K (E2 K (qm K (wP K l) b) (qm K (wA K l) b) (qm K (wB K l) b))).w =
      K.neg (K.add (K.add (qm K (wA K l) b).w (qm K (wB K l) b).w) (K.neg (K.add (qm K (wP K l) b).w (qm K (wP K l) b).w))) := by
    generalize qm K (wP K l) b = x
    generalize qm K (wA K l) b = y
    generalize qm K (wB K l) b = z
    dsimp only [E2, rl, qg, qa, qm, dot]
    lib_ring
  rw [z]
  generalize (qm K (wP K l) b).w = x
  generalize (qm K (wA K l) b).w = y
  generalize (qm K (wB K l) b).w = z
  generalize K.mul (cN K (l.length * (l.length + 1))) (K.mul t t) = u
  lib_ring

end PlaqMove

#print axioms PlaqMove.nb_add
#print axioms PlaqMove.E2_g
#print axioms PlaqMove.word
#print axioms PlaqMove.move
