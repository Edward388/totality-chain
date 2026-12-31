/-
  ym/TwDrift — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 21): the cost in one mode when the flat background
  changes from one time to the next.
  d = (d_1, d_2, d_3) belongs to the first background and d + e to the second, m = |d|², m' = |d + e|², and t is transverse for d.  r s = 1, r, s ≥ 0.
    cl_a     |(d + e) × a|² ≤ (1 + s) |d × a|² + (1 + r) |e × a|²
    up, dn   **|(d + e) × t|² ≤ ((1 + s) m + (1 + r) |e|²) |t|²** and m |t|² ≤ (1 + s) |(d + e) × t|² + (1 + r) |e|² |t|²
    leak     the divergence of t for the second background has square at most |e|² |t|²
    proj     **t = t' + (d + e) c with t' transverse for d + e, |t'|² ≤ |t|² ≤ |t'|² + w |e|² |t|²**, w the inverse of m'
  So a step of the background costs in each mode only the ratio |e|² / m'.  The sum of these costs over the modes of a box, and its comparison with the
  kinetic term of the holonomies, are not made here; the backgrounds are flat and commute.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwSlice

namespace TwDrift

open YMChain QBinom UVRec GaussLoss GaussSum
open TwMode (Cx cm ca cn cc cq cxe cu cl dv ma lag tra tim)
open TwFour (rs)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem cq_nn (x : Cx R) : O.le K.zero (cq K x) := nn_add K O _ _ (TwistGap.sq0 K O _) (TwistGap.sq0 K O _)

theorem ma_nn (x y z : Cx R) : O.le K.zero (ma K x y z) := nn_add K O _ _ (cq_nn K O x) (nn_add K O _ _ (cq_nn K O y) (cq_nn K O z))

theorem cl_nn (d1 d2 d3 a1 a2 a3 : Cx R) : O.le K.zero (cl K d1 d2 d3 a1 a2 a3) :=
  nn_add K O _ _ (cq_nn K O _) (nn_add K O _ _ (cq_nn K O _) (cq_nn K O _))

/-- the square which is left -/
theorem yg_e (r s : R) (h : K.mul r s = K.one) (x y : Cx R) :
    K.add (K.add (K.mul (K.add K.one s) (cq K x)) (K.mul (K.add K.one r) (cq K y))) (K.neg (cq K (ca K x y))) = K.mul r (cq K (ca K (rs K s x) (cn K y))) := by
  cases x with
  | mk a b =>
    cases y with
    | mk c d =>
      dsimp only [cq, ca, cn, rs]
      have e : K.mul r (K.add (K.mul (K.add (K.mul s a) (K.neg c)) (K.add (K.mul s a) (K.neg c))) (K.mul (K.add (K.mul s b) (K.neg d)) (K.add (K.mul s b) (K.neg d)))) =
          K.add (K.add (K.mul (K.mul r s) (K.mul s (K.add (K.mul a a) (K.mul b b)))) (K.mul r (K.add (K.mul c c) (K.mul d d))))
            (K.neg (K.mul (K.mul r s) (K.add (K.add (K.mul a c) (K.mul a c)) (K.add (K.mul b d) (K.mul b d))))) := by lib_ring
      rw [e, h]
      lib_ring

theorem yg (r s : R) (h : K.mul r s = K.one) (r0 : O.le K.zero r) (x y : Cx R) :
    O.le (cq K (ca K x y)) (K.add (K.mul (K.add K.one s) (cq K x)) (K.mul (K.add K.one r) (cq K y))) :=
  of_cert K O _ _ _ (O.mul_nonneg _ _ r0 (cq_nn K O _)) (yg_e K r s h x y)

theorem ad3 (x y z a b c a' b' c' p q : R) (h1 : O.le x (K.add (K.mul p a) (K.mul q a'))) (h2 : O.le y (K.add (K.mul p b) (K.mul q b')))
    (h3 : O.le z (K.add (K.mul p c) (K.mul q c'))) : O.le (K.add x (K.add y z)) (K.add (K.mul p (K.add a (K.add b c))) (K.mul q (K.add a' (K.add b' c')))) :=
  of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ h1) (nn_add K O _ _ (to_sub K O _ _ h2) (to_sub K O _ _ h3))) (by lib_ring)

theorem cu_a (d d' e e' a a' : Cx R) : cu K (ca K d e) (ca K d' e') a a' = ca K (cu K d d' a a') (cu K e e' a a') := by
  cases d
  cases d'
  cases e
  cases e'
  cases a
  cases a'
  apply cxe
  · dsimp only [cu, ca, cn, cm]
    lib_ring
  · dsimp only [cu, ca, cn, cm]
    lib_ring

section
variable (d1 d2 d3 e1 e2 e3 a1 a2 a3 : Cx R)

/-- **the curl for the sum of two backgrounds** -/
theorem cl_a (r s : R) (h : K.mul r s = K.one) (r0 : O.le K.zero r) : O.le (cl K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) a1 a2 a3)
    (K.add (K.mul (K.add K.one s) (cl K d1 d2 d3 a1 a2 a3)) (K.mul (K.add K.one r) (cl K e1 e2 e3 a1 a2 a3))) := by
  unfold cl
  rw [cu_a, cu_a, cu_a]
  exact ad3 K O _ _ _ _ _ _ _ _ _ _ _ (yg K O r s h r0 _ _) (yg K O r s h r0 _ _) (yg K O r s h r0 _ _)

theorem cl_b : O.le (cl K e1 e2 e3 a1 a2 a3) (K.mul (ma K e1 e2 e3) (ma K a1 a2 a3)) := by
  rw [← lag K e1 e2 e3 a1 a2 a3]
  exact of_cert K O _ _ _ (cq_nn K O (dv K e1 e2 e3 a1 a2 a3)) (by lib_ring)

theorem dv_b : O.le (cq K (dv K e1 e2 e3 a1 a2 a3)) (K.mul (ma K e1 e2 e3) (ma K a1 a2 a3)) := by
  rw [← lag K e1 e2 e3 a1 a2 a3]
  exact of_cert K O _ _ _ (cl_nn K O e1 e2 e3 a1 a2 a3) (by lib_ring)

theorem on (h1 : O.le K.zero K.one) (r : R) (r0 : O.le K.zero r) : O.le K.zero (K.add K.one r) := nn_add K O _ _ h1 r0

theorem st (p q x y z : R) (q0 : O.le K.zero q) (h : O.le x (K.add p (K.mul q y))) (k : O.le y z) : O.le x (K.add p (K.mul q z)) :=
  of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ h) (O.mul_nonneg _ _ q0 (to_sub K O _ _ k))) (by lib_ring)

variable (h : dv K d1 d2 d3 a1 a2 a3 = ⟨K.zero, K.zero⟩)

include h in
/-- **the curl of a transverse field in the next background, from above** -/
theorem up (h1 : O.le K.zero K.one) (r s : R) (hr : K.mul r s = K.one) (r0 : O.le K.zero r) : O.le (cl K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) a1 a2 a3)
    (K.mul (K.add (K.mul (K.add K.one s) (ma K d1 d2 d3)) (K.mul (K.add K.one r) (ma K e1 e2 e3))) (ma K a1 a2 a3)) := by
  have u := st K O _ _ _ _ _ (on K O h1 r r0) (cl_a K O d1 d2 d3 e1 e2 e3 a1 a2 a3 r s hr r0) (cl_b K O e1 e2 e3 a1 a2 a3)
  rw [tra K d1 d2 d3 a1 a2 a3 h] at u
  refine of_cert K O _ _ _ (to_sub K O _ _ u) ?_
  generalize cl K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) a1 a2 a3 = x
  generalize ma K d1 d2 d3 = m
  generalize ma K e1 e2 e3 = n
  generalize ma K a1 a2 a3 = y
  lib_ring

theorem ca_n (d e : Cx R) : ca K (ca K d e) (cn K e) = d := by
  cases d
  cases e
  apply cxe
  · dsimp only [ca, cn]
    lib_ring
  · dsimp only [ca, cn]
    lib_ring

theorem cq_n (e : Cx R) : cq K (cn K e) = cq K e := by
  cases e
  dsimp only [cq, cn]
  lib_ring

include h in
/-- **from below** -/
theorem dn (h1 : O.le K.zero K.one) (r s : R) (hr : K.mul r s = K.one) (r0 : O.le K.zero r) : O.le (K.mul (ma K d1 d2 d3) (ma K a1 a2 a3))
    (K.add (K.mul (K.add K.one s) (cl K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) a1 a2 a3)) (K.mul (K.add K.one r) (K.mul (ma K e1 e2 e3) (ma K a1 a2 a3)))) := by
  have u := st K O _ _ _ _ _ (on K O h1 r r0) (cl_a K O (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) (cn K e1) (cn K e2) (cn K e3) a1 a2 a3 r s hr r0)
    (cl_b K O (cn K e1) (cn K e2) (cn K e3) a1 a2 a3)
  have n : ma K (cn K e1) (cn K e2) (cn K e3) = ma K e1 e2 e3 := by
    unfold ma
    rw [cq_n, cq_n, cq_n]
  rw [ca_n, ca_n, ca_n, tra K d1 d2 d3 a1 a2 a3 h, n] at u
  exact u

theorem dv_s : dv K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) a1 a2 a3 = ca K (dv K d1 d2 d3 a1 a2 a3) (dv K e1 e2 e3 a1 a2 a3) := by
  have c : ∀ d e a : Cx R, cm K (cc K (ca K d e)) a = ca K (cm K (cc K d) a) (cm K (cc K e) a) := fun d e a => by
    cases d
    cases e
    cases a
    apply cxe
    · dsimp only [ca, cc, cm]
      lib_ring
    · dsimp only [ca, cc, cm]
      lib_ring
  have q : ∀ x y z x' y' z' : Cx R, ca K (ca K (ca K x x') (ca K y y')) (ca K z z') = ca K (ca K (ca K x y) z) (ca K (ca K x' y') z') := fun x y z x' y' z' => by
    apply cxe
    · dsimp only [ca]
      lib_ring
    · dsimp only [ca]
      lib_ring
  unfold dv
  rw [c, c, c, q]

include h in
theorem dv_t : dv K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) a1 a2 a3 = dv K e1 e2 e3 a1 a2 a3 := by
  rw [dv_s, h]
  generalize dv K e1 e2 e3 a1 a2 a3 = x
  cases x
  apply cxe
  · dsimp only [ca]
    lib_ring
  · dsimp only [ca]
    lib_ring

include h in
/-- **what a transverse field loses to the longitudinal direction** -/
theorem leak : O.le (cq K (dv K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) a1 a2 a3)) (K.mul (ma K e1 e2 e3) (ma K a1 a2 a3)) := by
  rw [dv_t K d1 d2 d3 e1 e2 e3 a1 a2 a3 h]
  exact dv_b K O e1 e2 e3 a1 a2 a3

theorem cq_rs (w : R) (x : Cx R) : cq K (rs K w x) = K.mul (K.mul w w) (cq K x) := by
  cases x
  dsimp only [cq, rs]
  lib_ring

include h in
/-- **the transverse part for the next background** -/
theorem proj (w : R) (hw : K.mul (ma K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3)) w = K.one) (w0 : O.le K.zero w) : ∃ t1 t2 t3 c : Cx R,
    dv K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) t1 t2 t3 = ⟨K.zero, K.zero⟩ ∧
    a1 = ca K t1 (cm K (ca K d1 e1) c) ∧ a2 = ca K t2 (cm K (ca K d2 e2) c) ∧ a3 = ca K t3 (cm K (ca K d3 e3) c) ∧
    O.le (ma K t1 t2 t3) (ma K a1 a2 a3) ∧
    O.le (ma K a1 a2 a3) (K.add (ma K t1 t2 t3) (K.mul (K.mul w (ma K e1 e2 e3)) (ma K a1 a2 a3))) := by
  obtain ⟨t1, t2, t3, c, z, h1, h2, h3, hc⟩ := TwSlice.dec K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) w hw a1 a2 a3
  have l := leak K O d1 d2 d3 e1 e2 e3 a1 a2 a3 h
  have s : ma K a1 a2 a3 = K.add (ma K t1 t2 t3) (K.mul (ma K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3)) (cq K c)) := by
    have s0 := tim K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) t1 t2 t3 c z
    rw [← h1, ← h2, ← h3] at s0
    exact s0
  have g : K.mul (ma K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3)) (cq K c) = K.mul w (cq K (dv K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) a1 a2 a3)) := by
    rw [hc, cq_rs]
    revert hw
    generalize ma K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) = m
    generalize cq K (dv K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) a1 a2 a3) = q
    intro hw
    have e : K.mul m (K.mul (K.mul w w) q) = K.mul (K.mul m w) (K.mul w q) := by lib_ring
    rw [e, hw]
    lib_ring
  refine ⟨t1, t2, t3, c, z, h1, h2, h3, ?_, ?_⟩
  · refine of_cert K O _ _ _ (O.mul_nonneg _ _ (ma_nn K O (ca K d1 e1) (ca K d2 e2) (ca K d3 e3)) (cq_nn K O c)) ?_
    rw [s]
    generalize ma K t1 t2 t3 = x
    generalize K.mul (ma K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3)) (cq K c) = y
    lib_ring
  · rw [g] at s
    revert s l
    generalize cq K (dv K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) a1 a2 a3) = q
    generalize ma K t1 t2 t3 = x
    generalize ma K e1 e2 e3 = n
    generalize ma K a1 a2 a3 = y
    intro l s
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ w0 (to_sub K O _ _ l)) ?_
    have e : K.add (K.add x (K.mul (K.mul w n) y)) (K.neg (K.add x (K.mul w q))) = K.mul w (K.add (K.mul n y) (K.neg q)) := by lib_ring
    rw [← s] at e
    exact e
end

end TwDrift
#print axioms TwDrift.cq_nn
#print axioms TwDrift.ma_nn
#print axioms TwDrift.cl_nn
#print axioms TwDrift.yg_e
#print axioms TwDrift.yg
#print axioms TwDrift.ad3
#print axioms TwDrift.cu_a
#print axioms TwDrift.cl_a
#print axioms TwDrift.cl_b
#print axioms TwDrift.dv_b
#print axioms TwDrift.on
#print axioms TwDrift.st
#print axioms TwDrift.up
#print axioms TwDrift.ca_n
#print axioms TwDrift.cq_n
#print axioms TwDrift.dn
#print axioms TwDrift.dv_s
#print axioms TwDrift.dv_t
#print axioms TwDrift.leak
#print axioms TwDrift.cq_rs
#print axioms TwDrift.proj
