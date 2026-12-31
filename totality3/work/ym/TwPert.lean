/-
  ym/TwPert — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 46): the chords 2 sin of the phases in place of the
  phases, for one mode of the sum of ym/TwGrow.
  θ is the vector of the phases, a_i = c_i θ_i with 1 − κ ≤ c_i ≤ 1, T = |θ|, S = |a|, W = 1/S⁵, W_0 = 1/T⁵, E = |e|², 2 κ ≤ 1.
    nrm      (1 − κ)² T² ≤ S² ≤ T²
    len      (1 − κ) T ≤ S ≤ T, and T ≤ (1 + 2 κ) S
    ips      (a·e)² ≤ (θ·e)² + 3 κ T² E
    ntp      nt(a) ≥ nt(θ) − κ (2 α + 3 (α + β)) T² E
    pert     **W nt(a) ≥ W_0 (nt(θ) − κ (2 α + (3 + 62)(α + β)) T² E)**
  For the sine κ is of the size |θ|², so the error of a mode is of the size E/|θ| against the main term E/|θ|³; the sum of the errors over the modes and
  that value of κ are not proved here.  Over every ordered commutative ring; the inverses of T and κ are hypotheses.  Lean 4 core only, no axioms.
-/
import ym.TwMode2

namespace TwPert

open YMChain QBinom UVRec GaussLoss
open TwAng (ip sq3 nt)
open TwGroup (pw mul2)
open TwWgt (tn tn0)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (h1 : O.le K.zero K.one)
variable (κ : R) (k0 : O.le K.zero κ) (k1 : O.le (K.mul (tw K) κ) K.one)

include h1 k0 k1 in
theorem kl : O.le κ K.one := O.le_trans _ _ _ (of_cert K O _ _ _ k0 (by
  unfold tw
  lib_ring)) k1

/-- 1 − κ ≤ c ≤ 1 -/
def Nr (c : R) : Prop := O.le (K.add K.one (K.neg κ)) c ∧ O.le c K.one

include h1 k0 k1 in
theorem c_sq (c : R) (h : Nr K O κ c) : O.le (K.mul (K.add K.one (K.neg κ)) (K.add K.one (K.neg κ))) (K.mul c c) ∧ O.le (K.mul c c) K.one ∧
    O.le (K.mul (K.add K.one (K.neg c)) (K.add K.one (K.neg c))) (K.mul κ κ) := by
  have a0 := to_sub K O _ _ (kl K O h1 κ k0 k1)
  have c0 := O.le_trans _ _ _ a0 h.1
  refine ⟨mul2 K O _ _ _ _ a0 a0 h.1 h.1, O.le_trans _ _ _ (mul2 K O _ _ _ _ c0 c0 h.2 h.2) (R2aAbs.leq K O _ _ (by lib_ring)), ?_⟩
  have b0 := to_sub K O _ _ h.2
  have b : O.le (K.add K.one (K.neg c)) κ := of_cert K O _ _ _ (to_sub K O _ _ h.1) (by lib_ring)
  exact mul2 K O _ _ _ _ b0 b0 b b

variable (x y z c1 c2 c3 : R) (n1 : Nr K O κ c1) (n2 : Nr K O κ c2) (n3 : Nr K O κ c3)

include h1 k0 k1 n1 n2 n3 in
/-- **the length of the chords** -/
theorem nrm : O.le (K.mul (K.mul (K.add K.one (K.neg κ)) (K.add K.one (K.neg κ))) (sq3 K x y z)) (sq3 K (K.mul c1 x) (K.mul c2 y) (K.mul c3 z)) ∧
    O.le (sq3 K (K.mul c1 x) (K.mul c2 y) (K.mul c3 z)) (sq3 K x y z) := by
  obtain ⟨l1, u1, _⟩ := c_sq K O h1 κ k0 k1 c1 n1
  obtain ⟨l2, u2, _⟩ := c_sq K O h1 κ k0 k1 c2 n2
  obtain ⟨l3, u3, _⟩ := c_sq K O h1 κ k0 k1 c3 n3
  have x2 := TwistGap.sq0 K O x
  have y2 := TwistGap.sq0 K O y
  have z2 := TwistGap.sq0 K O z
  refine ⟨of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ x2 (to_sub K O _ _ l1)) (nn_add K O _ _ (O.mul_nonneg _ _ y2 (to_sub K O _ _ l2)) (O.mul_nonneg _ _ z2 (to_sub K O _ _ l3)))) ?_,
    of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ x2 (to_sub K O _ _ u1)) (nn_add K O _ _ (O.mul_nonneg _ _ y2 (to_sub K O _ _ u2)) (O.mul_nonneg _ _ z2 (to_sub K O _ _ u3)))) ?_⟩
  · unfold sq3
    lib_ring
  · unfold sq3
    lib_ring

section
variable (S T i : R) (S0 : O.le K.zero S) (T0 : O.le K.zero T) (i0 : O.le K.zero i) (hi : K.mul i T = K.one)

include h1 k0 k1 S0 T0 i0 hi in
/-- **from squares to lengths** -/
theorem len (lo : O.le (K.mul (K.mul (K.add K.one (K.neg κ)) (K.add K.one (K.neg κ))) (K.mul T T)) (K.mul S S)) (up : O.le (K.mul S S) (K.mul T T)) :
    O.le (K.mul (K.add K.one (K.neg κ)) T) S ∧ O.le S T := by
  have a0 := to_sub K O _ _ (kl K O h1 κ k0 k1)
  refine ⟨?_, ?_⟩
  · cases O.le_total (K.mul (K.add K.one (K.neg κ)) T) S with
    | inl g => exact g
    | inr g =>
      have d0 := to_sub K O _ _ g
      have p := O.mul_nonneg _ _ i0 (nn_add K O _ _ (to_sub K O _ _ lo) (O.mul_nonneg _ _ d0 S0))
      have q := O.mul_nonneg _ _ d0 (to_sub K O _ _ k1)
      refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ p p) q) ?_
      have e : K.mul i (K.add (K.add (K.mul S S) (K.neg (K.mul (K.mul (K.add K.one (K.neg κ)) (K.add K.one (K.neg κ))) (K.mul T T)))) (K.mul (K.add (K.mul (K.add K.one (K.neg κ)) T) (K.neg S)) S)) =
          K.neg (K.mul (K.mul i T) (K.mul (K.add K.one (K.neg κ)) (K.add (K.mul (K.add K.one (K.neg κ)) T) (K.neg S)))) := by
        generalize K.add K.one (K.neg κ) = m
        lib_ring
      rw [e, hi]
      unfold tw
      lib_ring
  · cases O.le_total S T with
    | inl g => exact g
    | inr g =>
      have d0 := to_sub K O _ _ g
      have p := O.mul_nonneg _ _ i0 (nn_add K O _ _ (to_sub K O _ _ up) (O.mul_nonneg _ _ d0 S0))
      refine of_cert K O _ _ _ p ?_
      have e : K.mul i (K.add (K.add (K.mul T T) (K.neg (K.mul S S))) (K.mul (K.add S (K.neg T)) S)) = K.mul (K.mul i T) (K.add T (K.neg S)) := by lib_ring
      rw [e, hi]
      lib_ring

include h1 k0 k1 T0 in
theorem len2 (lo : O.le (K.mul (K.add K.one (K.neg κ)) T) S) : O.le T (K.mul (K.add K.one (K.mul (tw K) κ)) S) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have p := O.mul_nonneg _ _ (nn_add K O _ _ h1 (O.mul_nonneg _ _ t0 k0)) (to_sub K O _ _ lo)
  have q := O.mul_nonneg _ _ (O.mul_nonneg _ _ k0 T0) (to_sub K O _ _ k1)
  refine of_cert K O _ _ _ (nn_add K O _ _ p q) ?_
  unfold tw
  lib_ring
end

variable (e1 e2 e3 lam : R) (hl : K.mul κ lam = K.one) (l0 : O.le K.zero lam)

include h1 k0 k1 n1 n2 n3 hl l0 in
/-- **the part along the chords** -/
theorem ips : O.le (ip K e1 e2 e3 (K.mul c1 x) (K.mul c2 y) (K.mul c3 z)) (K.add (ip K e1 e2 e3 x y z) (K.mul (K.mul (K.add K.one (tw K)) κ) (K.mul (sq3 K x y z) (sq3 K e1 e2 e3)))) := by
  obtain ⟨_, _, u1⟩ := c_sq K O h1 κ k0 k1 c1 n1
  obtain ⟨_, _, u2⟩ := c_sq K O h1 κ k0 k1 c2 n2
  obtain ⟨_, _, u3⟩ := c_sq K O h1 κ k0 k1 c3 n3
  have E0 : O.le K.zero (sq3 K e1 e2 e3) := nn_add K O _ _ (TwistGap.sq0 K O e1) (nn_add K O _ _ (TwistGap.sq0 K O e2) (TwistGap.sq0 K O e3))
  have M0 : O.le K.zero (sq3 K x y z) := nn_add K O _ _ (TwistGap.sq0 K O x) (nn_add K O _ _ (TwistGap.sq0 K O y) (TwistGap.sq0 K O z))
  have q1 : O.le (sq3 K (K.mul (K.add K.one (K.neg c1)) x) (K.mul (K.add K.one (K.neg c2)) y) (K.mul (K.add K.one (K.neg c3)) z)) (K.mul (K.mul κ κ) (sq3 K x y z)) := by
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O x) (to_sub K O _ _ u1)) (nn_add K O _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O y) (to_sub K O _ _ u2))
      (O.mul_nonneg _ _ (TwistGap.sq0 K O z) (to_sub K O _ _ u3)))) ?_
    unfold sq3
    lib_ring
  have q2 := TwOrb.cs K O e1 e2 e3 (K.mul (K.add K.one (K.neg c1)) x) (K.mul (K.add K.one (K.neg c2)) y) (K.mul (K.add K.one (K.neg c3)) z)
  have q3 := TwOrb.cs K O e1 e2 e3 x y z
  have l1 := nn_add K O _ _ h1 l0
  have a1 := O.mul_nonneg _ _ l1 (nn_add K O _ _ (O.mul_nonneg _ _ E0 (to_sub K O _ _ q1)) q2)
  have a2 := O.mul_nonneg _ _ k0 q3
  have a3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ k0 (to_sub K O _ _ (kl K O h1 κ k0 k1))) (O.mul_nonneg _ _ M0 E0)
  have sp : ip K e1 e2 e3 (K.mul c1 x) (K.mul c2 y) (K.mul c3 z) =
      K.mul (K.add (K.add (K.mul x e1) (K.add (K.mul y e2) (K.mul z e3))) (K.neg (K.add (K.mul (K.mul (K.add K.one (K.neg c1)) x) e1) (K.add (K.mul (K.mul (K.add K.one (K.neg c2)) y) e2) (K.mul (K.mul (K.add K.one (K.neg c3)) z) e3)))))
        (K.add (K.add (K.mul x e1) (K.add (K.mul y e2) (K.mul z e3))) (K.neg (K.add (K.mul (K.mul (K.add K.one (K.neg c1)) x) e1) (K.add (K.mul (K.mul (K.add K.one (K.neg c2)) y) e2) (K.mul (K.mul (K.add K.one (K.neg c3)) z) e3))))) := by
    have e : K.add (K.mul (K.mul c1 x) e1) (K.add (K.mul (K.mul c2 y) e2) (K.mul (K.mul c3 z) e3)) =
        K.add (K.add (K.mul x e1) (K.add (K.mul y e2) (K.mul z e3))) (K.neg (K.add (K.mul (K.mul (K.add K.one (K.neg c1)) x) e1) (K.add (K.mul (K.mul (K.add K.one (K.neg c2)) y) e2) (K.mul (K.mul (K.add K.one (K.neg c3)) z) e3)))) := by lib_ring
    unfold ip
    rw [e]
  rw [sp]
  have ex : ∀ v1 v2 v3, ip K e1 e2 e3 v1 v2 v3 = K.mul (K.add (K.mul v1 e1) (K.add (K.mul v2 e2) (K.mul v3 e3))) (K.add (K.mul v1 e1) (K.add (K.mul v2 e2) (K.mul v3 e3))) := fun _ _ _ => rfl
  rw [ex] at a1 a2
  rw [ex]
  revert a1 a2 a3
  generalize sq3 K (K.mul (K.add K.one (K.neg c1)) x) (K.mul (K.add K.one (K.neg c2)) y) (K.mul (K.add K.one (K.neg c3)) z) = m'
  generalize sq3 K x y z = m
  generalize sq3 K e1 e2 e3 = E
  generalize K.add (K.mul (K.mul (K.add K.one (K.neg c1)) x) e1) (K.add (K.mul (K.mul (K.add K.one (K.neg c2)) y) e2) (K.mul (K.mul (K.add K.one (K.neg c3)) z) e3)) = Q
  generalize K.add (K.mul x e1) (K.add (K.mul y e2) (K.mul z e3)) = P
  intro a1 a2 a3
  have a4 := O.mul_nonneg _ _ l0 (TwistGap.sq0 K O (K.add (K.mul κ P) Q))
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ a1 a2) (nn_add K O _ _ a3 a4)) ?_
  have f1 : K.mul (K.add K.one lam) (K.add (K.mul E (K.add (K.mul (K.mul κ κ) m) (K.neg m'))) (K.add (K.mul m' E) (K.neg (K.mul Q Q)))) =
      K.add (K.mul (K.mul (K.mul κ κ) m) E) (K.add (K.mul (K.mul κ lam) (K.mul κ (K.mul m E))) (K.neg (K.add (K.mul Q Q) (K.mul lam (K.mul Q Q))))) := by lib_ring
  have f2 : K.mul lam (K.mul (K.add (K.mul κ P) Q) (K.add (K.mul κ P) Q)) = K.add (K.mul (K.mul κ lam) (K.add (K.mul κ (K.mul P P)) (K.mul (tw K) (K.mul P Q)))) (K.mul lam (K.mul Q Q)) := by
    unfold tw
    lib_ring
  rw [f1, f2, hl]
  unfold tw
  lib_ring

variable (α β : R) (a0 : O.le K.zero α) (b0 : O.le K.zero β)

include h1 k0 k1 n1 n2 n3 hl l0 a0 b0 in
theorem ntp : O.le (K.add (nt K e1 e2 e3 α β x y z) (K.neg (K.mul (K.mul κ (K.add (K.mul (tw K) α) (K.mul (K.add K.one (tw K)) (K.add α β)))) (K.mul (sq3 K x y z) (sq3 K e1 e2 e3)))))
    (nt K e1 e2 e3 α β (K.mul c1 x) (K.mul c2 y) (K.mul c3 z)) := by
  have E0 : O.le K.zero (sq3 K e1 e2 e3) := nn_add K O _ _ (TwistGap.sq0 K O e1) (nn_add K O _ _ (TwistGap.sq0 K O e2) (TwistGap.sq0 K O e3))
  have M0 : O.le K.zero (sq3 K x y z) := nn_add K O _ _ (TwistGap.sq0 K O x) (nn_add K O _ _ (TwistGap.sq0 K O y) (TwistGap.sq0 K O z))
  have p := O.mul_nonneg _ _ (O.mul_nonneg _ _ a0 E0) (nn_add K O _ _ (to_sub K O _ _ (nrm K O h1 κ k0 k1 x y z c1 c2 c3 n1 n2 n3).1) (O.mul_nonneg _ _ (O.mul_nonneg _ _ k0 k0) M0))
  have q := O.mul_nonneg _ _ (nn_add K O _ _ a0 b0) (to_sub K O _ _ (ips K O h1 κ k0 k1 x y z c1 c2 c3 n1 n2 n3 e1 e2 e3 lam hl l0))
  refine of_cert K O _ _ _ (nn_add K O _ _ p q) ?_
  unfold nt
  generalize sq3 K (K.mul c1 x) (K.mul c2 y) (K.mul c3 z) = m'
  generalize ip K e1 e2 e3 (K.mul c1 x) (K.mul c2 y) (K.mul c3 z) = p'
  generalize sq3 K x y z = m
  generalize ip K e1 e2 e3 x y z = p1
  generalize sq3 K e1 e2 e3 = E
  unfold tw
  lib_ring

include h1 k0 k1 n1 n2 n3 hl l0 a0 b0 in
/-- **one mode with the chords** -/
theorem pert (S T W W0 : R) (S0 : O.le K.zero S) (T0 : O.le K.zero T) (hT : K.mul T T = sq3 K x y z) (hS : K.mul S S = sq3 K (K.mul c1 x) (K.mul c2 y) (K.mul c3 z))
    (w0 : O.le K.zero W) (w00 : O.le K.zero W0) (hW : K.mul W (pw K S 5) = K.one) (hW0 : K.mul W0 (pw K T 5) = K.one) :
    O.le (K.mul W0 (K.add (nt K e1 e2 e3 α β x y z) (K.neg (K.mul (K.mul κ (K.add (K.add (K.mul (tw K) α) (K.mul (K.add K.one (tw K)) (K.add α β))) (K.mul (K.mul (tn K 5) (tw K)) (K.add α β))))
        (K.mul (sq3 K x y z) (sq3 K e1 e2 e3))))))
      (K.mul W (nt K e1 e2 e3 α β (K.mul c1 x) (K.mul c2 y) (K.mul c3 z))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have nr := nrm K O h1 κ k0 k1 x y z c1 c2 c3 n1 n2 n3
  have T4 := TwGroup.pw_nn K O h1 T T0 4
  have i0 := O.mul_nonneg _ _ w00 T4
  have hi : K.mul (K.mul W0 (pw K T 4)) T = K.one := by
    rw [← hW0]
    show _ = K.mul W0 (K.mul (pw K T 4) T)
    generalize pw K T 4 = p
    lib_ring
  have ln := len K O h1 κ k0 k1 S T _ S0 T0 i0 hi (by rw [hT, hS]; exact nr.1) (by rw [hT, hS]; exact nr.2)
  have e0 := O.mul_nonneg _ _ t0 k0
  have g2 : O.le S (K.mul (K.add K.one (K.mul (tw K) κ)) T) := O.le_trans _ _ _ ln.2 (of_cert K O _ _ _ (O.mul_nonneg _ _ e0 T0) (by
    generalize K.mul (tw K) κ = v
    lib_ring))
  have nw := TwWgt.near K O (K.mul (tw K) κ) e0 k1 h1 S T W W0 5 T0 S0 w0 w00 hW hW0 (len2 K O h1 κ k0 k1 S T T0 ln.1) g2
  have η0 := O.mul_nonneg _ _ (tn0 K O h1 5) e0
  have a := TwOrb.wt K O e1 e2 e3 α β (K.mul (tn K 5) (K.mul (tw K) κ)) W0 a0 b0 (O.mul_nonneg _ _ η0 w00) W (K.mul c1 x) (K.mul c2 y) (K.mul c3 z) nw.1 nw.2
  refine O.le_trans _ _ _ ?_ a
  have E0 : O.le K.zero (sq3 K e1 e2 e3) := nn_add K O _ _ (TwistGap.sq0 K O e1) (nn_add K O _ _ (TwistGap.sq0 K O e2) (TwistGap.sq0 K O e3))
  have b := to_sub K O _ _ (ntp K O h1 κ k0 k1 x y z c1 c2 c3 n1 n2 n3 e1 e2 e3 lam hl l0 α β a0 b0)
  have c := O.mul_nonneg _ _ (O.mul_nonneg _ _ η0 (nn_add K O _ _ a0 b0)) (O.mul_nonneg _ _ E0 (to_sub K O _ _ nr.2))
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ w00 (nn_add K O _ _ b c)) ?_
  generalize nt K e1 e2 e3 α β (K.mul c1 x) (K.mul c2 y) (K.mul c3 z) = v'
  generalize nt K e1 e2 e3 α β x y z = v
  generalize sq3 K (K.mul c1 x) (K.mul c2 y) (K.mul c3 z) = m'
  generalize sq3 K x y z = m
  generalize sq3 K e1 e2 e3 = E
  generalize tn K 5 = t
  generalize tw K = t2
  lib_ring

end TwPert
#print axioms TwPert.kl
#print axioms TwPert.c_sq
#print axioms TwPert.nrm
#print axioms TwPert.len
#print axioms TwPert.len2
#print axioms TwPert.ips
#print axioms TwPert.ntp
#print axioms TwPert.pert
