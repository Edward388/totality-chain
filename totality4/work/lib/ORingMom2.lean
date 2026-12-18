/-
  lib/ORingMom2.lean — T46 shared library: the second geometric moment and domination by polynomial weights
  (c0 + c1 k + c2 k^2) r^k in an ordered commutative ring.
    mt2, mom2_tele  (1 − r)^3 Σ_(k<n) k^2 r^k = r (1 + r) − r^n (r + r^2 + 2 n r (1 − r) + n^2 (1 − r)^2)
    mom2_bound      0 ≤ r ≤ 1  ⇒  0 ≤ (1 − r)^3 Σ_(k<n) k^2 r^k ≤ r (1 + r)
    poly_dom        |x_k| ≤ (c0 + c1 k + c2 k^2) r^k, c_i ≥ 0, 0 ≤ r ≤ 1
                    ⇒ |(1 − r)^3 Σ_(k<n) x_k| ≤ c0 (1 − r)^2 + c1 r (1 − r) + c2 r (1 + r)
    qpoly_dom       the same over the rationals
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ORingMom

namespace LibORingMom2
open DetChain YMChain LibORingBnd LibORingGeo LibORingMom LibRing

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def mt2 (r : R) (k : Nat) : R := K.mul (K.mul (castN K k) (castN K k)) (LibRing.pw K r k)

/-- 1 − r. -/
def om (r : R) : R := K.add K.one (K.neg r)

/-- r + r^2 + 2 n r (1 − r) + n^2 (1 − r)^2. -/
def Bq (r : R) (n : Nat) : R :=
  K.add (K.add (K.add r (K.mul r r)) (K.mul (K.add (castN K n) (castN K n)) (K.mul r (om K r))))
    (K.mul (K.mul (castN K n) (castN K n)) (K.mul (om K r) (om K r)))

theorem mom2_tele (r : R) : ∀ n : Nat,
    K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (sN K (mt2 K r) n)
      = K.add (K.mul r (K.add K.one r)) (K.neg (K.mul (LibRing.pw K r n) (Bq K r n)))
  | 0 => by
    show K.mul _ K.zero = K.add (K.mul r (K.add K.one r)) (K.neg (K.mul K.one
      (K.add (K.add (K.add r (K.mul r r)) (K.mul (K.add K.zero K.zero) (K.mul r (om K r))))
        (K.mul (K.mul K.zero K.zero) (K.mul (om K r) (om K r))))))
    lib_ring
  | n + 1 => by
    show K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (K.add (sN K (mt2 K r) n) (mt2 K r n)) = _
    rw [show K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (K.add (sN K (mt2 K r) n) (mt2 K r n))
      = K.add (K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (sN K (mt2 K r) n))
          (K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (mt2 K r n)) from by lib_ring, mom2_tele r n]
    show K.add (K.add (K.mul r (K.add K.one r)) (K.neg (K.mul (LibRing.pw K r n)
        (K.add (K.add (K.add r (K.mul r r)) (K.mul (K.add (castN K n) (castN K n)) (K.mul r (K.add K.one (K.neg r)))))
          (K.mul (K.mul (castN K n) (castN K n)) (K.mul (K.add K.one (K.neg r)) (K.add K.one (K.neg r))))))))
        (K.mul (K.mul (K.add K.one (K.neg r)) (K.mul (K.add K.one (K.neg r)) (K.add K.one (K.neg r))))
          (K.mul (K.mul (castN K n) (castN K n)) (LibRing.pw K r n)))
      = K.add (K.mul r (K.add K.one r)) (K.neg (K.mul (K.mul (LibRing.pw K r n) r)
        (K.add (K.add (K.add r (K.mul r r))
            (K.mul (K.add (K.add K.one (castN K n)) (K.add K.one (castN K n))) (K.mul r (K.add K.one (K.neg r)))))
          (K.mul (K.mul (K.add K.one (castN K n)) (K.add K.one (castN K n)))
            (K.mul (K.add K.one (K.neg r)) (K.add K.one (K.neg r)))))))
    lib_ring

theorem om_nn (r : R) (h1 : O.le r K.one) : O.le K.zero (om K r) :=
  le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h1 (O.le_refl (K.neg r)))

theorem Bq_nn (r : R) (h0 : O.le K.zero r) (h1 : O.le r K.one) (h01 : O.le K.zero K.one) (n : Nat) :
    O.le K.zero (Bq K r n) := by
  have hn := cast_nn K O h01 n
  have ho := om_nn K O r h1
  have a1 := O.add_le_add _ _ _ _ h0 (O.mul_nonneg _ _ h0 h0)
  have a2 := O.mul_nonneg _ _ (le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hn hn)) (O.mul_nonneg _ _ h0 ho)
  have a3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hn hn) (O.mul_nonneg _ _ ho ho)
  have z1 : K.add (K.add K.zero K.zero) K.zero = K.zero := by lib_ring
  have z2 : K.add K.zero K.zero = K.zero := by lib_ring
  have s1 : O.le K.zero (K.add (K.add r (K.mul r r)) (K.mul (K.add (castN K n) (castN K n)) (K.mul r (om K r)))) :=
    le_congr K O z1 rfl (O.add_le_add _ _ _ _ a1 a2)
  exact le_congr K O z2 rfl (O.add_le_add _ _ _ _ s1 a3)

theorem mom2_bound (r : R) (h0 : O.le K.zero r) (h1 : O.le r K.one) (h01 : O.le K.zero K.one) (n : Nat) :
    And (O.le K.zero (K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (sN K (mt2 K r) n)))
      (O.le (K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (sN K (mt2 K r) n)) (K.mul r (K.add K.one r))) := by
  have ho := om_nn K O r h1
  have hmt : ∀ k, O.le K.zero (mt2 K r k) := fun k =>
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (cast_nn K O h01 k) (cast_nn K O h01 k)) (pow_nn K O r h0 h01 k)
  refine ⟨O.mul_nonneg _ _ (O.mul_nonneg _ _ ho (O.mul_nonneg _ _ ho ho)) (sN_nn K O _ hmt n), ?_⟩
  rw [mom2_tele]
  have hp := O.mul_nonneg _ _ (pow_nn K O r h0 h01 n) (Bq_nn K O r h0 h1 h01 n)
  have z : K.add (K.mul r (K.add K.one r)) (K.neg K.zero) = K.mul r (K.add K.one r) := by lib_ring
  exact le_congr K O rfl z (O.add_le_add _ _ _ _ (O.le_refl (K.mul r (K.add K.one r))) (le_neg K O hp))

/-- weight (c0 + c1 k + c2 k^2) r^k. -/
def wt (c0 c1 c2 r : R) (k : Nat) : R :=
  K.add (K.add (K.mul c0 (LibRing.pw K r k)) (K.mul c1 (mt K r k))) (K.mul c2 (mt2 K r k))

theorem sN_wt (c0 c1 c2 r : R) : ∀ n, sN K (wt K c0 c1 c2 r) n
    = K.add (K.add (K.mul c0 (sN K (fun k => LibRing.pw K r k) n)) (K.mul c1 (sN K (mt K r) n))) (K.mul c2 (sN K (mt2 K r) n))
  | 0 => by show K.zero = K.add (K.add (K.mul c0 K.zero) (K.mul c1 K.zero)) (K.mul c2 K.zero); lib_ring
  | n + 1 => by
    show K.add (sN K (wt K c0 c1 c2 r) n) (wt K c0 c1 c2 r n) = K.add (K.add (K.mul c0 (K.add (sN K (fun k => LibRing.pw K r k) n) (LibRing.pw K r n)))
      (K.mul c1 (K.add (sN K (mt K r) n) (mt K r n)))) (K.mul c2 (K.add (sN K (mt2 K r) n) (mt2 K r n)))
    rw [sN_wt c0 c1 c2 r n]
    show K.add _ (K.add (K.add (K.mul c0 (LibRing.pw K r n)) (K.mul c1 (mt K r n))) (K.mul c2 (mt2 K r n))) = _
    lib_ring

/-- **Domination by polynomial geometric weights.** -/
theorem poly_dom (c0 c1 c2 r : R) (x : Nat → R) (hc0 : O.le K.zero c0) (hc1 : O.le K.zero c1) (hc2 : O.le K.zero c2)
    (h0 : O.le K.zero r) (h1 : O.le r K.one) (h01 : O.le K.zero K.one)
    (h : ∀ k, Bnd K O (wt K c0 c1 c2 r k) (x k)) (n : Nat) :
    Bnd K O (K.add (K.add (K.mul c0 (K.mul (om K r) (om K r))) (K.mul c1 (K.mul r (om K r)))) (K.mul c2 (K.mul r (K.add K.one r))))
      (K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (sN K x n)) := by
  have ho := om_nn K O r h1
  have hs := bnd_scale K O (O.mul_nonneg _ _ ho (O.mul_nonneg _ _ ho ho)) (bnd_sN K O _ x h (O.le_refl K.zero) n)
  rw [sN_wt] at hs
  have g := (geo_bound K O r h0 h1 h01 n).2
  have m1 := (mom_bound K O r h0 h1 h01 n).2
  have m2 := (mom2_bound K O r h0 h1 h01 n).2
  have u0 : O.le (K.mul (K.mul (K.mul (om K r) (sN K (fun k => LibRing.pw K r k) n)) (K.mul (om K r) (om K r))) c0)
      (K.mul (K.mul K.one (K.mul (om K r) (om K r))) c0) :=
    O.mul_le_mul_right _ _ _ (O.mul_le_mul_right _ _ _ g (O.mul_nonneg _ _ ho ho)) hc0
  have u1 : O.le (K.mul (K.mul (K.mul (K.mul (om K r) (om K r)) (sN K (mt K r) n)) (om K r)) c1)
      (K.mul (K.mul r (om K r)) c1) :=
    O.mul_le_mul_right _ _ _ (O.mul_le_mul_right _ _ _ m1 ho) hc1
  have u2 : O.le (K.mul (K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (sN K (mt2 K r) n)) c2)
      (K.mul (K.mul r (K.add K.one r)) c2) := O.mul_le_mul_right _ _ _ m2 hc2
  have u := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ u0 u1) u2
  refine bnd_mono K O ?_ hs
  exact le_congr K O (by unfold om; lib_ring) (by unfold om; lib_ring) u
end

open LibRat LibRatORing in
theorem qpoly_dom (c0 c1 c2 r : Q) (x : Nat → Q) (hc0 : ratO.le ratR.zero c0) (hc1 : ratO.le ratR.zero c1)
    (hc2 : ratO.le ratR.zero c2) (h0 : ratO.le ratR.zero r) (h1 : ratO.le r ratR.one)
    (h : ∀ k, Bnd ratR ratO (wt ratR c0 c1 c2 r k) (x k)) (n : Nat) :
    Bnd ratR ratO (ratR.add (ratR.add (ratR.mul c0 (ratR.mul (om ratR r) (om ratR r))) (ratR.mul c1 (ratR.mul r (om ratR r))))
        (ratR.mul c2 (ratR.mul r (ratR.add ratR.one r))))
      (ratR.mul (ratR.mul (om ratR r) (ratR.mul (om ratR r) (om ratR r))) (sN ratR x n)) :=
  poly_dom ratR ratO c0 c1 c2 r x hc0 hc1 hc2 h0 h1 LibQBnd.q01 h n

end LibORingMom2

#print axioms LibORingMom2.mom2_tele
#print axioms LibORingMom2.om_nn
#print axioms LibORingMom2.Bq_nn
#print axioms LibORingMom2.mom2_bound
#print axioms LibORingMom2.sN_wt
#print axioms LibORingMom2.poly_dom
#print axioms LibORingMom2.qpoly_dom
