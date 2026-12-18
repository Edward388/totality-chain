/-
  lib/ORingShrink.lean — T46 shared library: removing a positive factor from a two-sided bound without division,
  and the polynomial-weight domination with the factor (1 − s)^3 for any s ≥ r.
    bnd_shrink    0 ≤ m0 ≤ m, |m x| ≤ β  ⇒  |m0 x| ≤ β
    cube_mono     0 ≤ a ≤ b  ⇒  a^3 ≤ b^3
    om3_mono      0 ≤ r ≤ s ≤ 1  ⇒  (1 − s)^3 ≤ (1 − r)^3
    poly_dom_s    r ≤ s ≤ 1  ⇒  |(1 − s)^3 Σ_(k<n) x_k| ≤ c0 (1 − r)^2 + c1 r (1 − r) + c2 r (1 + r)
    qpoly_half    over Q with s = 1/2:  |Σ_(k<n) x_k| ≤ 8 (c0 (1 − r)^2 + c1 r (1 − r) + c2 r (1 + r))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ORingMom2

namespace LibORingShrink
open DetChain YMChain LibORingBnd LibORingGeo LibORingMom LibORingMom2 LibRing

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **A smaller nonnegative factor keeps a two-sided bound.** -/
theorem bnd_shrink {m0 m x β : R} (h0 : O.le K.zero m0) (h1 : O.le m0 m) (h : Bnd K O β (K.mul m x)) :
    Bnd K O β (K.mul m0 x) := by
  have hβ := bnd_nonneg K O h
  cases O.le_total K.zero x with
  | inl hx =>
    have u : O.le (K.mul m0 x) (K.mul m x) := O.mul_le_mul_right _ _ _ h1 hx
    have l : O.le K.zero (K.mul m0 x) := O.mul_nonneg _ _ h0 hx
    have nb : O.le (K.neg β) K.zero := le_congr K O rfl (by lib_ring) (le_neg K O hβ)
    exact ⟨O.le_trans _ _ _ nb l, O.le_trans _ _ _ u h.2⟩
  | inr hx =>
    have hnx : O.le K.zero (K.neg x) := le_congr K O (by lib_ring) rfl (le_neg K O hx)
    have u : O.le (K.mul m0 (K.neg x)) (K.mul m (K.neg x)) := O.mul_le_mul_right _ _ _ h1 hnx
    have u' : O.le (K.mul m x) (K.mul m0 x) := le_congr K O (by lib_ring) (by lib_ring) (le_neg K O u)
    have l : O.le K.zero (K.mul m0 (K.neg x)) := O.mul_nonneg _ _ h0 hnx
    have l' : O.le (K.mul m0 x) K.zero := le_congr K O (by lib_ring) (by lib_ring) (le_neg K O l)
    exact ⟨O.le_trans _ _ _ h.1 u', O.le_trans _ _ _ l' hβ⟩

theorem mul_mono {a b c d : R} (ha : O.le K.zero a) (hc : O.le K.zero c) (hab : O.le a b) (hcd : O.le c d) :
    O.le (K.mul a c) (K.mul b d) := by
  have hb : O.le K.zero b := O.le_trans _ _ _ ha hab
  have u1 : O.le (K.mul a c) (K.mul b c) := O.mul_le_mul_right _ _ _ hab hc
  have u2 : O.le (K.mul c b) (K.mul d b) := O.mul_le_mul_right _ _ _ hcd hb
  exact O.le_trans _ _ _ u1 (le_congr K O (by lib_ring) (by lib_ring) u2)

theorem cube_mono {a b : R} (ha : O.le K.zero a) (hab : O.le a b) :
    O.le (K.mul a (K.mul a a)) (K.mul b (K.mul b b)) :=
  mul_mono K O ha (O.mul_nonneg _ _ ha ha) hab (mul_mono K O ha ha hab hab)

theorem om3_mono {r s : R} (hrs : O.le r s) (hs1 : O.le s K.one) :
    O.le (K.mul (om K s) (K.mul (om K s) (om K s))) (K.mul (om K r) (K.mul (om K r) (om K r))) := by
  have h0 : O.le K.zero (om K s) := om_nn K O s hs1
  have h1 : O.le (om K s) (om K r) :=
    le_congr K O (by unfold om; lib_ring) (by unfold om; lib_ring) (O.add_le_add _ _ _ _ (O.le_refl K.one) (le_neg K O hrs))
  exact cube_mono K O h0 h1

/-- **Polynomial-weight domination with the factor (1 − s)^3, s ≥ r.** -/
theorem poly_dom_s (c0 c1 c2 r s : R) (x : Nat → R) (hc0 : O.le K.zero c0) (hc1 : O.le K.zero c1) (hc2 : O.le K.zero c2)
    (h0 : O.le K.zero r) (hrs : O.le r s) (hs1 : O.le s K.one) (h01 : O.le K.zero K.one)
    (h : ∀ k, Bnd K O (wt K c0 c1 c2 r k) (x k)) (n : Nat) :
    Bnd K O (K.add (K.add (K.mul c0 (K.mul (om K r) (om K r))) (K.mul c1 (K.mul r (om K r)))) (K.mul c2 (K.mul r (K.add K.one r))))
      (K.mul (K.mul (om K s) (K.mul (om K s) (om K s))) (sN K x n)) := by
  have hr1 : O.le r K.one := O.le_trans _ _ _ hrs hs1
  have hd := poly_dom K O c0 c1 c2 r x hc0 hc1 hc2 h0 hr1 h01 h n
  have hs0 : O.le K.zero (om K s) := om_nn K O s hs1
  exact bnd_shrink K O (O.mul_nonneg _ _ hs0 (O.mul_nonneg _ _ hs0 hs0)) (om3_mono K O hrs hs1) hd
end

open LibRat LibRatORing LibLDLCheck in
/-- **Over the rationals with s = 1/2: the partial sums themselves.** -/
theorem qpoly_half (c0 c1 c2 r : Q) (x : Nat → Q) (hc0 : ratO.le ratR.zero c0) (hc1 : ratO.le ratR.zero c1)
    (hc2 : ratO.le ratR.zero c2) (h0 : ratO.le ratR.zero r) (hr : ratO.le r (mkQ 1 1))
    (h : ∀ k, Bnd ratR ratO (wt ratR c0 c1 c2 r k) (x k)) (n : Nat) :
    Bnd ratR ratO (ratR.mul (mkQ 8 0) (ratR.add (ratR.add (ratR.mul c0 (ratR.mul (om ratR r) (om ratR r)))
        (ratR.mul c1 (ratR.mul r (om ratR r)))) (ratR.mul c2 (ratR.mul r (ratR.add ratR.one r)))))
      (sN ratR x n) := by
  have hd := poly_dom_s ratR ratO c0 c1 c2 r (mkQ 1 1) x hc0 hc1 hc2 h0 hr (LibQBnd.qle_check _ _ rfl) LibQBnd.q01 h n
  have h8 := bnd_scale ratR ratO (LibQBnd.qle_check ratR.zero (mkQ 8 0) rfl) hd
  have e : ratR.mul (mkQ 8 0) (ratR.mul (om ratR (mkQ 1 1)) (ratR.mul (om ratR (mkQ 1 1)) (om ratR (mkQ 1 1)))) = ratR.one :=
    eqQ_sound _ _ rfl
  have e2 : ratR.mul (mkQ 8 0) (ratR.mul (ratR.mul (om ratR (mkQ 1 1)) (ratR.mul (om ratR (mkQ 1 1)) (om ratR (mkQ 1 1)))) (sN ratR x n))
      = sN ratR x n := by
    rw [show ratR.mul (mkQ 8 0) (ratR.mul (ratR.mul (om ratR (mkQ 1 1)) (ratR.mul (om ratR (mkQ 1 1)) (om ratR (mkQ 1 1)))) (sN ratR x n))
      = ratR.mul (ratR.mul (mkQ 8 0) (ratR.mul (om ratR (mkQ 1 1)) (ratR.mul (om ratR (mkQ 1 1)) (om ratR (mkQ 1 1))))) (sN ratR x n)
      from by lib_ring, e]
    lib_ring
  rw [e2] at h8
  exact h8

end LibORingShrink

#print axioms LibORingShrink.bnd_shrink
#print axioms LibORingShrink.mul_mono
#print axioms LibORingShrink.cube_mono
#print axioms LibORingShrink.om3_mono
#print axioms LibORingShrink.poly_dom_s
#print axioms LibORingShrink.qpoly_half
