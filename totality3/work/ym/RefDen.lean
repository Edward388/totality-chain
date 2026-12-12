/-
  ym/RefDen — T45, G78g route (B): the backward VV-equality pairs of a route (B) reference are controlled by the
  scalar data (r, ρ, κ) alone. With ρ²(1 + κ) = κ, ρ² ≤ κ, r(1 + κ) ≤ ρ and 1 − ρ² > 0, every pair (b, c) = pairB r k
  satisfies 0 ≤ c ≤ b ≤ ρ, r ≤ b, b ≠ 0 and b + κ(b − c) ≤ r(1 + κ) (forward induction in k with TailShoot.pot_step);
  hence every denominator den r k = 1 + b(c − b) ≥ 1 − ρ² is positive and nonzero, and every tail ratio of the
  reference lies in [r, ρ] before the end. This supplies the hypotheses hd, hdn of RefTail / LadderRef.rung_ref.
  Lean 4 core only, no axioms.
-/
import ym.RefTail

namespace RefDen

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- the denominator from below: 0 ≤ c ≤ b ≤ ρ, ρ ≥ 0 give 1 − ρ² ≤ 1 + b(c − b) -/
theorem den_ge (b c ρ : R) (hc : O.le K.zero c) (hcb : O.le c b) (hbρ : O.le b ρ) (hρ : O.le K.zero ρ) :
    O.le (K.add K.one (K.neg (K.mul ρ ρ))) (K.add K.one (K.mul b (K.add c (K.neg b)))) := by
  have b0 : O.le K.zero b := O.le_trans _ _ _ hc hcb
  have x : O.le (K.add b (K.neg c)) b := by
    have := O.add_le_add _ _ _ _ (O.le_refl (K.add b (K.neg c))) hc
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  have y := O.mul_le_mul_right _ _ b x b0
  have w := O.mul_le_mul_right _ _ b hbρ b0
  have v := O.mul_le_mul_right _ _ ρ hbρ hρ
  have bb : O.le (K.mul (K.add b (K.neg c)) b) (K.mul ρ ρ) :=
    O.le_trans _ _ _ y (O.le_trans _ _ _ w (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) v))
  have s := O.add_le_add _ _ _ _ bb (O.le_refl (K.add (K.add K.one (K.neg (K.mul ρ ρ)))
    (K.neg (K.mul (K.add b (K.neg c)) b))))
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- the invariant of the backward pairs -/
def Inv (r ρ κ : R) (p : R × R) : Prop :=
  O.le K.zero p.2 ∧ O.le p.2 p.1 ∧ O.le p.1 ρ ∧ O.le r p.1 ∧ p.1 ≠ K.zero ∧
    O.le (K.add p.1 (K.mul κ (K.add p.1 (K.neg p.2)))) (K.mul r (K.add K.one κ))

/-- **the invariant holds for every backward pair** -/
theorem pair_inv (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r ρ κ : R) (hr : O.le K.zero r) (hrn : r ≠ K.zero)
    (hρ : O.le K.zero ρ) (hκ : O.le K.zero κ) (eκ : K.mul (K.mul ρ ρ) (K.add K.one κ) = κ) (hρκ : O.le (K.mul ρ ρ) κ)
    (hR : O.le (K.mul r (K.add K.one κ)) ρ)
    (h1ρ : O.le K.zero (K.add K.one (K.neg (K.mul ρ ρ)))) (h1ρn : K.add K.one (K.neg (K.mul ρ ρ)) ≠ K.zero) :
    ∀ k, Inv K O r ρ κ (RefB.pairB K O F r k)
  | 0 => by
    unfold Inv
    show O.le K.zero K.zero ∧ O.le K.zero r ∧ O.le r ρ ∧ O.le r r ∧ r ≠ K.zero ∧
      O.le (K.add r (K.mul κ (K.add r (K.neg K.zero)))) (K.mul r (K.add K.one κ))
    have k1 : O.le K.one (K.add K.one κ) := by
      have := O.add_le_add _ _ _ _ (O.le_refl K.one) hκ
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this
    have rR : O.le r (K.mul r (K.add K.one κ)) := by
      have := O.mul_le_mul_right _ _ r k1 hr
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
    exact ⟨O.le_refl _, hr, O.le_trans _ _ _ rR hR, O.le_refl _, hrn, TripleE.le_of_eq' K O _ _ (by lib_ring)⟩
  | k + 1 => by
    have ih := pair_inv h1 h10 r ρ κ hr hrn hρ hκ eκ hρκ hR h1ρ h1ρn k
    unfold Inv at ih
    have ⟨c0, hcb, hbρ, hrb, hbn, hΦ⟩ := ih
    have b0 : O.le K.zero (RefB.pairB K O F r k).1 := O.le_trans _ _ _ c0 hcb
    have dg := den_ge K O _ _ ρ c0 hcb hbρ hρ
    have dp : O.le K.zero (RefB.den K O F r k) := O.le_trans _ _ _ h1ρ dg
    have dn : RefB.den K O F r k ≠ K.zero := fun e => by
      unfold RefB.den at e
      rw [e] at dg
      exact h1ρn (O.le_antisymm _ _ dg h1ρ)
    have ea : (RefB.pairB K O F r (k + 1)).1 = K.mul (RefB.pairB K O F r k).1 (F.inv (RefB.den K O F r k)) := rfl
    have eb : (RefB.pairB K O F r (k + 1)).2 = (RefB.pairB K O F r k).1 := rfl
    have ip := F.inv_pos _ dp dn
    have inz : F.inv (RefB.den K O F r k) ≠ K.zero := OField.inv_ne K O F _ dn h10
    have a0 : O.le K.zero (RefB.pairB K O F r (k + 1)).1 := by rw [ea]; exact O.mul_nonneg _ _ b0 ip
    have an : (RefB.pairB K O F r (k + 1)).1 ≠ K.zero := by
      rw [ea]; exact fun e => inz (O.pos_mul_eq_zero _ _ b0 hbn e)
    have hZ := RefB.pairB_vv K O F r k dn
    have hpos : O.le K.zero (K.add K.one (K.neg (K.mul (RefB.pairB K O F r k).1
        (K.add (RefB.pairB K O F r k).1 (K.neg (RefB.pairB K O F r k).2))))) :=
      O.le_trans _ _ _ dp (TripleE.le_of_eq' K O _ _ (by unfold RefB.den; lib_ring))
    have hne : K.add K.one (K.neg (K.mul (RefB.pairB K O F r k).1
        (K.add (RefB.pairB K O F r k).1 (K.neg (RefB.pairB K O F r k).2)))) ≠ K.zero := fun e => by
      apply dn
      unfold RefB.den
      rw [← e]
      lib_ring
    have hZ' : K.mul (RefB.pairB K O F r k).1 (K.add K.one (K.mul (RefB.pairB K O F r (k + 1)).1 (RefB.pairB K O F r k).1))
        = K.mul (RefB.pairB K O F r (k + 1)).1 (K.add K.one (K.mul (RefB.pairB K O F r k).1 (RefB.pairB K O F r k).2)) := hZ
    have ps := TailShoot.pot_step K O h1 _ _ _ ρ κ (K.mul r (K.add K.one κ)) b0 hcb hbρ hρ hκ eκ hρκ hΦ hR hpos hne hZ'
    have ba := TailShoot.ref_dec K O _ _ _ a0 b0 hcb hZ'
    unfold Inv
    refine ⟨?_, ?_, ps.1, O.le_trans _ _ _ hrb ba, an, ?_⟩
    · rw [eb]; exact b0
    · rw [eb]; exact ba
    · rw [eb]; exact ps.2

/-- **every denominator is positive** -/
theorem den_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r ρ κ : R) (hr : O.le K.zero r) (hrn : r ≠ K.zero)
    (hρ : O.le K.zero ρ) (hκ : O.le K.zero κ) (eκ : K.mul (K.mul ρ ρ) (K.add K.one κ) = κ) (hρκ : O.le (K.mul ρ ρ) κ)
    (hR : O.le (K.mul r (K.add K.one κ)) ρ)
    (h1ρ : O.le K.zero (K.add K.one (K.neg (K.mul ρ ρ)))) (h1ρn : K.add K.one (K.neg (K.mul ρ ρ)) ≠ K.zero) (k : Nat) :
    O.le K.zero (RefB.den K O F r k) ∧ RefB.den K O F r k ≠ K.zero := by
  have I := pair_inv K O F h1 h10 r ρ κ hr hrn hρ hκ eκ hρκ hR h1ρ h1ρn k
  unfold Inv at I
  have ⟨c0, hcb, hbρ, _, _, _⟩ := I
  have dg := den_ge K O _ _ ρ c0 hcb hbρ hρ
  refine ⟨O.le_trans _ _ _ h1ρ dg, fun e => ?_⟩
  unfold RefB.den at e
  rw [e] at dg
  exact h1ρn (O.le_antisymm _ _ dg h1ρ)

/-- **tail ratios of the reference lie in [r, ρ] before the end, in [0, ρ] everywhere** -/
theorem z_bounds (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r ρ κ : R) (hr : O.le K.zero r) (hrn : r ≠ K.zero)
    (hρ : O.le K.zero ρ) (hκ : O.le K.zero κ) (eκ : K.mul (K.mul ρ ρ) (K.add K.one κ) = κ) (hρκ : O.le (K.mul ρ ρ) κ)
    (hR : O.le (K.mul r (K.add K.one κ)) ρ)
    (h1ρ : O.le K.zero (K.add K.one (K.neg (K.mul ρ ρ)))) (h1ρn : K.add K.one (K.neg (K.mul ρ ρ)) ≠ K.zero) (E m : Nat) :
    O.le (RefB.zB K O F r E m) ρ ∧ O.le K.zero (RefB.zB K O F r E m) ∧ (m < E → O.le r (RefB.zB K O F r E m)) := by
  cases Nat.lt_or_ge m E with
  | inl hl =>
    have I := pair_inv K O F h1 h10 r ρ κ hr hrn hρ hκ eκ hρκ hR h1ρ h1ρn (E - 1 - m)
    unfold Inv at I
    have ⟨c0, hcb, hbρ, hrb, _, _⟩ := I
    unfold RefB.zB
    rw [if_pos hl]
    exact ⟨hbρ, O.le_trans _ _ _ c0 hcb, fun _ => hrb⟩
  | inr hg =>
    rw [RefB.zB_ge K O F r E m hg]
    exact ⟨hρ, O.le_refl _, fun h' => absurd (Nat.lt_of_lt_of_le h' hg) (Nat.lt_irrefl _)⟩

end RefDen

#print axioms RefDen.den_ge
#print axioms RefDen.pair_inv
#print axioms RefDen.den_pos
#print axioms RefDen.z_bounds
