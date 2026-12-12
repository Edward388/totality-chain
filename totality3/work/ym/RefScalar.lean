/-
  ym/RefScalar — T45, G78g route (B): the scalar hypotheses of RefDen for rational data. With r = a/d, ρ = c/e,
  w = e² − c² (as e·e = c·c + w) and κ = c²/w, the natural-number check a·e³ ≤ c·d·w gives r(1 + κ) ≤ ρ; the
  identities ρ²(1 + κ) = κ, ρ² ≤ κ and 1 − ρ² = w/e² > 0 hold by field algebra. Hence every denominator of the
  backward pairs is positive, every tail ratio lies in [r, ρ], and the pairs increase. Lean 4 core only, no axioms.
-/
import ym.RefDen

namespace RefScalar

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- the rational a/d -/
def rat (a d : Nat) : R := K.mul (cN K a) (F.inv (cN K d))

theorem rat_mul (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a d : Nat) (hd : 1 ≤ d) :
    K.mul (rat K O F a d) (cN K d) = cN K a := by
  have p := SU2CharExp.pos_of_ge_one K O h1 h10 d hd
  have i := F.mul_inv _ p.2
  unfold rat
  calc K.mul (K.mul (cN K a) (F.inv (cN K d))) (cN K d) = K.mul (cN K a) (K.mul (cN K d) (F.inv (cN K d))) := by lib_ring
    _ = cN K a := by rw [i]; lib_ring

theorem rat_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a d : Nat) (hd : 1 ≤ d) : O.le K.zero (rat K O F a d) := by
  have p := SU2CharExp.pos_of_ge_one K O h1 h10 d hd
  exact O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 a) (F.inv_pos _ p.1 p.2)

theorem rat_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a d : Nat) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    rat K O F a d ≠ K.zero := fun e => by
  have m := rat_mul K O F h1 h10 a d hd
  rw [e] at m
  have pa := SU2CharExp.pos_of_ge_one K O h1 h10 a ha
  exact pa.2 (by rw [← m]; lib_ring)

/-- **the RefDen hypotheses from natural numbers** -/
theorem scal (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a d c e w : Nat) (ha : 1 ≤ a) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hw : 1 ≤ w) (hew : e * e = c * c + w) (hR : a * (e * e * e) ≤ c * d * w) :
    K.mul (K.mul (rat K O F c e) (rat K O F c e)) (K.add K.one (rat K O F (c * c) w)) = rat K O F (c * c) w ∧
    O.le (K.mul (rat K O F c e) (rat K O F c e)) (rat K O F (c * c) w) ∧
    O.le (K.mul (rat K O F a d) (K.add K.one (rat K O F (c * c) w))) (rat K O F c e) ∧
    O.le K.zero (K.add K.one (K.neg (K.mul (rat K O F c e) (rat K O F c e)))) ∧
    K.add K.one (K.neg (K.mul (rat K O F c e) (rat K O F c e))) ≠ K.zero := by
  have pe := SU2CharExp.pos_of_ge_one K O h1 h10 e he
  have pw := SU2CharExp.pos_of_ge_one K O h1 h10 w hw
  have pd := SU2CharExp.pos_of_ge_one K O h1 h10 d hd
  have ie := F.mul_inv _ pe.2
  have iw := F.mul_inv _ pw.2
  have idd := F.mul_inv _ pd.2
  have ie0 := F.inv_pos _ pe.1 pe.2
  have iw0 := F.inv_pos _ pw.1 pw.2
  have iene : F.inv (cN K e) ≠ K.zero := OField.inv_ne K O F _ pe.2 h10
  have Ew : K.mul (cN K e) (cN K e) = K.add (K.mul (cN K c) (cN K c)) (cN K w) := by
    rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← cN_add, hew]
  have C0 := SU2CharExp.cN_nn K O h1 c
  unfold rat
  rw [SU2CharExp.cN_mul K c c]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc K.mul (K.mul (K.mul (cN K c) (F.inv (cN K e))) (K.mul (cN K c) (F.inv (cN K e))))
          (K.add K.one (K.mul (K.mul (cN K c) (cN K c)) (F.inv (cN K w))))
        = K.mul (K.mul (K.mul (cN K c) (F.inv (cN K e))) (K.mul (cN K c) (F.inv (cN K e))))
          (K.add (K.mul (cN K w) (F.inv (cN K w))) (K.mul (K.mul (cN K c) (cN K c)) (F.inv (cN K w)))) := by rw [iw]
      _ = K.mul (K.mul (K.mul (K.mul (cN K c) (cN K c)) (F.inv (cN K w))) (K.mul (F.inv (cN K e)) (F.inv (cN K e))))
          (K.add (K.mul (cN K c) (cN K c)) (cN K w)) := by lib_ring
      _ = K.mul (K.mul (K.mul (K.mul (cN K c) (cN K c)) (F.inv (cN K w))) (K.mul (F.inv (cN K e)) (F.inv (cN K e))))
          (K.mul (cN K e) (cN K e)) := by rw [Ew]
      _ = K.mul (K.mul (K.mul (cN K c) (cN K c)) (F.inv (cN K w)))
          (K.mul (K.mul (cN K e) (F.inv (cN K e))) (K.mul (cN K e) (F.inv (cN K e)))) := by lib_ring
      _ = K.mul (K.mul (cN K c) (cN K c)) (F.inv (cN K w)) := by rw [ie]; lib_ring
  · have X0 : O.le K.zero (K.mul (K.mul (K.mul (cN K c) (cN K c)) (K.mul (cN K c) (cN K c)))
        (K.mul (F.inv (cN K w)) (K.mul (F.inv (cN K e)) (F.inv (cN K e))))) :=
      O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ C0 C0) (O.mul_nonneg _ _ C0 C0))
        (O.mul_nonneg _ _ iw0 (O.mul_nonneg _ _ ie0 ie0))
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.mul (cN K c) (F.inv (cN K e))) (K.mul (cN K c) (F.inv (cN K e))))) X0
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
    calc K.add (K.mul (K.mul (cN K c) (F.inv (cN K e))) (K.mul (cN K c) (F.inv (cN K e))))
          (K.mul (K.mul (K.mul (cN K c) (cN K c)) (K.mul (cN K c) (cN K c)))
            (K.mul (F.inv (cN K w)) (K.mul (F.inv (cN K e)) (F.inv (cN K e)))))
        = K.add (K.mul (K.mul (K.mul (cN K c) (F.inv (cN K e))) (K.mul (cN K c) (F.inv (cN K e)))) (K.mul (cN K w) (F.inv (cN K w))))
          (K.mul (K.mul (K.mul (cN K c) (cN K c)) (K.mul (cN K c) (cN K c)))
            (K.mul (F.inv (cN K w)) (K.mul (F.inv (cN K e)) (F.inv (cN K e))))) := by rw [iw]; lib_ring
      _ = K.mul (K.mul (K.mul (K.mul (cN K c) (cN K c)) (F.inv (cN K w))) (K.mul (F.inv (cN K e)) (F.inv (cN K e))))
          (K.add (K.mul (cN K c) (cN K c)) (cN K w)) := by lib_ring
      _ = K.mul (K.mul (K.mul (K.mul (cN K c) (cN K c)) (F.inv (cN K w))) (K.mul (F.inv (cN K e)) (F.inv (cN K e))))
          (K.mul (cN K e) (cN K e)) := by rw [Ew]
      _ = K.mul (K.mul (K.mul (cN K c) (cN K c)) (F.inv (cN K w)))
          (K.mul (K.mul (cN K e) (F.inv (cN K e))) (K.mul (cN K e) (F.inv (cN K e)))) := by lib_ring
      _ = K.mul (K.mul (cN K c) (cN K c)) (F.inv (cN K w)) := by rw [ie]; lib_ring
  · have Z0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ pd.1 pw.1) pe.1
    have Zn : K.mul (K.mul (cN K d) (cN K w)) (cN K e) ≠ K.zero := fun z => by
      have z1 := O.pos_mul_eq_zero _ _ (O.mul_nonneg _ _ pd.1 pw.1) (fun z2 => pw.2 (O.pos_mul_eq_zero _ _ pd.1 pd.2 z2)) z
      exact pe.2 z1
    refine O.pos_cancel _ _ _ Z0 Zn ?_
    have eL : K.mul (K.mul (K.mul (cN K a) (F.inv (cN K d))) (K.add K.one (K.mul (K.mul (cN K c) (cN K c)) (F.inv (cN K w)))))
        (K.mul (K.mul (cN K d) (cN K w)) (cN K e)) = K.mul (cN K a) (K.mul (K.mul (cN K e) (cN K e)) (cN K e)) := by
      calc K.mul (K.mul (K.mul (cN K a) (F.inv (cN K d))) (K.add K.one (K.mul (K.mul (cN K c) (cN K c)) (F.inv (cN K w)))))
            (K.mul (K.mul (cN K d) (cN K w)) (cN K e))
          = K.mul (K.mul (K.mul (cN K a) (cN K e)) (K.mul (cN K d) (F.inv (cN K d))))
            (K.add (cN K w) (K.mul (K.mul (cN K c) (cN K c)) (K.mul (cN K w) (F.inv (cN K w))))) := by lib_ring
        _ = K.mul (K.mul (cN K a) (cN K e)) (K.add (K.mul (cN K c) (cN K c)) (cN K w)) := by rw [idd, iw]; lib_ring
        _ = K.mul (cN K a) (K.mul (K.mul (cN K e) (cN K e)) (cN K e)) := by rw [← Ew]; lib_ring
    have eR : K.mul (K.mul (cN K c) (F.inv (cN K e))) (K.mul (K.mul (cN K d) (cN K w)) (cN K e))
        = K.mul (K.mul (cN K c) (cN K d)) (cN K w) := by
      calc K.mul (K.mul (cN K c) (F.inv (cN K e))) (K.mul (K.mul (cN K d) (cN K w)) (cN K e))
          = K.mul (K.mul (K.mul (cN K c) (cN K d)) (cN K w)) (K.mul (cN K e) (F.inv (cN K e))) := by lib_ring
        _ = K.mul (K.mul (cN K c) (cN K d)) (cN K w) := by rw [ie]; lib_ring
    have cn := SU2CharExp.cN_mono K O h1 _ _ hR
    repeat rw [SU2CharExp.cN_mul] at cn
    rw [eL, eR]
    exact cn
  · have e1 : K.add K.one (K.neg (K.mul (K.mul (cN K c) (F.inv (cN K e))) (K.mul (cN K c) (F.inv (cN K e)))))
        = K.mul (cN K w) (K.mul (F.inv (cN K e)) (F.inv (cN K e))) := by
      calc K.add K.one (K.neg (K.mul (K.mul (cN K c) (F.inv (cN K e))) (K.mul (cN K c) (F.inv (cN K e)))))
          = K.add (K.mul (K.mul (cN K e) (F.inv (cN K e))) (K.mul (cN K e) (F.inv (cN K e))))
            (K.neg (K.mul (K.mul (cN K c) (F.inv (cN K e))) (K.mul (cN K c) (F.inv (cN K e))))) := by rw [ie]; lib_ring
        _ = K.mul (K.add (K.mul (cN K e) (cN K e)) (K.neg (K.mul (cN K c) (cN K c)))) (K.mul (F.inv (cN K e)) (F.inv (cN K e))) := by
          lib_ring
        _ = K.mul (cN K w) (K.mul (F.inv (cN K e)) (F.inv (cN K e))) := by rw [Ew]; lib_ring
    rw [e1]
    exact O.mul_nonneg _ _ pw.1 (O.mul_nonneg _ _ ie0 ie0)
  · have e1 : K.add K.one (K.neg (K.mul (K.mul (cN K c) (F.inv (cN K e))) (K.mul (cN K c) (F.inv (cN K e)))))
        = K.mul (cN K w) (K.mul (F.inv (cN K e)) (F.inv (cN K e))) := by
      calc K.add K.one (K.neg (K.mul (K.mul (cN K c) (F.inv (cN K e))) (K.mul (cN K c) (F.inv (cN K e)))))
          = K.add (K.mul (K.mul (cN K e) (F.inv (cN K e))) (K.mul (cN K e) (F.inv (cN K e))))
            (K.neg (K.mul (K.mul (cN K c) (F.inv (cN K e))) (K.mul (cN K c) (F.inv (cN K e))))) := by rw [ie]; lib_ring
        _ = K.mul (K.add (K.mul (cN K e) (cN K e)) (K.neg (K.mul (cN K c) (cN K c)))) (K.mul (F.inv (cN K e)) (F.inv (cN K e))) := by
          lib_ring
        _ = K.mul (cN K w) (K.mul (F.inv (cN K e)) (F.inv (cN K e))) := by rw [Ew]; lib_ring
    rw [e1]
    intro z
    have z1 := O.pos_mul_eq_zero _ _ pw.1 pw.2 z
    exact iene (O.pos_mul_eq_zero _ _ ie0 iene z1)

/-- **the scalar package of one reference**: denominators, tail ratio bounds, increasing pairs -/
theorem package (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a d c e w : Nat) (ha : 1 ≤ a) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hw : 1 ≤ w) (hew : e * e = c * c + w) (hR : a * (e * e * e) ≤ c * d * w) :
    (∀ k, O.le K.zero (RefB.den K O F (rat K O F a d) k) ∧ RefB.den K O F (rat K O F a d) k ≠ K.zero) ∧
    (∀ E m, O.le (RefB.zB K O F (rat K O F a d) E m) (rat K O F c e) ∧ O.le K.zero (RefB.zB K O F (rat K O F a d) E m) ∧
      (m < E → O.le (rat K O F a d) (RefB.zB K O F (rat K O F a d) E m))) ∧
    (∀ k, O.le (RefB.pairB K O F (rat K O F a d) k).1 (RefB.pairB K O F (rat K O F a d) (k + 1)).1) := by
  have sc := scal K O F h1 h10 a d c e w ha hd he hw hew hR
  have r0 := rat_nn K O F h1 h10 a d hd
  have rn := rat_ne K O F h1 h10 a d ha hd
  have ρ0 := rat_nn K O F h1 h10 c e he
  have κ0 := rat_nn K O F h1 h10 (c * c) w hw
  refine ⟨fun k => RefDen.den_pos K O F h1 h10 _ _ _ r0 rn ρ0 κ0 sc.1 sc.2.1 sc.2.2.1 sc.2.2.2.1 sc.2.2.2.2 k,
    fun E m => RefDen.z_bounds K O F h1 h10 _ _ _ r0 rn ρ0 κ0 sc.1 sc.2.1 sc.2.2.1 sc.2.2.2.1 sc.2.2.2.2 E m, fun k => ?_⟩
  have I := RefDen.pair_inv K O F h1 h10 _ _ _ r0 rn ρ0 κ0 sc.1 sc.2.1 sc.2.2.1 sc.2.2.2.1 sc.2.2.2.2 (k + 1)
  unfold RefDen.Inv at I
  exact I.2.1

end RefScalar

#print axioms RefScalar.rat_mul
#print axioms RefScalar.rat_nn
#print axioms RefScalar.rat_ne
#print axioms RefScalar.scal
#print axioms RefScalar.package
