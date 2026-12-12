/-
  ym/GapSig — T45, G78h: the sharpening sequence of the ratio class along the MK flow (for the β ≤ 8 gap).
  After the 103 certified rungs (LadderMain) the flow is in RC(1/7); along the flow the ratio class sharpens as
  σ_{j+1} = (4σ_j)⁴ (FlowRatio.flow_ratio): σ_1 ≤ h³, σ_2 ≤ h⁴, σ_3 ≤ h⁸, σ_{4+j} ≤ h²⁴ ≤ h¹⁶ (h = 1/2). The
  normalised flowed weight 1 :: a_j then lies in the cone Bd(h⁴) (RatioStep.RC_bd), and GapFlow.gap_of_cone gives
  the connected plaquette correlation bound at every later step. Lean 4 core only, no axioms.
-/
import ym.RefFinal
import ym.Migdal

namespace GapSig

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-! ### powers of h = 1/2 -/

theorem pw_add (x : R) (a : Nat) : ∀ b, pwR K x (a + b) = K.mul (pwR K x a) (pwR K x b)
  | 0 => by show pwR K x a = K.mul (pwR K x a) K.one; lib_ring
  | b + 1 => by
    show K.mul (pwR K x (a + b)) x = K.mul (pwR K x a) (K.mul (pwR K x b) x)
    rw [pw_add x a b]; lib_ring

theorem h_le_one (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) : O.le h K.one := by
  have := O.add_le_add _ _ _ _ (O.le_refl h) h0
  rw [show K.add h K.zero = h by lib_ring, hh] at this; exact this

/-- h^(a+b) ≤ h^a -/
theorem pw_anti (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (a b : Nat) :
    O.le (pwR K h (a + b)) (pwR K h a) := by
  rw [pw_add K h a b]
  have p := AreaLower.pw_nn K O h h0 h1 a
  have hl1 := h_le_one K O h hh h0
  have q : O.le (pwR K h b) K.one := by
    induction b with
    | zero => exact O.le_refl _
    | succ b ih =>
      show O.le (K.mul (pwR K h b) h) K.one
      have u := O.mul_le_mul_right _ _ h ih h0
      exact O.le_trans _ _ _ u (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) hl1)
  have := O.mul_le_mul_right _ _ (pwR K h a) q p
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- 4·h^(c+2) = h^c -/
theorem four_pw (h : R) (hh : K.add h h = K.one) (c : Nat) :
    K.add (K.add (pwR K h (c + 2)) (pwR K h (c + 2))) (K.add (pwR K h (c + 2)) (pwR K h (c + 2))) = pwR K h c := by
  show K.add (K.add (K.mul (K.mul (pwR K h c) h) h) (K.mul (K.mul (pwR K h c) h) h))
      (K.add (K.mul (K.mul (pwR K h c) h) h) (K.mul (K.mul (pwR K h c) h) h)) = pwR K h c
  calc _ = K.mul (pwR K h c) (K.mul (K.add h h) (K.add h h)) := by lib_ring
    _ = pwR K h c := by rw [hh]; lib_ring

/-- **one sharpening step**: σ ≤ h^(c+2) gives (4σ)⁴ ≤ h^(4c) -/
theorem step_bound (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (σ : R)
    (hσ : O.le K.zero σ) (c : Nat) (hc : O.le σ (pwR K h (c + 2))) :
    O.le (pwR K (K.add (K.add σ σ) (K.add σ σ)) 4) (pwR K h (c * 4)) := by
  have s4 : O.le (K.add (K.add σ σ) (K.add σ σ)) (pwR K h c) := by
    rw [← four_pw K h hh c]
    exact O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ hc hc) (O.add_le_add _ _ _ _ hc hc)
  have n4 : O.le K.zero (K.add (K.add σ σ) (K.add σ σ)) :=
    O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ hσ hσ) (O.add_le_add _ _ _ _ hσ hσ))
  have := SU2Strong4D.pw_mono K O h1 _ _ n4 s4 4
  rw [Migdal.pw_pw] at this
  exact this

/-- the first step: (4/7)⁴ ≤ h³ (2048 ≤ 2401) -/
theorem first_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) :
    O.le (pwR K (K.add (K.add (RefScalar.rat K O F 1 7) (RefScalar.rat K O F 1 7))
      (K.add (RefScalar.rat K O F 1 7) (RefScalar.rat K O F 1 7))) 4) (pwR K h (1 + 2)) := by
  have p := SU2CharExp.pos_of_ge_one K O h1 h10 7 (by decide)
  have m := RefScalar.rat_mul K O F h1 h10 1 7 (by decide)
  rw [SU2CharExp.cN_one] at m
  generalize RefScalar.rat K O F 1 7 = r at m ⊢
  rw [HeatLadder.pw4 K]
  have D0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ p.1 p.1) (O.mul_nonneg _ _ p.1 p.1))
    (SU2CharExp.cN_nn K O h1 8)
  have p8 := SU2CharExp.pos_of_ge_one K O h1 h10 8 (by decide)
  have p49 := PairLo.mul_ne K O _ _ p.1 p.2 p.2
  have n49 := O.mul_nonneg _ _ p.1 p.1
  have Dn : K.mul (K.mul (K.mul (cN K 7) (cN K 7)) (K.mul (cN K 7) (cN K 7))) (cN K 8) ≠ K.zero :=
    PairLo.mul_ne K O _ _ (O.mul_nonneg _ _ n49 n49) (PairLo.mul_ne K O _ _ n49 p49 p49) p8.2
  refine O.pos_cancel _ _ _ D0 Dn ?_
  have e8 : K.mul (pwR K h (1 + 2)) (cN K 8) = K.one := by
    show K.mul (K.mul (K.mul (K.mul K.one h) h) h) (cN K 8) = K.one
    rw [show (8 : Nat) = 1 + 1 + (1 + 1) + (1 + 1 + (1 + 1)) from rfl]
    repeat rw [cN_add]
    rw [SU2CharExp.cN_one]
    calc _ = K.mul (K.mul (K.add h h) (K.add h h)) (K.add h h) := by lib_ring
      _ = K.one := by rw [hh]; lib_ring
  have eL : K.mul (K.mul (K.mul (K.add (K.add r r) (K.add r r)) (K.add (K.add r r) (K.add r r)))
      (K.mul (K.add (K.add r r) (K.add r r)) (K.add (K.add r r) (K.add r r))))
      (K.mul (K.mul (K.mul (cN K 7) (cN K 7)) (K.mul (cN K 7) (cN K 7))) (cN K 8)) = cN K 2048 := by
    calc _ = K.mul (cN K 2048) (K.mul (K.mul (K.mul r (cN K 7)) (K.mul r (cN K 7))) (K.mul (K.mul r (cN K 7)) (K.mul r (cN K 7)))) := by
          rw [show (2048 : Nat) = 4 * 4 * (4 * 4) * 8 from rfl]
          repeat rw [SU2CharExp.cN_mul]
          rw [show (4 : Nat) = 1 + 1 + (1 + 1) from rfl]
          repeat rw [cN_add]
          rw [SU2CharExp.cN_one]
          lib_ring
      _ = cN K 2048 := by rw [m]; lib_ring
  have eR : K.mul (pwR K h (1 + 2)) (K.mul (K.mul (K.mul (cN K 7) (cN K 7)) (K.mul (cN K 7) (cN K 7))) (cN K 8)) = cN K 2401 := by
    calc _ = K.mul (K.mul (pwR K h (1 + 2)) (cN K 8)) (K.mul (K.mul (cN K 7) (cN K 7)) (K.mul (cN K 7) (cN K 7))) := by lib_ring
      _ = cN K 2401 := by
        rw [e8, show (2401 : Nat) = 7 * 7 * (7 * 7) from rfl]
        repeat rw [SU2CharExp.cN_mul]
        lib_ring
  rw [eL, eR]
  exact SU2CharExp.cN_mono K O h1 _ _ (by decide)

/-! ### the sharpening sequence -/

/-- σ_0 = 1/7, σ_{j+1} = (4σ_j)⁴ -/
def sig : Nat → R
  | 0 => RefScalar.rat K O F 1 7
  | j + 1 => pwR K (K.add (K.add (sig j) (sig j)) (K.add (sig j) (sig j))) 4

theorem sig_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) : ∀ j, O.le K.zero (sig K O F j)
  | 0 => RefScalar.rat_nn K O F h1 h10 1 7 (by decide)
  | j + 1 => AreaLower.pw_nn K O _ (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring))
      (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (sig_nn h1 h10 j) (sig_nn h1 h10 j))
        (O.add_le_add _ _ _ _ (sig_nn h1 h10 j) (sig_nn h1 h10 j)))) h1 4

/-- σ_{4+j} ≤ h²⁴ -/
theorem sig_small (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) :
    ∀ j, O.le (sig K O F (4 + j)) (pwR K h (22 + 2)) := by
  have s1 : O.le (sig K O F 1) (pwR K h (1 + 2)) := first_step K O F h1 h10 h hh
  have s2 : O.le (sig K O F 2) (pwR K h (2 + 2)) :=
    step_bound K O h1 h hh h0 _ (sig_nn K O F h1 h10 1) 1 s1
  have s3 : O.le (sig K O F 3) (pwR K h (6 + 2)) :=
    step_bound K O h1 h hh h0 _ (sig_nn K O F h1 h10 2) 2 s2
  have s4 : O.le (sig K O F 4) (pwR K h (22 + 2)) :=
    O.le_trans _ _ _ (step_bound K O h1 h hh h0 _ (sig_nn K O F h1 h10 3) 6 s3) (pw_anti K O h1 h hh h0 24 0)
  intro j
  induction j with
  | zero => exact s4
  | succ j ih =>
    exact O.le_trans _ _ _ (step_bound K O h1 h hh h0 _ (sig_nn K O F h1 h10 (4 + j)) 22 ih)
      (pw_anti K O h1 h hh h0 24 64)

end GapSig

#print axioms GapSig.pw_add
#print axioms GapSig.h_le_one
#print axioms GapSig.pw_anti
#print axioms GapSig.four_pw
#print axioms GapSig.step_bound
#print axioms GapSig.first_step
#print axioms GapSig.sig_nn
#print axioms GapSig.sig_small
