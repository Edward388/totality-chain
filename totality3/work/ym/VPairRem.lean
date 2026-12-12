/-
  ym/VPairRem — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e8′): the Boole-8 remainder of a quadratic weight.
  For P(e) = p₀ + p₁·e + p₂·e² (P3) and g[P]_e = P(e)·w^e·q^{e²} (R2aDiff.gq):
      abs_scale  |X| ≤ R, |p| ≤ c  ⇒  |p·X| ≤ c·R
      dlt8_P     Δ⁸g[P]_i = p₀·Δ⁸g[1]_i + (p₁·Δ⁸g[e]_i + p₂·Δ⁸g[e²]_i)
      alt8_P     Alt_m(Δ⁸g[P]) = p₀·Alt_m(Δ⁸g[1]) + (p₁·Alt_m(Δ⁸g[e]) + p₂·Alt_m(Δ⁸g[e²]))
      rem_P      |p_d| ≤ c_d, |Alt_m(Δ⁸g[e^d])| ≤ R_d  ⇒  |Alt_m(Δ⁸g[P])| ≤ c₀R₀ + (c₁R₁ + c₂R₂)
  (R_d from R2a7Rem0.rem0, R2a7Rem.rem1, R2a7Rem.rem2; P = VPairG.P via P_eq).
  Lean 4 core only, no axioms.
-/
import ym.VPairG
import ym.R2a7Rem0
import ym.VThetaLo
import ym.VHPart

namespace VPairRem

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- P(e) = p₀·1 + 1·(p₁·e + p₂·e²) -/
def P3 (p0 p1 p2 : R) (e : Nat) : R :=
  K.add (K.mul p0 K.one) (K.mul K.one (K.add (K.mul p1 (cN K e)) (K.mul p2 (K.mul (cN K e) (cN K e)))))

theorem P_eq (A B : R) (a e : Nat) :
    VPairG.P K A B a e
      = P3 K (K.add A (K.neg (K.mul B (K.mul (cN K a) (cN K a))))) (K.neg (K.mul (K.mul (cN K 2) (cN K a)) B)) (K.neg B) e := by
  unfold VPairG.P P3
  generalize cN K e = c
  generalize cN K a = ca
  generalize cN K 2 = c2
  lib_ring

theorem dlt8_P (p0 p1 p2 w q : R) (i : Nat) :
    BooleAlt.dltK K (R2aDiff.gq K (P3 K p0 p1 p2) w q) 8 i
      = K.add (K.mul p0 (BooleAlt.dltK K (R2aDiff.gq K (fun _ => K.one) w q) 8 i))
          (K.mul K.one (K.add (K.mul p1 (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w q) 8 i))
            (K.mul p2 (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w q) 8 i)))) := by
  show BooleAlt.dltK K (R2aDiff.gq K (fun e => K.add (K.mul p0 K.one)
      (K.mul K.one (K.add (K.mul p1 (cN K e)) (K.mul p2 (K.mul (cN K e) (cN K e)))))) w q) 8 i = _
  rw [R2aLin.dltK_congr K _ _ (fun e => R2aLin.gq_lin K p0 K.one (fun _ => K.one)
      (fun e => K.add (K.mul p1 (cN K e)) (K.mul p2 (K.mul (cN K e) (cN K e)))) w q e) 8 i,
    R2aLin.dltK_lin K p0 K.one _ _ 8 i,
    R2aLin.dltK_congr K _ _ (fun e => R2aLin.gq_lin K p1 p2 (fun e => cN K e) (fun e => K.mul (cN K e) (cN K e)) w q e) 8 i,
    R2aLin.dltK_lin K p1 p2 _ _ 8 i]

theorem alt8_P (p0 p1 p2 w q : R) (m : Nat) :
    BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (P3 K p0 p1 p2) w q) 8) m
      = K.add (K.mul p0 (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun _ => K.one) w q) 8) m))
          (K.mul K.one (K.add (K.mul p1 (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w q) 8) m))
            (K.mul p2 (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w q) 8) m)))) := by
  rw [R2aLin.alt_congr K _ _ (fun i => dlt8_P K p0 p1 p2 w q i) m, R2aLin.alt_lin K p0 K.one _ _ m,
    R2aLin.alt_lin K p1 p2 _ _ m]

/-- |X| ≤ R, |p| ≤ c ⇒ |p·X| ≤ c·R -/
theorem abs_scale (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X Rb p c : R)
    (hX : O.le (K.neg Rb) X ∧ O.le X Rb) (hp : O.le (K.neg c) p ∧ O.le p c) :
    O.le (K.neg (K.mul c Rb)) (K.mul p X) ∧ O.le (K.mul p X) (K.mul c Rb) := by
  have a1 := VHPart.le_sub K O _ _ hp.2
  have a2 := VHPart.le_sub K O _ _ hp.1
  have b1 := VHPart.le_sub K O _ _ hX.2
  have b2 := VHPart.le_sub K O _ _ hX.1
  have two0 : O.le K.zero (K.add K.one K.one) := O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ h1 h1)
  have two1 : K.add K.one K.one ≠ K.zero := by
    intro e
    have : O.le K.one K.zero := O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.le_refl K.one) h1) (R2aAbs.leq K O _ _ e))
    exact h10 (O.le_antisymm _ _ this h1)
  have u := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ a1 b2) (O.mul_nonneg _ _ a2 b1)
  have l := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ a2 b2) (O.mul_nonneg _ _ a1 b1)
  constructor
  · apply VThetaLo.le_of_sub_nn K O
    apply O.pos_cancel _ _ _ two0 two1
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ l (R2aAbs.leq K O _ _ (by lib_ring)))
  · apply VThetaLo.le_of_sub_nn K O
    apply O.pos_cancel _ _ _ two0 two1
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ u (R2aAbs.leq K O _ _ (by lib_ring)))

theorem add_abs (a A b B : R) (ha : O.le (K.neg A) a ∧ O.le a A) (hb : O.le (K.neg B) b ∧ O.le b B) :
    O.le (K.neg (K.add A B)) (K.add a b) ∧ O.le (K.add a b) (K.add A B) :=
  ⟨O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ ha.1 hb.1), O.add_le_add _ _ _ _ ha.2 hb.2⟩

/-- **the Boole-8 remainder of a quadratic weight** -/
theorem rem_P (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (p0 p1 p2 c0 c1 c2 R0 R1 R2 w q : R) (m : Nat)
    (hp0 : O.le (K.neg c0) p0 ∧ O.le p0 c0) (hp1 : O.le (K.neg c1) p1 ∧ O.le p1 c1) (hp2 : O.le (K.neg c2) p2 ∧ O.le p2 c2)
    (r0 : O.le (K.neg R0) (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun _ => K.one) w q) 8) m)
      ∧ O.le (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun _ => K.one) w q) 8) m) R0)
    (r1 : O.le (K.neg R1) (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w q) 8) m)
      ∧ O.le (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w q) 8) m) R1)
    (r2 : O.le (K.neg R2) (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w q) 8) m)
      ∧ O.le (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w q) 8) m) R2) :
    O.le (K.neg (K.add (K.mul c0 R0) (K.add (K.mul c1 R1) (K.mul c2 R2))))
        (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (P3 K p0 p1 p2) w q) 8) m)
      ∧ O.le (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (P3 K p0 p1 p2) w q) 8) m)
        (K.add (K.mul c0 R0) (K.add (K.mul c1 R1) (K.mul c2 R2))) := by
  rw [alt8_P K p0 p1 p2 w q m]
  have s := add_abs K O _ _ _ _ (abs_scale K O h1 h10 _ _ _ _ r0 hp0)
    (add_abs K O _ _ _ _ (abs_scale K O h1 h10 _ _ _ _ r1 hp1) (abs_scale K O h1 h10 _ _ _ _ r2 hp2))
  have e : ∀ y : R, K.mul K.one y = y := fun y => by lib_ring
  rw [e]
  exact s

end VPairRem

#print axioms VPairRem.P_eq
#print axioms VPairRem.dlt8_P
#print axioms VPairRem.alt8_P
#print axioms VPairRem.abs_scale
#print axioms VPairRem.add_abs
#print axioms VPairRem.rem_P
