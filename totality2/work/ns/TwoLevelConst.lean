/-
  ns/TwoLevelConst.lean — T37 cycle 849 (goal G559): TwoLevel with a uniform remainder bound, over any ring with a
  positive cone (ℚ included): if 4E_{t+1} + 7G_{t+1} ≤ 4E_t + G_t + 4R_t and R_t ≤ ρ for every t, then
    (4E_T + G_T) + 6·Σ_{t<T} G_{t+1} ≤ (4E_0 + G_0) + 4·T·ρ      (T·ρ = castN T · ρ).
  With LowCFL this is the CFL-version weighted bound once ρ bounds 2hB_t + hX_t + 2q_t.

  Lean 4 core plus ns/TwoLevel (two_level), ns/RatModelU (sumN_const_g), ns/DyadicLarge (sum_le), lib/RingTac.
-/
import ns.TwoLevel
import ns.RatModelU

namespace TwoLevelConst
open DetChain NSChain LibRing DyadicLarge TwoLevel RatModelU

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem two_level_const (E G Rr : Nat → R) (rho : R)
    (st : ∀ t, Le K P (K.add (c4 K (E (t + 1))) (c7 K (G (t + 1)))) (K.add (K.add (c4 K (E t)) (G t)) (c4 K (Rr t))))
    (hR : ∀ t, Le K P (Rr t) rho) (T : Nat) :
    Le K P (K.add (K.add (c4 K (E T)) (G T)) (c6 K (sumN K (fun t => G (t + 1)) T)))
      (K.add (K.add (c4 K (E 0)) (G 0)) (c4 K (K.mul (castN K T) rho))) := by
  have tl := two_level K P E G Rr st T
  have sR := sum_le K P _ _ hR T
  rw [sumN_const_g] at sR
  have c := le_add' K P _ _ _ _ (le_refl' K P (K.add (c4 K (E 0)) (G 0)))
    (show Le K P (c4 K (sumN K Rr T)) (c4 K (K.mul (castN K T) rho)) from by
      unfold c4; exact le_add' K P _ _ _ _ (le_add' K P _ _ _ _ sR sR) (le_add' K P _ _ _ _ sR sR))
  exact le_trans' K P _ _ _ tl c

end Gen

end TwoLevelConst

#print axioms TwoLevelConst.two_level_const
