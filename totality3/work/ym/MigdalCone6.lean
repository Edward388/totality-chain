/-
  ym/MigdalCone6 — T45, G38: one 4D Migdal step maps Cone(2⁻⁶) into Cone(2⁻⁸) (mk_cone with r = h⁶, r₁ = h⁴, r₂ = h²),
  so a flow that reaches Cone(2⁻⁶) at step k is in Cone(2⁻⁸) from step k + 1 on (cone6_forever). Lean 4 core only, no axioms.
-/
import ym.MigdalDecay
import ym.ActivityDecay

namespace MigdalCone6

open YMChain LinkIntegral SU2Char ConeBound MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem mk_6_8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (a : List R) (ha : Bd K O (pwR K h 6) 0 (K.one :: a)) (L : Nat) :
    Bd K O (pwR K h 8) 0 (mk K O F L a) := by
  have hle : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  have pn : ∀ n, O.le K.zero (pwR K h n) := fun n => AreaLower.pw_nn K O h h0 h1 n
  have pa : ∀ m n, m ≤ n → O.le (pwR K h n) (pwR K h m) := fun m n hmn => pw_anti K O h1 h h0 hle n m hmn
  have f4 := ActivityDecay.four_h K h hh
  have fr : O.le (K.mul (four K) (pwR K h 6)) K.one := by rw [f4 4]; exact pa 0 4 (Nat.zero_le _)
  have fr1 : O.le (K.mul (four K) (pwR K h 4)) K.one := by rw [f4 2]; exact pa 0 2 (Nat.zero_le _)
  have s1 : O.le (K.mul (four K) (pwR K (pwR K h 6) 3)) (pwR K (pwR K h 4) 4) := by
    rw [Migdal.pw_pw, Migdal.pw_pw, show 6 * 3 = 16 + 2 from rfl, f4 16]; exact O.le_refl _
  have s2 : O.le (K.mul (four K) (pwR K (pwR K h 4) 3)) (pwR K (pwR K h 2) 4) := by
    rw [Migdal.pw_pw, Migdal.pw_pw, show 4 * 3 = 10 + 2 from rfl, f4 10]; exact pa (2 * 4) 10 (by decide)
  have b := mk_cone K O F h1 h10 (pwR K h 6) (pwR K h 4) (pwR K h 2) (pn 6) fr (pn 4) fr1 (pn 2) s1 s2 a ha L L
  rw [Migdal.pw_pw] at b
  exact b

/-- **Cone(2⁻⁶) at step k ⇒ Cone(2⁻⁸) at every step k + 1 + j.** -/
theorem cone6_forever (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (L : Nat) (a : List R) (k : Nat)
    (hk : Bd K O (pwR K h 6) 0 (K.one :: mkIt K O F L a k)) :
    ∀ j, Bd K O (pwR K h 8) 0 (K.one :: mkIt K O F L a (k + 1 + j)) := by
  have b := mk_6_8 K O F h1 h10 h hh h0 _ hk L
  rw [mk_head K O F h1 h10 _ _ hk L] at b
  intro j
  have e : ∀ j, mkIt K O F L a (k + 1 + j) = mkIt K O F L (mkIt K O F L a (k + 1)) j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      show (mk K O F L (mkIt K O F L a (k + 1 + j))).tail = (mk K O F L (mkIt K O F L (mkIt K O F L a (k + 1)) j)).tail
      rw [ih]
  rw [e j]
  exact mk_forever K O F h1 h10 h hh h0 _ b L j

end MigdalCone6

#print axioms MigdalCone6.mk_6_8
#print axioms MigdalCone6.cone6_forever
