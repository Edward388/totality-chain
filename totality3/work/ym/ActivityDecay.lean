/-
  ym/ActivityDecay — T45, G29: the polymer activity of the Migdal flow decays exponentially. If 1 :: a ∈ Cone(2⁻⁸), then
  after k steps the non-trivial part f = Σ_{n≥1} a_n χ_n of the weight obeys |f| ≤ 2·2^{-(16k+30)} for every family χ with
  |χ_n| ≤ n+1 (MigdalDecay.mk_decay + ConeGap.activity with r = 2^{-(4k+8)}, x = 4r⁴ = 2^{-(16k+30)}).
  Lean 4 core only, no axioms.
-/
import ym.MigdalDecay
import ym.ConeGap

namespace ActivityDecay

open YMChain LinkIntegral SU2Char ConeBound MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem four_h (h : R) (hh : K.add h h = K.one) (k : Nat) : K.mul (four K) (pwR K h (k + 2)) = pwR K h k := by
  have th : K.mul (SU2Strong4D.two K) h = K.one := by
    show K.mul (K.add K.one K.one) h = K.one; rw [DetChain.right_distrib, K.one_mul, hh]
  have fh : K.mul (four K) (K.mul h h) = K.one := by
    show K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) (K.mul h h) = K.one
    have : K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) (K.mul h h)
        = K.mul (K.mul (SU2Strong4D.two K) h) (K.mul (SU2Strong4D.two K) h) := by lib_ring
    rw [this, th, K.one_mul]
  show K.mul (four K) (K.mul (K.mul (pwR K h k) h) h) = pwR K h k
  have : K.mul (four K) (K.mul (K.mul (pwR K h k) h) h) = K.mul (pwR K h k) (K.mul (four K) (K.mul h h)) := by lib_ring
  rw [this, fh, K.mul_comm, K.one_mul]

theorem half_add (h : R) (hh : K.add h h = K.one) (n : Nat) : K.add (pwR K h (n + 1)) (pwR K h (n + 1)) = pwR K h n := by
  show K.add (K.mul (pwR K h n) h) (K.mul (pwR K h n) h) = pwR K h n
  have d : K.add (K.mul (pwR K h n) h) (K.mul (pwR K h n) h) = K.mul (pwR K h n) (K.add h h) := by lib_ring
  rw [d, hh, K.mul_comm, K.one_mul]

/-- **Activity decay along the flow:** |Σ_{n≥1} a_n^{(k)} χ_n| ≤ 2·2^{-(16k+30)}. -/
theorem activity_decay (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (a : List R) (ha : Bd K O (pwR K h 8) 0 (K.one :: a)) (L k : Nat) (χ : Nat → R)
    (hχ : ∀ j, O.le (K.neg (cN K (j + 1))) (χ j) ∧ O.le (χ j) (cN K (j + 1))) :
    O.le (K.neg (K.add (pwR K h (16 * k + 30)) (pwR K h (16 * k + 30)))) (SU2Char.dot K 1 (mkIt K O F L a k) χ) ∧
      O.le (SU2Char.dot K 1 (mkIt K O F L a k) χ) (K.add (pwR K h (16 * k + 30)) (pwR K h (16 * k + 30))) := by
  have hle : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  have b := MigdalDecay.mk_decay K O F h1 h10 h hh h0 a ha L k
  have hx : K.mul (four K) (pwR K (pwR K h (4 * k + 8)) 4) = pwR K h (16 * k + 30) := by
    have e : (4 * k + 8) * 4 = (16 * k + 30) + 2 := by lib_nat
    rw [Migdal.pw_pw, e, four_h K h hh]
  have hxx : O.le (K.add (pwR K h (16 * k + 30)) (pwR K h (16 * k + 30))) K.one := by
    have e : 16 * k + 30 = (16 * k + 29) + 1 := by lib_nat
    rw [e, half_add K h hh]
    exact pw_anti K O h1 h h0 hle _ 0 (Nat.zero_le _)
  have r := ConeGap.activity K O h1 (pwR K h (4 * k + 8)) _ (AreaLower.pw_nn K O h h0 h1 _) hx hxx 1 _ b.2 χ hχ
  have p1 : pwR K (pwR K h (16 * k + 30)) 1 = pwR K h (16 * k + 30) := by
    show K.mul K.one (pwR K h (16 * k + 30)) = _; rw [K.one_mul]
  rw [p1] at r; exact r

end ActivityDecay

#print axioms ActivityDecay.four_h
#print axioms ActivityDecay.half_add
#print axioms ActivityDecay.activity_decay
