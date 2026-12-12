/-
  ym/MigdalDecay — T45, G27: exponential decay inside the strong-coupling cone. With h = ½, one 4D Migdal step maps
  Cone(h^{4p+8}) into Cone(h^{4p+12}) (mk_cone with r = h^{4p+8}, r₁ = h^{2p+5}, r₂ = h^{p+3}); hence a flow that starts
  in Cone(2⁻⁸) lies in Cone(2^{-(4k+8)}) after k steps: every normalised character ratio decays like 2^{-4k}.
  Lean 4 core only, no axioms.
-/
import ym.MigdalCone
import lib.NatLe

namespace MigdalDecay

open YMChain LinkIntegral SU2Char ConeBound MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **One Migdal step gains a factor 2⁻⁴ in the cone rate:** Cone(h^{4p+8}) → Cone(h^{4p+12}). -/
theorem mk_gain (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (p : Nat) (a : List R) (ha : Bd K O (pwR K h (4 * p + 8)) 0 (K.one :: a)) (L : Nat) :
    Bd K O (pwR K h (4 * p + 12)) 0 (mk K O F L a) := by
  have hle : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  have th : K.mul (SU2Strong4D.two K) h = K.one := by
    show K.mul (K.add K.one K.one) h = K.one; rw [DetChain.right_distrib, K.one_mul, hh]
  have fh : K.mul (four K) (K.mul h h) = K.one := by
    show K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) (K.mul h h) = K.one
    have : K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) (K.mul h h)
        = K.mul (K.mul (SU2Strong4D.two K) h) (K.mul (SU2Strong4D.two K) h) := by lib_ring
    rw [this, th, K.one_mul]
  have pn : ∀ n, O.le K.zero (pwR K h n) := fun n => AreaLower.pw_nn K O h h0 h1 n
  have pa : ∀ m n, m ≤ n → O.le (pwR K h n) (pwR K h m) := fun m n hmn => pw_anti K O h1 h h0 hle n m hmn
  have four_h : ∀ k, K.mul (four K) (pwR K h (k + 2)) = pwR K h k := by
    intro k
    show K.mul (four K) (K.mul (K.mul (pwR K h k) h) h) = pwR K h k
    have : K.mul (four K) (K.mul (K.mul (pwR K h k) h) h) = K.mul (pwR K h k) (K.mul (four K) (K.mul h h)) := by lib_ring
    rw [this, fh, K.mul_comm, K.one_mul]
  have e0 : 4 * p + 8 = (4 * p + 6) + 2 := by lib_nat
  have e1 : 2 * p + 5 = (2 * p + 3) + 2 := by lib_nat
  have fr : O.le (K.mul (four K) (pwR K h (4 * p + 8))) K.one := by
    rw [e0, four_h]; exact pa 0 _ (Nat.zero_le _)
  have fr1 : O.le (K.mul (four K) (pwR K h (2 * p + 5))) K.one := by
    rw [e1, four_h]; exact pa 0 _ (Nat.zero_le _)
  have s1 : O.le (K.mul (four K) (pwR K (pwR K h (4 * p + 8)) 3)) (pwR K (pwR K h (2 * p + 5)) 4) := by
    have e : (4 * p + 8) * 3 = (12 * p + 22) + 2 := by lib_nat
    rw [Migdal.pw_pw, Migdal.pw_pw, e, four_h]
    exact pa _ _ (by lib_nat_le)
  have s2 : O.le (K.mul (four K) (pwR K (pwR K h (2 * p + 5)) 3)) (pwR K (pwR K h (p + 3)) 4) := by
    have e : (2 * p + 5) * 3 = (6 * p + 13) + 2 := by lib_nat
    rw [Migdal.pw_pw, Migdal.pw_pw, e, four_h]
    exact pa _ _ (by lib_nat_le)
  have b := mk_cone K O F h1 h10 (pwR K h (4 * p + 8)) (pwR K h (2 * p + 5)) (pwR K h (p + 3)) (pn _) fr (pn _) fr1
    (pn _) s1 s2 a ha L L
  have e : (p + 3) * 4 = 4 * p + 12 := by lib_nat
  rw [Migdal.pw_pw, e] at b
  exact b

/-- **Exponential decay of the Migdal flow inside the cone:** if 1 :: a ∈ Cone(2⁻⁸), then after k steps the flow is in
  Cone(2^{-(4k+8)}). -/
theorem mk_decay (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (a : List R) (ha : Bd K O (pwR K h 8) 0 (K.one :: a)) (L : Nat) :
    ∀ k, Bd K O (pwR K h (4 * k + 8)) 0 (K.one :: mkIt K O F L a k)
  | 0 => by
    have e : 4 * 0 + 8 = 8 := by lib_nat
    rw [e]; exact ha
  | k + 1 => by
    have ih := mk_decay h1 h10 h hh h0 a ha L k
    have g := mk_gain K O F h1 h10 h hh h0 k _ ih L
    rw [mk_head K O F h1 h10 _ _ ih L] at g
    have e : 4 * (k + 1) + 8 = 4 * k + 12 := by lib_nat
    rw [e]; exact g

end MigdalDecay

#print axioms MigdalDecay.mk_gain
#print axioms MigdalDecay.mk_decay
