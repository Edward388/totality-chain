/-
  ym/ThetaBound3 — T45, G78m 6f-A′-1 (amplification): ϑ₄ is small, by three duplications.
  With a = ϑ₃⁽ᴺ⁾(y), b = ϑ₄⁽ᴺ⁾(y), B(y) = (2N+1)·2 y^{(N+1)²} (the box error of ThetaDup5.dup_err):
    dup_step   |c · ϑ₄⁽ᴺ⁾(y²)| ≤ β  ⇒  −B(y) c² ≤ a · c² · b ≤ β² + B(y) c²       (one duplication, any scale c)
    th4_bound3 with y₂ = y², y₄ = y⁴, C = ϑ₃(y₂) ϑ₃(y₄)², β₁ = 1 + B(y₄), β₂ = β₁² + B(y₂) ϑ₃(y₄)²:
               −B(y) C² ≤ ϑ₃(y) C² ϑ₄(y) ≤ β₂² + B(y) C²
  i.e. |ϑ₄(y)| ≲ 1/(ϑ₃(y) ϑ₃(y²)² ϑ₃(y⁴)⁴) = O((1 − y)^{7/2}) (ThetaBound.th4_bound is the two-step case).
  Lean 4 core only, no axioms.
-/
import ym.ThetaBound

namespace ThetaBound3

open YMChain LinkIntegral SU2Char ThetaDup5 ThetaBound

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- ϑ₃⁽ᴺ⁾(y) = U_N(y^{c²}) -/
def th3 (y : R) (N : Nat) : R := AltDiff.tU K (fun c => pwR K y (c * c)) N

/-- ϑ₄⁽ᴺ⁾(y) = T_N(y^{c²}) -/
def th4 (y : R) (N : Nat) : R := AltDiff.tS K (fun c => pwR K y (c * c)) N

/-- box error (2N+1)·2 y^{(N+1)²} -/
def bx (y : R) (N : Nat) : R :=
  QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1)))) (2 * N + 1)

/-- 0 ≤ y ≤ 1 ⇒ 0 ≤ y² ≤ 1 -/
theorem sq_unit (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) :
    O.le K.zero (K.mul y y) ∧ O.le (K.mul y y) K.one := by
  refine ⟨O.mul_nonneg _ _ hy0 hy0, ?_⟩
  have := O.mul_le_mul_right _ _ _ hy1 hy0
  rw [K.one_mul] at this
  exact O.le_trans _ _ _ this hy1

/-- **one duplication at scale c** -/
theorem dup_step (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (N : Nat)
    (c β : R) (hc : O.le (K.neg β) (K.mul c (th4 K (K.mul y y) N)) ∧ O.le (K.mul c (th4 K (K.mul y y) N)) β) :
    O.le (K.neg (K.mul (bx K y N) (K.mul c c))) (K.mul (th3 K y N) (K.mul (K.mul c c) (th4 K y N)))
    ∧ O.le (K.mul (th3 K y N) (K.mul (K.mul c c) (th4 K y N))) (K.add (K.mul β β) (K.mul (bx K y N) (K.mul c c))) := by
  obtain ⟨E, e, l, u⟩ := dup_err K O h1 y hy0 hy1 N
  have hb2 : AltDiff.tS K (f2 K y) N = th4 K (K.mul y y) N :=
    tS_ext K _ _ (fun c => (pw_sq K y (c * c)).symm) N
  rw [hb2] at e
  change K.mul (th3 K y N) (th4 K y N) = K.add (K.mul (th4 K (K.mul y y) N) (th4 K (K.mul y y) N)) E at e
  change O.le (K.neg (bx K y N)) E at l
  change O.le E (bx K y N) at u
  have hX := sq_le K O _ _ hc
  have nX := sq_nn K O (K.mul c (th4 K (K.mul y y) N))
  have hcc := sq_nn K O c
  have m1 := O.mul_le_mul_right _ _ _ u hcc
  have m0 := O.mul_le_mul_right _ _ _ l hcc
  generalize th3 K y N = a at e ⊢
  generalize th4 K y N = b at e ⊢
  generalize th4 K (K.mul y y) N = b2 at e hX nX ⊢
  generalize bx K y N = B at m0 m1 ⊢
  have key : K.mul a (K.mul (K.mul c c) b) = K.add (K.mul (K.mul c b2) (K.mul c b2)) (K.mul E (K.mul c c)) := by
    have s : K.mul a (K.mul (K.mul c c) b) = K.mul (K.mul c c) (K.mul a b) := by lib_ring
    rw [s, e]
    lib_ring
  rw [key]
  constructor
  · have := O.add_le_add _ _ _ _ nX m0
    rw [K.zero_add, show K.mul (K.neg B) (K.mul c c) = K.neg (K.mul B (K.mul c c)) by lib_ring] at this
    exact this
  · exact O.add_le_add _ _ _ _ hX m1

/-- **ϑ₄ is small, three duplications** -/
theorem th4_bound3 (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (N : Nat) :
    O.le (K.neg (K.mul (bx K y N)
        (K.mul (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))
               (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N))))))
      (K.mul (th3 K y N)
        (K.mul (K.mul (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))
               (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N))))
          (th4 K y N)))
    ∧ O.le (K.mul (th3 K y N)
        (K.mul (K.mul (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))
               (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N))))
          (th4 K y N)))
      (K.add
        (K.mul
          (K.add (K.mul (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)) (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)))
            (K.mul (bx K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N))))
          (K.add (K.mul (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)) (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)))
            (K.mul (bx K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))))
        (K.mul (bx K y N)
          (K.mul (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))
                 (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))))) := by
  have q2 := sq_unit K O y hy0 hy1
  have q4 := sq_unit K O (K.mul y y) q2.1 q2.2
  have q8 := sq_unit K O (K.mul (K.mul y y) (K.mul y y)) q4.1 q4.2
  -- level 0: |ϑ₄(y⁸)| ≤ 1
  have hdec : ∀ c, O.le (pwR K (K.mul (K.mul (K.mul y y) (K.mul y y)) (K.mul (K.mul y y) (K.mul y y))) ((c + 1) * (c + 1)))
      (pwR K (K.mul (K.mul (K.mul y y) (K.mul y y)) (K.mul (K.mul y y) (K.mul y y))) (c * c)) := fun c =>
    ConeBound.pw_anti K O h1 _ q8.1 q8.2 _ _ (Nat.mul_le_mul (Nat.le_succ c) (Nat.le_succ c))
  have u8 := th4_unit K O h1 (fun c => pwR K (K.mul (K.mul (K.mul y y) (K.mul y y)) (K.mul (K.mul y y) (K.mul y y))) (c * c))
    hdec (fun c => pw_nn K O _ q8.1 h1 _) rfl N
  change O.le (K.neg K.one) (th4 K (K.mul (K.mul (K.mul y y) (K.mul y y)) (K.mul (K.mul y y) (K.mul y y))) N)
    ∧ O.le (th4 K (K.mul (K.mul (K.mul y y) (K.mul y y)) (K.mul (K.mul y y) (K.mul y y))) N) K.one at u8
  -- level 1 at y⁴, scale 1
  have hc1 : O.le (K.neg K.one) (K.mul K.one (th4 K (K.mul (K.mul (K.mul y y) (K.mul y y)) (K.mul (K.mul y y) (K.mul y y))) N))
      ∧ O.le (K.mul K.one (th4 K (K.mul (K.mul (K.mul y y) (K.mul y y)) (K.mul (K.mul y y) (K.mul y y))) N)) K.one := by
    rw [K.one_mul]; exact u8
  have s1 := dup_step K O h1 (K.mul (K.mul y y) (K.mul y y)) q4.1 q4.2 N K.one K.one hc1
  have hc2 : O.le (K.neg (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)))
        (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th4 K (K.mul (K.mul y y) (K.mul y y)) N))
      ∧ O.le (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th4 K (K.mul (K.mul y y) (K.mul y y)) N))
        (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)) := by
    have l := s1.1
    have u := s1.2
    generalize th3 K (K.mul (K.mul y y) (K.mul y y)) N = a4 at l u ⊢
    generalize th4 K (K.mul (K.mul y y) (K.mul y y)) N = b4 at l u ⊢
    generalize bx K (K.mul (K.mul y y) (K.mul y y)) N = B4 at l u ⊢
    rw [show K.mul a4 (K.mul (K.mul K.one K.one) b4) = K.mul a4 b4 by lib_ring,
      show K.neg (K.mul B4 (K.mul K.one K.one)) = K.neg B4 by lib_ring] at l
    rw [show K.mul a4 (K.mul (K.mul K.one K.one) b4) = K.mul a4 b4 by lib_ring,
      show K.add (K.mul K.one K.one) (K.mul B4 (K.mul K.one K.one)) = K.add K.one B4 by lib_ring] at u
    refine ⟨O.le_trans _ _ _ ?_ l, u⟩
    apply ThetaLow.le_of_sub K O
    rw [show K.add (K.neg B4) (K.neg (K.neg (K.add K.one B4))) = K.one by lib_ring]
    exact h1
  -- level 2 at y², scale ϑ₃(y⁴)
  have s2 := dup_step K O h1 (K.mul y y) q2.1 q2.2 N _ _ hc2
  have hc3 : O.le (K.neg (K.add (K.mul (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)) (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)))
            (K.mul (bx K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))))
        (K.mul (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))
          (th4 K (K.mul y y) N))
      ∧ O.le (K.mul (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))
          (th4 K (K.mul y y) N))
        (K.add (K.mul (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)) (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)))
            (K.mul (bx K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))) := by
    have l := s2.1
    have u := s2.2
    have nb := sq_nn K O (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N))
    generalize K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N) = b1 at l u nb ⊢
    generalize th3 K (K.mul y y) N = a2 at l u ⊢
    generalize th4 K (K.mul y y) N = b2 at l u ⊢
    generalize th3 K (K.mul (K.mul y y) (K.mul y y)) N = a4 at l u ⊢
    generalize bx K (K.mul y y) N = B2 at l u ⊢
    rw [show K.mul a2 (K.mul (K.mul a4 a4) b2) = K.mul (K.mul a2 (K.mul a4 a4)) b2 by lib_ring] at l u
    refine ⟨O.le_trans _ _ _ ?_ l, u⟩
    apply ThetaLow.le_of_sub K O
    rw [show K.add (K.neg (K.mul B2 (K.mul a4 a4))) (K.neg (K.neg (K.add (K.mul b1 b1) (K.mul B2 (K.mul a4 a4)))))
      = K.mul b1 b1 by lib_ring]
    exact nb
  -- level 3 at y
  exact dup_step K O h1 y hy0 hy1 N _ _ hc3

end ThetaBound3

#print axioms ThetaBound3.sq_unit
#print axioms ThetaBound3.dup_step
#print axioms ThetaBound3.th4_bound3
