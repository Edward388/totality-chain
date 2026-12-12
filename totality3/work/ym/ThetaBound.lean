/-
  ym/ThetaBound — T45, G78m route (f), part 4b: ϑ₄ is small, by two duplications (division free).
  With a = ϑ₃⁽ᴺ⁾(y), b = ϑ₄⁽ᴺ⁾(y), a₂ = ϑ₃⁽ᴺ⁾(y²) and the box errors
      B₁ = (2N+1)·2 y^{(N+1)²},   B₂ = (2N+1)·2 (y²)^{(N+1)²}:
      −B₁ a₂² ≤ a · a₂² · b ≤ (1 + B₂)² + B₁ a₂²                                   (th4_bound)
  i.e. |ϑ₄(y)| ≲ 1/(ϑ₃(y) ϑ₃(y²)²) = O((1 − y)^{3/2}) by ThetaLow.th3_low.
  Ingredients: dup_err at y and at y², |ϑ₄⁽ᴺ⁾| ≤ 1 (th4_unit: alternating tail), squares of bounded numbers.
  Lean 4 core only, no axioms.
-/
import ym.ThetaLow

namespace ThetaBound

open YMChain LinkIntegral SU2Char ThetaDup3 ThetaDup5

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem tS_ext (f g : Nat → R) (h : ∀ c, f c = g c) : ∀ N, AltDiff.tS K f N = AltDiff.tS K g N
  | 0 => h 0
  | N + 1 => by
    show K.add (AltDiff.tS K f N) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (f (N + 1))))
      = K.add (AltDiff.tS K g N) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (g (N + 1))))
    rw [tS_ext f g h N, h (N + 1)]

/-- (y²)^n = y^{2n} -/
theorem pw_sq (y : R) (n : Nat) : pwR K (K.mul y y) n = pwR K y (2 * n) := by
  rw [HeatDec.pw_mul_pw, ← GKS.pwR_add, show n + n = 2 * n by lib_nat]

/-- |ϑ₄⁽ᴺ⁾| ≤ 1 for a nonincreasing nonnegative g with g 0 = 1 -/
theorem th4_unit (h1 : O.le K.zero K.one) (g : Nat → R) (hdec : ∀ c, O.le (g (c + 1)) (g c))
    (hnn : ∀ c, O.le K.zero (g c)) (hg0 : g 0 = K.one) (N : Nat) :
    O.le (K.neg K.one) (AltDiff.tS K g N) ∧ O.le (AltDiff.tS K g N) K.one := by
  have hs : AltDiff.tS K g N = K.add (AltDiff.tS K g 0)
      (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (0 + 1)) (altT K g (0 + 1) N))) :=
    (congrArg (AltDiff.tS K g) (Nat.zero_add N)).symm.trans (tS_split K g 0 N)
  have hA := altT_bnd K O g hdec hnn N 1
  have hA1 : O.le (altT K g 1 N) K.one := by rw [← hg0]; exact O.le_trans _ _ _ hA.2 (hdec 0)
  rw [hs]
  show O.le (K.neg K.one) (K.add (g 0) (K.mul (AltDiff.two K) (K.mul (K.neg K.one) (altT K g 1 N))))
    ∧ O.le (K.add (g 0) (K.mul (AltDiff.two K) (K.mul (K.neg K.one) (altT K g 1 N)))) K.one
  rw [hg0]
  generalize altT K g 1 N = A at hA hA1 ⊢
  have ea : K.add (K.add K.one (K.mul (AltDiff.two K) (K.mul (K.neg K.one) A))) (K.neg (K.neg K.one))
      = K.mul (AltDiff.two K) (K.add K.one (K.neg A)) := by
    unfold AltDiff.two; lib_ring
  have eb : K.add K.one (K.neg (K.add K.one (K.mul (AltDiff.two K) (K.mul (K.neg K.one) A))))
      = K.mul (AltDiff.two K) A := by
    unfold AltDiff.two; lib_ring
  constructor
  · apply ThetaLow.le_of_sub K O
    rw [ea]
    exact O.mul_nonneg _ _ (two_nn K O h1) (AltSum.le_sub K O _ _ hA1)
  · apply ThetaLow.le_of_sub K O
    rw [eb]
    exact O.mul_nonneg _ _ (two_nn K O h1) hA.1

/-- x² ≥ 0 -/
theorem sq_nn (x : R) : O.le K.zero (K.mul x x) := by
  cases O.le_total K.zero x with
  | inl h => exact O.mul_nonneg _ _ h h
  | inr h =>
    have h' : O.le K.zero (K.neg x) := by
      have := Signed.neg_le_neg K O _ _ h
      rw [show K.neg K.zero = K.zero by lib_ring] at this
      exact this
    rw [show K.mul x x = K.mul (K.neg x) (K.neg x) by lib_ring]
    exact O.mul_nonneg _ _ h' h'

/-- −c ≤ x ≤ c ⇒ x² ≤ c² -/
theorem sq_le (c x : R) (h : O.le (K.neg c) x ∧ O.le x c) : O.le (K.mul x x) (K.mul c c) := by
  apply ThetaLow.le_of_sub K O
  have p1 : O.le K.zero (K.add c (K.neg x)) := AltSum.le_sub K O _ _ h.2
  have p2 : O.le K.zero (K.add c x) := by
    have := O.add_le_add _ _ _ _ (O.le_refl c) h.1
    rw [show K.add c (K.neg c) = K.zero by lib_ring] at this
    exact this
  rw [show K.add (K.mul c c) (K.neg (K.mul x x)) = K.mul (K.add c (K.neg x)) (K.add c x) by lib_ring]
  exact O.mul_nonneg _ _ p1 p2

theorem sumN_const_nn (b : R) (hb : O.le K.zero b) : ∀ n, O.le K.zero (QBinom.sumN K (fun _ => b) n)
  | 0 => O.le_refl _
  | n + 1 => by
    have := O.add_le_add _ _ _ _ (sumN_const_nn b hb n) hb
    rw [K.zero_add] at this
    exact this

/-- **ϑ₄ is small**: −B₁ a₂² ≤ a a₂² b ≤ (1 + B₂)² + B₁ a₂² -/
theorem th4_bound (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (N : Nat) :
    O.le (K.neg (K.mul (QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1)))) (2 * N + 1))
        (K.mul (AltDiff.tU K (fun c => pwR K (K.mul y y) (c * c)) N) (AltDiff.tU K (fun c => pwR K (K.mul y y) (c * c)) N))))
      (K.mul (AltDiff.tU K (fun c => pwR K y (c * c)) N)
        (K.mul (K.mul (AltDiff.tU K (fun c => pwR K (K.mul y y) (c * c)) N) (AltDiff.tU K (fun c => pwR K (K.mul y y) (c * c)) N))
          (AltDiff.tS K (fun c => pwR K y (c * c)) N)))
    ∧ O.le (K.mul (AltDiff.tU K (fun c => pwR K y (c * c)) N)
        (K.mul (K.mul (AltDiff.tU K (fun c => pwR K (K.mul y y) (c * c)) N) (AltDiff.tU K (fun c => pwR K (K.mul y y) (c * c)) N))
          (AltDiff.tS K (fun c => pwR K y (c * c)) N)))
      (K.add (K.mul (K.add K.one (QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (pwR K (K.mul y y) ((N + 1) * (N + 1)))) (2 * N + 1)))
                    (K.add K.one (QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (pwR K (K.mul y y) ((N + 1) * (N + 1)))) (2 * N + 1))))
        (K.mul (QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1)))) (2 * N + 1))
          (K.mul (AltDiff.tU K (fun c => pwR K (K.mul y y) (c * c)) N) (AltDiff.tU K (fun c => pwR K (K.mul y y) (c * c)) N)))) := by
  have hyy0 : O.le K.zero (K.mul y y) := O.mul_nonneg _ _ hy0 hy0
  have hyy1 : O.le (K.mul y y) K.one := by
    have := O.mul_le_mul_right _ _ _ hy1 hy0
    rw [K.one_mul] at this
    exact O.le_trans _ _ _ this hy1
  obtain ⟨E1, e1, l1, u1⟩ := dup_err K O h1 y hy0 hy1 N
  obtain ⟨E2, e2, l2, u2⟩ := dup_err K O h1 (K.mul y y) hyy0 hyy1 N
  have hb2 : AltDiff.tS K (f2 K y) N = AltDiff.tS K (fun c => pwR K (K.mul y y) (c * c)) N :=
    tS_ext K _ _ (fun c => (pw_sq K y (c * c)).symm) N
  rw [hb2] at e1
  -- b₄ = ϑ₄⁽ᴺ⁾(y⁴) ∈ [−1, 1]
  have hdec4 : ∀ c, O.le (f2 K (K.mul y y) (c + 1)) (f2 K (K.mul y y) c) := fun c =>
    ConeBound.pw_anti K O h1 _ hyy0 hyy1 _ _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.le_succ c) (Nat.le_succ c)))
  have u4 := th4_unit K O h1 (f2 K (K.mul y y)) hdec4 (fun c => pw_nn K O _ hyy0 h1 _) rfl N
  have q4 := sq_le K O K.one _ u4
  rw [K.one_mul] at q4
  have n4 := sq_nn K O (AltDiff.tS K (f2 K (K.mul y y)) N)
  generalize AltDiff.tS K (f2 K (K.mul y y)) N = b4 at e2 q4 n4
  generalize QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1)))) (2 * N + 1) = B1 at l1 u1 ⊢
  generalize QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (pwR K (K.mul y y) ((N + 1) * (N + 1)))) (2 * N + 1) = B2 at l2 u2 ⊢
  generalize AltDiff.tU K (fun c => pwR K y (c * c)) N = a at e1 ⊢
  generalize AltDiff.tS K (fun c => pwR K y (c * c)) N = b at e1 ⊢
  generalize AltDiff.tU K (fun c => pwR K (K.mul y y) (c * c)) N = a2 at e2 ⊢
  generalize AltDiff.tS K (fun c => pwR K (K.mul y y) (c * c)) N = b2 at e1 e2 ⊢
  -- X = a₂ b₂ ∈ [−(1 + B₂), 1 + B₂]
  have xl : O.le (K.neg (K.add K.one B2)) (K.mul a2 b2) := by
    rw [e2]
    have := O.add_le_add _ _ _ _ n4 l2
    rw [K.zero_add] at this
    apply O.le_trans _ _ _ _ this
    apply ThetaLow.le_of_sub K O
    rw [show K.add (K.neg B2) (K.neg (K.neg (K.add K.one B2))) = K.one by lib_ring]
    exact h1
  have xu : O.le (K.mul a2 b2) (K.add K.one B2) := by
    rw [e2]
    exact O.add_le_add _ _ _ _ q4 u2
  have hX := sq_le K O _ _ ⟨xl, xu⟩
  have ha2 := sq_nn K O a2
  have m1 := O.mul_le_mul_right _ _ _ u1 ha2
  have m0 : O.le (K.mul (K.neg B1) (K.mul a2 a2)) (K.mul E1 (K.mul a2 a2)) := O.mul_le_mul_right _ _ _ l1 ha2
  have key : K.mul a (K.mul (K.mul a2 a2) b) = K.add (K.mul (K.mul a2 b2) (K.mul a2 b2)) (K.mul E1 (K.mul a2 a2)) := by
    have s : K.mul a (K.mul (K.mul a2 a2) b) = K.mul (K.mul a2 a2) (K.mul a b) := by lib_ring
    rw [s, e1]
    lib_ring
  rw [key]
  constructor
  · have := O.add_le_add _ _ _ _ (sq_nn K O (K.mul a2 b2)) m0
    rw [K.zero_add, show K.mul (K.neg B1) (K.mul a2 a2) = K.neg (K.mul B1 (K.mul a2 a2)) by lib_ring] at this
    exact this
  · exact O.add_le_add _ _ _ _ hX m1

end ThetaBound

#print axioms ThetaBound.tS_ext
#print axioms ThetaBound.pw_sq
#print axioms ThetaBound.th4_unit
#print axioms ThetaBound.sq_nn
#print axioms ThetaBound.sq_le
#print axioms ThetaBound.sumN_const_nn
#print axioms ThetaBound.th4_bound
