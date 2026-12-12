/-
  ym/N0Core — T45, G78m 6f-A′-1d: reduction of coreP to the scale-free inequality core2.
    mul_le2     0 ≤ a ≤ b, 0 ≤ c ≤ d ⇒ ac ≤ bd
    core_red    A₈ ≤ A₄ ≤ A₂, all ≥ 0, β ≥ 0, X ≤ 1, and
                core2: 4β′ + (2+v)β + 2v A₄²A₈⁴E ≤ A A₄² A₈⁴ · W v
                ⇒ 4A₂²A₄²β′ + (2+v)A₈⁴β + 2vA₂²A₄⁴A₈⁴E ≤ S · W v      (the coreP shape)
    coreP_of    core2 at the actual theta sums ⇒ N0Inst.coreP      (monotonicity N0Aux.th3_sq_le)
  Lean 4 core only, no axioms.
-/
import ym.N0Inst

namespace N0Core

open YMChain LinkIntegral SU2Char ThetaBound3

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem mul_le2 (a b c d : R) (ha : O.le K.zero a) (hc : O.le K.zero c) (hab : O.le a b) (hcd : O.le c d) :
    O.le (K.mul a c) (K.mul b d) := by
  have hb : O.le K.zero b := O.le_trans _ _ _ ha hab
  have m1 := O.mul_le_mul_right _ _ _ hab hc
  have m2 := O.mul_le_mul_right _ _ _ hcd hb
  rw [K.mul_comm d b, K.mul_comm c b] at m2
  exact O.le_trans _ _ _ m1 m2

theorem core_red (h1 : O.le K.zero K.one) (A A2 A4 A8 W X β β' E : R)
    (hA : O.le K.zero A) (hA8 : O.le K.zero A8) (h84 : O.le A8 A4) (h42 : O.le A4 A2)
    (hβ : O.le K.zero β) (hX1 : O.le X K.one)
    (h2 : O.le (K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) β')
          (K.mul (K.add (K.add K.one K.one) (K.add K.one (K.neg X))) β))
          (K.mul (K.add (K.add K.one (K.neg X)) (K.add K.one (K.neg X))) (K.mul (K.mul A4 A4) (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) E))))
        (K.mul (K.mul A (K.mul (K.mul A4 A4) (K.mul (K.mul A8 A8) (K.mul A8 A8)))) (K.mul W (K.add K.one (K.neg X))))) :
    O.le (K.add (K.add
          (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) β')))
          (K.mul (K.add (K.add K.one K.one) (K.add K.one (K.neg X))) (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) β)))
          (K.mul (K.add (K.add K.one (K.neg X)) (K.add K.one (K.neg X)))
            (K.mul (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) (K.mul A4 A4))) (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) E))))
        (K.mul (K.mul (K.mul A (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) (K.mul A4 A4)))) (K.mul (K.mul A8 A8) (K.mul A8 A8)))
          (K.mul W (K.add K.one (K.neg X)))) := by
  have hA4 : O.le K.zero A4 := O.le_trans _ _ _ hA8 h84
  have hA2 : O.le K.zero A2 := O.le_trans _ _ _ hA4 h42
  have q24 : O.le K.zero (K.mul (K.mul A2 A2) (K.mul A4 A4)) := O.mul_nonneg _ _ (O.mul_nonneg _ _ hA2 hA2) (O.mul_nonneg _ _ hA4 hA4)
  -- A₈⁴ ≤ A₂² A₄²
  have p88 : O.le (K.mul A8 A8) (K.mul A2 A2) := mul_le2 K O _ _ _ _ hA8 hA8 (O.le_trans _ _ _ h84 h42) (O.le_trans _ _ _ h84 h42)
  have p84 : O.le (K.mul A8 A8) (K.mul A4 A4) := mul_le2 K O _ _ _ _ hA8 hA8 h84 h84
  have p8 : O.le (K.mul (K.mul A8 A8) (K.mul A8 A8)) (K.mul (K.mul A2 A2) (K.mul A4 A4)) :=
    mul_le2 K O _ _ _ _ (O.mul_nonneg _ _ hA8 hA8) (O.mul_nonneg _ _ hA8 hA8) p88 p84
  have hv : O.le K.zero (K.add K.one (K.neg X)) := AltSum.le_sub K O _ _ hX1
  have h2v : O.le K.zero (K.add (K.add K.one K.one) (K.add K.one (K.neg X))) :=
    N0Close.nn_add K O _ _ (N0Close.nn_add K O _ _ h1 h1) hv
  have d : O.le K.zero (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one (K.neg X))) β)
      (K.add (K.mul (K.mul A2 A2) (K.mul A4 A4)) (K.neg (K.mul (K.mul A8 A8) (K.mul A8 A8))))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ h2v hβ) (AltSum.le_sub K O _ _ p8)
  have m := O.mul_le_mul_right _ _ _ h2 q24
  have s1 := O.add_le_add _ _ _ _ (O.le_refl (K.add (K.add
          (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) β')))
          (K.mul (K.add (K.add K.one K.one) (K.add K.one (K.neg X))) (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) β)))
          (K.mul (K.add (K.add K.one (K.neg X)) (K.add K.one (K.neg X)))
            (K.mul (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) (K.mul A4 A4))) (K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) E))))) d
  rw [show ∀ z : R, K.add z K.zero = z from fun z => by lib_ring] at s1
  exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ (by lib_ring))))


/-- the scale-free size inequality -/
def core2P (x : R) (N : Nat) : Prop :=
  O.le (K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (N0Inst.bet K (K.mul x x) N))
        (K.mul (K.add (K.add K.one K.one) (K.add K.one (K.neg (K.mul x x)))) (N0Inst.bet K x N)))
        (K.mul (K.add (K.add K.one (K.neg (K.mul x x))) (K.add K.one (K.neg (K.mul x x))))
          (K.mul (K.mul (th3 K (K.mul (K.mul x x) (K.mul x x)) N) (th3 K (K.mul (K.mul x x) (K.mul x x)) N)) (K.mul (K.mul (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N) (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)) (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N) (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N))) (N0Inst.Ed K x N)))))
    (K.mul (K.mul (th3 K x N) (K.mul (K.mul (th3 K (K.mul (K.mul x x) (K.mul x x)) N) (th3 K (K.mul (K.mul x x) (K.mul x x)) N)) (K.mul (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N) (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)) (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N) (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)))))
      (K.mul (GaussVar2.W K x N) (K.add K.one (K.neg (K.mul x x)))))

theorem coreP_of (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (N : Nat)
    (h : core2P K O x N) : N0Inst.coreP K O x N := by
  have q2 := sq_unit K O x hx0 hx1
  have q4 := sq_unit K O (K.mul x x) q2.1 q2.2
  have q8 := sq_unit K O (K.mul (K.mul x x) (K.mul x x)) q4.1 q4.2
  have h84 : O.le (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N) (th3 K (K.mul (K.mul x x) (K.mul x x)) N) := N0Aux.th3_sq_le K O h1 (K.mul (K.mul x x) (K.mul x x)) q4.1 q4.2 N
  have h42 : O.le (th3 K (K.mul (K.mul x x) (K.mul x x)) N) (th3 K (K.mul x x) N) := N0Aux.th3_sq_le K O h1 (K.mul x x) q2.1 q2.2 N
  have hA8 := ThetaDBound.tU_nn K O h1 _ (fun c => ThetaDup5.pw_nn K O (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) q8.1 h1 (c * c)) N
  have hA := ThetaDBound.tU_nn K O h1 _ (fun c => ThetaDup5.pw_nn K O x hx0 h1 (c * c)) N
  have bxn : ∀ y, O.le K.zero y → O.le K.zero (bx K y N) := fun y hy =>
    ThetaBound.sumN_const_nn K O _ (O.mul_nonneg _ _ (ThetaDup5.two_nn K O h1) (ThetaDup5.pw_nn K O y hy h1 _)) _
  have hβ : O.le K.zero (N0Inst.bet K x N) :=
    O.le_trans _ _ _ (O.mul_nonneg _ _ (bxn x hx0) (ThetaBound.sq_nn K O _)) (N0Inst.bet_ge K O x N)
  exact core_red K O h1 (th3 K x N) (th3 K (K.mul x x) N) (th3 K (K.mul (K.mul x x) (K.mul x x)) N) (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N) (GaussVar2.W K x N) (K.mul x x) (N0Inst.bet K x N) (N0Inst.bet K (K.mul x x) N) (N0Inst.Ed K x N)
    hA hA8 h84 h42 hβ q2.2 h

/-- **R_0 ≥ R_1 at truncation J from the scale-free inequality** -/
theorem n0_pos2 (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (J : Nat)
    (h : core2P K O x (2 * J + 1)) (hv : K.add K.one (K.neg (K.mul x x)) ≠ K.zero)
    (hSA : K.mul (N0Inst.Sc K x (2 * J + 1)) (th3 K x (2 * J + 1)) ≠ K.zero) :
    O.le K.zero (N0Split.sumT K x J) :=
  N0Inst.n0_pos K O h1 x hx0 hx1 J (coreP_of K O h1 x hx0 hx1 (2 * J + 1) h) hv hSA

end N0Core

#print axioms N0Core.mul_le2
#print axioms N0Core.core_red
#print axioms N0Core.coreP_of
#print axioms N0Core.n0_pos2
