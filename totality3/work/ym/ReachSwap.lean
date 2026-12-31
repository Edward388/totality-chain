/-
  ym/ReachSwap — T45, CL1-b3 (Band0, region of BandP, step 47m-11a): the exchange of two paths with sets of points which depend on the time.
  P_t and P'_t are sets which the paths of the cut kernel V1 cannot leave: from a point of P_t one step goes to P_(t+1) or has V1 = 0.
    StpP     the step inequality at the times t ≤ N, for the first points in P_t and P'_t only
    swap     **the exchange for the powers from StpP**, for paths which start in P_t and P'_t; the last points are any points
    starts   the first points exchanged: V1^T(y,z) V1^T(o,z0) E_T(z,z0) ≤ (Π c) E_0(y,o) V2^T(o,z) V2^T(y,z0) for y in P_0, o in P'_0
  Why: the last points in ym/CrossTwo are any good points, and a path can go far from the holonomy of its cell; the quadratic form with the holonomy of the cell
  as the background is close to the action only near the cell.  If V1 is cut to steps in which the holonomy moves little, P_t is a neighbourhood of the cell
  which grows slowly with t.  The probability of the steps which are cut is not treated here.  Lean 4 core only, no axioms.
-/
import ym.StartSwap

namespace ReachSwap

open YMChain UVRec GaussSum CellLoss CubeMono
open EndSwap (Ivr pc pc_nn two_I)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (w : A → R) (l : List A) (V1 V2 : A → A → R) (α β : Nat → A → A) (E : Nat → A → A → R) (c : Nat → R)
  (P P' : Nat → A → Prop) (N : Nat)

/-- **one step, at the times ≤ N and from the sets P, P' (open for the box)** -/
def StpP : Prop := ∀ t j, N = t + j → ∀ x x' y y', P t x → P' t x' → O.le (K.mul (K.mul (V1 x y) (V1 x' y')) (E (t + 1) y y'))
  (K.mul (c t) (K.mul (E t x x') (K.mul (V2 (α t x) (α (t + 1) y)) (V2 (β t x') (β (t + 1) y')))))

/-- the paths stay in the sets -/
def Rch (P : Nat → A → Prop) : Prop := ∀ t x y, P t x → V1 x y = K.zero ∨ P (t + 1) y

variable (w0 : ∀ z, O.le K.zero (w z)) (V10 : ∀ x y, O.le K.zero (V1 x y)) (V20 : ∀ x y, O.le K.zero (V2 x y)) (c0 : ∀ t, O.le K.zero (c t)) (E0 : ∀ t x y, O.le K.zero (E t x y))
  (S : StpP K O V1 V2 α β E c P P' N) (r1 : Rch K V1 P) (r2 : Rch K V1 P') (ia : Ivr K w l V2 α) (ib : Ivr K w l V2 β)

include w0 V10 V20 c0 E0 S r1 r2 ia ib in
/-- **the exchange for the powers** -/
theorem swap : ∀ n t, N = t + n → ∀ x x' y y', P t x → P' t x' → O.le (K.mul (K.mul (pow K w V1 l n x y) (pow K w V1 l n x' y')) (E (t + n + 1) y y'))
    (K.mul (pc K c t n) (K.mul (E t x x') (K.mul (pow K w V2 l n (α t x) (α (t + n + 1) y)) (pow K w V2 l n (β t x') (β (t + n + 1) y')))))
  | 0, t, eN, x, x', y, y', p, p' => S t 0 eN x x' y y' p p'
  | n + 1, t, eN, x, x', y, y', p, p' => by
    have ih := swap n (t + 1) (by rw [eN]; lib_nat)
    rw [show t + (n + 1) + 1 = t + 1 + n + 1 by lib_nat]
    have p2 := PathShift.pow_nn K O w V2 l w0 V20 n
    have e2 : K.mul (pc K c t (n + 1)) (K.mul (E t x x') (K.mul (pow K w V2 l (n + 1) (α t x) (α (t + 1 + n + 1) y)) (pow K w V2 l (n + 1) (β t x') (β (t + 1 + n + 1) y')))) =
        I K w l (fun z => I K w l (fun z' => K.mul (K.mul (K.mul (V2 (α t x) (α (t + 1) z)) (pow K w V2 l n (α (t + 1) z) (α (t + 1 + n + 1) y)))
          (K.mul (V2 (β t x') (β (t + 1) z')) (pow K w V2 l n (β (t + 1) z') (β (t + 1 + n + 1) y')))) (K.mul (pc K c t (n + 1)) (E t x x')))) := by
      rw [← two_I K w l (fun z => K.mul (V2 (α t x) (α (t + 1) z)) (pow K w V2 l n (α (t + 1) z) (α (t + 1 + n + 1) y)))
        (fun z' => K.mul (V2 (β t x') (β (t + 1) z')) (pow K w V2 l n (β (t + 1) z') (β (t + 1 + n + 1) y'))),
        ia (t + 1) n (α t x) (α (t + 1 + n + 1) y), ib (t + 1) n (β t x') (β (t + 1 + n + 1) y'), PowSym.pow_s, PowSym.pow_s]
      generalize I K w l (fun z => K.mul (V2 (α t x) z) (pow K w V2 l n z (α (t + 1 + n + 1) y))) = x1
      generalize I K w l (fun z => K.mul (V2 (β t x') z) (pow K w V2 l n z (β (t + 1 + n + 1) y'))) = x2
      generalize pc K c t (n + 1) = x3
      generalize E t x x' = x4
      lib_ring
    rw [e2, PowSym.pow_s, PowSym.pow_s, two_I]
    refine I_mo K O w l w0 _ _ (fun z => I_mo K O w l w0 _ _ (fun z' => ?_))
    have r0 : O.le K.zero (K.mul (K.mul (K.mul (V2 (α t x) (α (t + 1) z)) (pow K w V2 l n (α (t + 1) z) (α (t + 1 + n + 1) y)))
          (K.mul (V2 (β t x') (β (t + 1) z')) (pow K w V2 l n (β (t + 1) z') (β (t + 1 + n + 1) y')))) (K.mul (pc K c t (n + 1)) (E t x x'))) :=
      O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (V20 _ _) (p2 _ _)) (O.mul_nonneg _ _ (V20 _ _) (p2 _ _))) (O.mul_nonneg _ _ (pc_nn K O c c0 (n + 1) t) (E0 _ _ _))
    show O.le (K.mul (K.mul (K.mul (V1 x z) (pow K w V1 l n z y)) (K.mul (V1 x' z') (pow K w V1 l n z' y'))) (E (t + 1 + n + 1) y y')) _
    cases r1 t x z p with
    | inl h =>
      refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) r0
      rw [h]
      generalize pow K w V1 l n z y = x8
      generalize K.mul (V1 x' z') (pow K w V1 l n z' y') = x9
      lib_ring
    | inr q =>
      cases r2 t x' z' p' with
      | inl h =>
        refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) r0
        rw [h]
        generalize pow K w V1 l n z' y' = x8
        generalize K.mul (V1 x z) (pow K w V1 l n z y) = x9
        lib_ring
      | inr q' =>
        have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (V10 x z) (V10 x' z')) (to_sub K O _ _ (ih z z' y y' q q'))
        have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (pc_nn K O c c0 n (t + 1)) (O.mul_nonneg _ _ (p2 (α (t + 1) z) (α (t + 1 + n + 1) y)) (p2 (β (t + 1) z') (β (t + 1 + n + 1) y'))))
          (to_sub K O _ _ (S t (n + 1) eN x x' z z' p p'))
        refine of_cert K O _ _ _ (nn_add K O _ _ a b) ?_
        show K.add (K.mul (K.mul (K.mul (V2 (α t x) (α (t + 1) z)) (pow K w V2 l n (α (t + 1) z) (α (t + 1 + n + 1) y)))
              (K.mul (V2 (β t x') (β (t + 1) z')) (pow K w V2 l n (β (t + 1) z') (β (t + 1 + n + 1) y')))) (K.mul (K.mul (c t) (pc K c (t + 1) n)) (E t x x')))
            (K.neg (K.mul (K.mul (K.mul (V1 x z) (pow K w V1 l n z y)) (K.mul (V1 x' z') (pow K w V1 l n z' y'))) (E (t + 1 + n + 1) y y'))) = _
        generalize V2 (α t x) (α (t + 1) z) = x1
        generalize pow K w V2 l n (α (t + 1) z) (α (t + 1 + n + 1) y) = x2
        generalize V2 (β t x') (β (t + 1) z') = x3
        generalize pow K w V2 l n (β (t + 1) z') (β (t + 1 + n + 1) y') = x4
        generalize pc K c (t + 1) n = x5
        generalize E t x x' = x6
        generalize V1 x z = x7
        generalize pow K w V1 l n z y = x8
        generalize V1 x' z' = x9
        generalize pow K w V1 l n z' y' = x10
        generalize E (t + 1 + n + 1) y y' = x11
        generalize E (t + 1) z z' = x12
        generalize c t = x13
        lib_ring

include w0 V10 V20 c0 E0 S r1 r2 ia ib in
/-- **the first points exchanged** -/
theorem starts (y z o z0 : A) (py : P 0 y) (po : P' 0 o) (a0 : α 0 y = o) (b0 : β 0 o = y) (aT : α (N + 1) z = z) (bT : β (N + 1) z0 = z0) :
    O.le (K.mul (K.mul (pow K w V1 l N y z) (pow K w V1 l N o z0)) (E (N + 1) z z0))
      (K.mul (pc K c 0 N) (K.mul (E 0 y o) (K.mul (pow K w V2 l N o z) (pow K w V2 l N y z0)))) := by
  have h := swap K O w l V1 V2 α β E c P P' N w0 V10 V20 c0 E0 S r1 r2 ia ib N 0 (by lib_nat) y o z z0 py po
  rw [show (0 + N + 1 : Nat) = N + 1 by rw [Nat.zero_add], a0, b0, aT, bT] at h
  exact h

end ReachSwap
#print axioms ReachSwap.swap
#print axioms ReachSwap.starts
