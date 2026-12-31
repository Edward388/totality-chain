/-
  ym/LowBack — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-17i): back from the loss of a block to one fixed end point.
    pick      from Σ w a = t > 0, Σ w b = D > 0, with b(y) = 0 where a(y) = 0: some y has a(y) > 0 and a(y) D ≤ 2 t b(y)
    col       **if t² ≤ C D, t the trace of K and D the sum of its squares, then some y₀ has K(y₀,y₀) > 0 and t K(y₀,y₀) ≤ 2 C Σ_y K(y,y₀)²**
  Together with ym/LowCol: the inequality for one fixed end point and the bound of the loss of the block are the same statement, up to the constants C → 2 C and
  C → C².  So the statements LowTrial.TrHol, LowHalf.HalfHol, LowCol.OneCol and HolMean.GoodHol, with constants uniform in the box, are different forms of one open
  statement; passing from one to another proves nothing about the constant.  Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LowCol
import ym.NearRed
import ym.HomPos

namespace LowBack

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss CubeMono

/-- a comparison of two rational numbers -/
theorem tot (x y : Q) : ratO.le x y ∨ ratO.le y x := by
  cases NearRed.dich1 (fun _ => x) y with
  | inl h => exact Or.inl (h 0 (Nat.zero_lt_succ 2))
  | inr h =>
    obtain ⟨_, _, h⟩ := h
    exact Or.inr h

section
variable {Y : Type} (w : Y → Q) (w0 : ∀ y, ratO.le ratR.zero (w y)) (a b : Y → Q) (a0 : ∀ y, ratO.le ratR.zero (a y)) (hz : ∀ y, a y = ratR.zero → b y = ratR.zero) (t D : Q)

include w0 a0 hz in
theorem pick1 : ∀ l : List Y, (∃ y, YMChain.Pos ratR ratO (a y) ∧ ratO.le (ratR.mul (a y) D) (ratR.mul (ratR.add t t) (b y))) ∨
    ratO.le (ratR.mul (ratR.add t t) (I ratR w l b)) (ratR.mul D (I ratR w l a))
  | [] => Or.inr (R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul (ratR.add t t) ratR.zero = ratR.mul D ratR.zero
    lib_ring))
  | y :: l => by
    cases pick1 l with
    | inl h => exact Or.inl h
    | inr h =>
      have step : ratO.le (ratR.mul (ratR.add t t) (b y)) (ratR.mul (a y) D) → ratO.le (ratR.mul (ratR.add t t) (I ratR w (y :: l) b)) (ratR.mul D (I ratR w (y :: l) a)) := fun q => by
        show ratO.le (ratR.mul (ratR.add t t) (ratR.add (ratR.mul (w y) (b y)) (I ratR w l b))) (ratR.mul D (ratR.add (ratR.mul (w y) (a y)) (I ratR w l a)))
        refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (w0 y) (to_sub ratR ratO _ _ q)) (to_sub ratR ratO _ _ h)) ?_
        generalize I ratR w l b = p
        generalize I ratR w l a = q'
        generalize a y = r
        generalize b y = s
        generalize w y = z
        lib_ring
      cases HaarGenS.q_dec (a y) with
      | inl e =>
        refine Or.inr (step ?_)
        rw [e, hz y e]
        refine R2aAbs.leq ratR ratO _ _ ?_
        lib_ring
      | inr ne =>
        cases tot (ratR.mul (a y) D) (ratR.mul (ratR.add t t) (b y)) with
        | inl g => exact Or.inl ⟨y, ⟨a0 y, ne⟩, g⟩
        | inr g => exact Or.inr (step g)

include w0 a0 hz in
/-- **some point carries its part** -/
theorem pick (l : List Y) (ht : I ratR w l a = t) (hD : I ratR w l b = D) (t0 : YMChain.Pos ratR ratO t) (D0 : YMChain.Pos ratR ratO D) :
    ∃ y, YMChain.Pos ratR ratO (a y) ∧ ratO.le (ratR.mul (a y) D) (ratR.mul (ratR.add t t) (b y)) := by
  cases pick1 w w0 a b a0 hz t D l with
  | inl h => exact h
  | inr h =>
    rw [ht, hD] at h
    have p := HomPos.pos_mul t D t0 D0
    have q : ratO.le (ratR.mul t D) ratR.zero := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h) (by lib_ring)
    exact absurd (ratO.le_antisymm _ _ q p.1) p.2
end

/-- **one fixed end point from the loss** -/
theorem col {Y : Type} (w : Y → Q) (l : List Y) (w0 : ∀ y, ratO.le ratR.zero (w y)) (K : Y → Y → Q) (k0 : ∀ y, ratO.le ratR.zero (K y y))
    (pd : ∀ y y', ratO.le (ratR.mul (K y y') (K y y')) (ratR.mul (K y y) (K y' y'))) (t D C : Q) (ht : I ratR w l (fun y => K y y) = t)
    (hD : I ratR w l (fun y0 => I ratR w l (fun y => ratR.mul (K y y0) (K y y0))) = D) (t0 : YMChain.Pos ratR ratO t) (D0 : YMChain.Pos ratR ratO D)
    (C0 : ratO.le ratR.zero C) (h : ratO.le (ratR.mul t t) (ratR.mul C D)) :
    ∃ y0, YMChain.Pos ratR ratO (K y0 y0) ∧ ratO.le (ratR.mul t (K y0 y0)) (ratR.mul (ratR.add C C) (I ratR w l (fun y => ratR.mul (K y y0) (K y y0)))) := by
  have hz : ∀ y0, K y0 y0 = ratR.zero → I ratR w l (fun y => ratR.mul (K y y0) (K y y0)) = ratR.zero := fun y0 e => by
    refine ratO.le_antisymm _ _ ?_ (I_nn ratR ratO w l w0 _ (fun y => SphPos.sq0 _))
    refine ratO.le_trans _ _ _ (I_mo ratR ratO w l w0 _ (fun y => ratR.mul ratR.zero (K y y)) (fun y => ?_)) (R2aAbs.leq ratR ratO _ _ ?_)
    · refine ratO.le_trans _ _ _ (pd y y0) (R2aAbs.leq ratR ratO _ _ ?_)
      rw [e]
      exact ratR.mul_comm _ _
    · rw [I_c]
      generalize I ratR w l (fun y => K y y) = z
      lib_ring
  obtain ⟨y0, p, q⟩ := pick w w0 (fun y => K y y) (fun y0 => I ratR w l (fun y => ratR.mul (K y y0) (K y y0))) k0 hz t D l ht hD t0 D0
  refine ⟨y0, p, ?_⟩
  have i0 := (SphPos.inv_pos _ t0).1
  have ei : ratR.mul t (invQ t) = ratR.one := mul_invQ _ t0.2
  have p0 := p.1
  revert q p0
  show ratO.le (ratR.mul (K y0 y0) D) (ratR.mul (ratR.add t t) (I ratR w l (fun y => ratR.mul (K y y0) (K y y0)))) → ratO.le ratR.zero (K y0 y0) → _
  generalize I ratR w l (fun y => ratR.mul (K y y0) (K y y0)) = s
  generalize K y0 y0 = r
  revert i0 ei
  generalize invQ t = i
  intro i0 ei q p0
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ p0 (to_sub ratR ratO _ _ h)) (ratO.mul_nonneg _ _ C0 (to_sub ratR ratO _ _ q)))) ?_
  have f : ratR.mul i (ratR.add (ratR.mul r (ratR.add (ratR.mul C D) (ratR.neg (ratR.mul t t)))) (ratR.mul C (ratR.add (ratR.mul (ratR.add t t) s) (ratR.neg (ratR.mul r D))))) =
      ratR.mul (ratR.mul t i) (ratR.add (ratR.mul (ratR.add C C) s) (ratR.neg (ratR.mul t r))) := by lib_ring
  rw [f, ei]
  exact (ratR.one_mul _).symm

end LowBack
#print axioms LowBack.tot
#print axioms LowBack.pick1
#print axioms LowBack.pick
#print axioms LowBack.col
