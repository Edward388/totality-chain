/-
  ym/VecGen — T45, CL1-b3 (Band0, region of BandP, step 47m-11m): the classical path of ym/GenSwap exists for vectors with finitely many coordinates.
    sl       **the hypothesis Sl of ym/GenSwap for the vectors of ym/VecSol**: a definite form is inverted against a biadditive form
    path     **for a step q(x, y) = A(x, x) + 2 C(x, y) + D(y, y) ≥ 0 with D ≥ 0 such that q(x, y) = 0 and D(x, x) = 0 only for x = 0, there is a classical path from any
             δ to 0**
  An ordered commutative ring in which every number ≠ 0 has an inverse.  Lean 4 core only, no axioms.
-/
import ym.GenSwap

namespace VecGen

open YMChain UVRec PsdSos PosSolve VecSol
open ClassPath (Lb)
open GenSwap (Bl Sl E3)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (inv : ∀ a : R, a ≠ K.zero → ∃ c, K.mul a c = K.one) (d : Nat)

include h10 inv in
/-- **definite forms can be inverted** -/
theorem sl : Sl K O (VecSol.ad K d) (VecSol.ng K d) (VecSol.sc K d) (ze K d) := fun N B b bB N0 Nd => by
  obtain ⟨Y, hY⟩ := fin (ze K d) (fun i y => ∀ v, N y v = B (E K d i) v) (fun i => one K O h10 inv d N N0 Nd N b (fun x => O.le_refl _) _ ⟨fun x y => bB.ar _ x y, fun c x => bB.sr c _ x, bB.zr _⟩) d
  have al : ∀ x y z, N (VecSol.ad K d x y) z = K.add (N x z) (N y z) := b.bi.al
  have sl' : ∀ c x z, N (VecSol.sc K d c x) z = K.mul c (N x z) := fun c x z => by rw [b.bi.sy, b.sr, b.bi.sy z x]
  have zl : ∀ z, N (ze K d) z = K.zero := fun z => by rw [b.bi.sy, b.zr]
  refine ⟨fun x => cb (VecSol.ad K d) (VecSol.sc K d) (ze K d) (co K d x) Y d, fun x v => ?_⟩
  show N (cb (VecSol.ad K d) (VecSol.sc K d) (ze K d) (co K d x) Y d) v = B x v
  rw [cb_l K (VecSol.ad K d) (VecSol.sc K d) (ze K d) N al sl' zl (co K d x) Y v d]
  refine Eq.trans ?_ (lin K d (fun x => B x v) ⟨fun x y => bB.al x y v, fun c x => bB.sl c x v, bB.zl v⟩ x).symm
  exact sum_lt K d _ _ (fun j hj => congrArg (K.mul (co K d x j)) (hY j hj v))

include h10 inv in
/-- **the classical path** -/
theorem path (A C D : Vc R d → Vc R d → R) (bA : Lb K (VecSol.ad K d) (VecSol.ng K d) (VecSol.sc K d) (ze K d) A) (bD : Lb K (VecSol.ad K d) (VecSol.ng K d) (VecSol.sc K d) (ze K d) D)
    (bC : Bl K (VecSol.ad K d) (VecSol.ng K d) (VecSol.sc K d) (ze K d) C) (q0 : ∀ x y, O.le K.zero (GenSwap.q K A C D x y)) (D0 : ∀ x, O.le K.zero (D x x))
    (Q0 : ∀ x y, GenSwap.q K A C D x y = K.zero → D x x = K.zero → x = ze K d) (n : Nat) (δ : Vc R d) :
    ∃ h : Nat → Vc R d, h 0 = δ ∧ (∀ t, h (n + 1 + t) = ze K d) ∧ ∀ t s, t + s + 1 = n → E3 K A C D (h t) (h (t + 1)) (h (t + 2)) := by
  obtain ⟨_, _, _, hG⟩ := GenSwap.path O bA bD bC q0 D0 Q0 (sl K O h10 inv d) n
  obtain ⟨h, h0, _, h2, h3⟩ := hG δ
  exact ⟨h, h0, h2, h3⟩

end VecGen
#print axioms VecGen.sl
#print axioms VecGen.path
