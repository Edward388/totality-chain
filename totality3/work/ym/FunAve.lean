/-
  ym/FunAve — T45, CL1-b3 (Band0, region of BandP, step 47m-15cu): the average over a grid of shifts with functions in the place of the sets of ym/GridAve.
  The measure of a small ball depends on the quadrature w, which is exact for polynomials only, and a bad ratio of the measures of two balls would stand to the power of the
  number of links.  Here the cell a is a function g_a, which may be a polynomial of the group: its mean does not depend on the base, exactly.
    up      |X| Z ≤ Σ_a I(g_a) M_a + r I(1) if S(y) ≤ Σ_a M_a g_a(y) + r at every y
    low     m I(g) ≤ |X| Z + m δ I(1) if m g(y) ≤ S(y) + m δ at every y
    loss    **with I(g_a) ≤ V, V' ≤ I(g'_a), 2 δ I'(1) ≤ V', m₀ (V M_a)² ≤ l V' m_a and a remainder of at most half: m₀ (|X| Z₁)² ≤ 8 l n² |X'| Z₂**, n the number of cells
  The bounds of S for the lattice are hypotheses here and open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridAve

namespace FunAve

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open GaussSum (sm sm_nn)
open CellLoss (sm_mo)
open SU2Char (cN)
open CubeMono (I I_cg)
open GridAve (I_ad I_ml I_mo I_nn Sg ave)

section
variable {Y : Type} (w : Y → Q) (l : List Y) (w0 : ∀ y, ratO.le ratR.zero (w y))

/-- the bound of the grid sum by the functions of the cells -/
def cw {A : Type} (g : A → Y → Q) (M : A → Q) (C : List A) (y : Y) : Q := sm ratR (fun a => ratR.mul (M a) (g a y)) C

theorem I_cw {A : Type} (g : A → Y → Q) (M : A → Q) : ∀ C : List A, I ratR w l (cw g M C) = sm ratR (fun a => ratR.mul (I ratR w l (g a)) (M a)) C
  | [] => by
    have e : I ratR w l (cw g M []) = ratR.mul ratR.zero (I ratR w l (fun _ => ratR.zero)) := by
      rw [← I_ml]
      exact I_cg ratR w l _ _ (fun _ => by
        show ratR.zero = ratR.mul ratR.zero ratR.zero
        lib_ring)
    rw [e]
    show _ = ratR.zero
    generalize I ratR w l (fun _ => ratR.zero) = b
    lib_ring
  | a :: C => by
    show I ratR w l (fun y => ratR.add (ratR.mul (M a) (g a y)) (cw g M C y)) = ratR.add (ratR.mul (I ratR w l (g a)) (M a)) (sm ratR (fun a => ratR.mul (I ratR w l (g a)) (M a)) C)
    rw [I_ad, I_ml, I_cw g M C, ratR.mul_comm (I ratR w l (g a))]

section
variable {T : Type} (tr : T → Y → Y) (f : Y → Q) (X : List T) (inv : ∀ t, t ∈ X → I ratR w l (fun y => f (tr t y)) = I ratR w l f)

include w0 inv in
/-- **from above by all cells** -/
theorem up {A : Type} (g : A → Y → Q) (M : A → Q) (C : List A) (r : Q) (h : ∀ y, y ∈ l → ratO.le (Sg tr f X y) (ratR.add (cw g M C y) r)) :
    ratO.le (ratR.mul (cN ratR X.length) (I ratR w l f)) (ratR.add (sm ratR (fun a => ratR.mul (I ratR w l (g a)) (M a)) C) (ratR.mul r (I ratR w l (fun _ => ratR.one)))) := by
  rw [ave w l tr f X inv, ← I_cw, ← I_ml, ← I_ad]
  refine I_mo w l w0 _ _ (fun y hy => ratO.le_trans _ _ _ (h y hy) (R2aAbs.leq ratR ratO _ _ ?_))
  generalize cw g M C y = a
  lib_ring

include w0 inv in
/-- **from below by one cell** -/
theorem low (g : Y → Q) (m δ : Q) (h : ∀ y, y ∈ l → ratO.le (ratR.mul m (g y)) (ratR.add (Sg tr f X y) (ratR.mul m δ))) :
    ratO.le (ratR.mul m (I ratR w l g)) (ratR.add (ratR.mul (cN ratR X.length) (I ratR w l f)) (ratR.mul (ratR.mul m δ) (I ratR w l (fun _ => ratR.one)))) := by
  rw [ave w l tr f X inv, ← I_ml, ← I_ml, ← I_ad]
  refine I_mo w l w0 _ _ (fun y hy => ratO.le_trans _ _ _ (h y hy) (R2aAbs.leq ratR ratO _ _ ?_))
  generalize Sg tr f X y = a
  generalize ratR.mul m δ = b
  lib_ring
end
end

/-! ## two boxes -/

/-- **the loss from the grid sums of the two boxes** -/
theorem loss {Y Y' T T' A : Type} (w : Y → Q) (l : List Y) (w0 : ∀ y, ratO.le ratR.zero (w y)) (w' : Y' → Q) (l' : List Y') (w0' : ∀ y, ratO.le ratR.zero (w' y)) (tr : T → Y → Y) (tr' : T' → Y' → Y') (f : Y → Q) (f' : Y' → Q)
    (X : List T) (X' : List T') (inv : ∀ t, t ∈ X → I ratR w l (fun y => f (tr t y)) = I ratR w l f) (inv' : ∀ t, t ∈ X' → I ratR w' l' (fun y => f' (tr' t y)) = I ratR w' l' f')
    (f0 : ∀ y, ratO.le ratR.zero (f y)) (g : A → Y → Q) (g' : A → Y' → Q) (M m : A → Q) (C : List A) (r m0 lc V V' δ : Q) (hm : Pos ratR ratO m0) (l0 : ratO.le ratR.zero lc)
    (M0 : ∀ a, ratO.le ratR.zero (M a)) (n0 : ∀ a, ratO.le ratR.zero (m a))
    (v1 : ∀ a, a ∈ C → ratO.le (I ratR w l (g a)) V) (v2 : ∀ a, a ∈ C → ratO.le V' (I ratR w' l' (g' a)))
    (hδ : ratO.le (ratR.add (ratR.mul δ (I ratR w' l' (fun _ => ratR.one))) (ratR.mul δ (I ratR w' l' (fun _ => ratR.one)))) V')
    (h1 : ∀ y, y ∈ l → ratO.le (Sg tr f X y) (ratR.add (cw g M C y) r))
    (hr : ratO.le (ratR.add (ratR.mul r (I ratR w l (fun _ => ratR.one))) (ratR.mul r (I ratR w l (fun _ => ratR.one)))) (ratR.mul (cN ratR X.length) (I ratR w l f)))
    (h2 : ∀ a, a ∈ C → ∀ y, y ∈ l' → ratO.le (ratR.mul (m a) (g' a y)) (ratR.add (Sg tr' f' X' y) (ratR.mul (m a) δ)))
    (h3 : ∀ a, a ∈ C → ratO.le (ratR.mul m0 (ratR.mul (ratR.mul V (M a)) (ratR.mul V (M a)))) (ratR.mul lc (ratR.mul V' (m a)))) :
    ratO.le (ratR.mul m0 (ratR.mul (ratR.mul (cN ratR X.length) (I ratR w l f)) (ratR.mul (cN ratR X.length) (I ratR w l f))))
      (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul lc (ratR.add ratR.one ratR.one))) (ratR.mul (cN ratR C.length) (cN ratR C.length))) (ratR.mul (cN ratR X'.length) (I ratR w' l' f'))) := by
  refine CellDbl.loss C (fun a => ratR.mul V (M a)) (fun a => ratR.mul V' (m a)) _ _ _ (ratR.add ratR.one ratR.one) m0 lc
    (ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO RootLow.o1 _) (I_nn w l w0 f (fun y _ => f0 y))) hm l0 ?_ (fun a ha => ?_) h3
  · have u := up w l w0 tr f X inv g M C r h1
    have k : ratO.le (sm ratR (fun a => ratR.mul (I ratR w l (g a)) (M a)) C) (sm ratR (fun a => ratR.mul V (M a)) C) :=
      sm_mo ratR ratO _ _ C (fun a ha => of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (M0 a) (to_sub ratR ratO _ _ (v1 a ha))) (by
        generalize I ratR w l (g a) = x
        generalize M a = z
        lib_ring))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ u) (to_sub ratR ratO _ _ u)) (to_sub ratR ratO _ _ hr)) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ k) (to_sub ratR ratO _ _ k))) ?_
    generalize sm ratR (fun a => ratR.mul (I ratR w l (g a)) (M a)) C = x
    generalize sm ratR (fun a => ratR.mul V (M a)) C = x'
    generalize ratR.mul r (I ratR w l (fun _ => ratR.one)) = y
    generalize ratR.mul (cN ratR X.length) (I ratR w l f) = z
    lib_ring
  · have a1 := low w' l' w0' tr' f' X' inv' (g' a) (m a) δ (h2 a ha)
    have a2 := ratO.mul_nonneg _ _ (n0 a) (to_sub ratR ratO _ _ (v2 a ha))
    have a3 := ratO.mul_nonneg _ _ (n0 a) (to_sub ratR ratO _ _ hδ)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a1) (to_sub ratR ratO _ _ a1)) (nn_add ratR ratO _ _ a2 a2)) a3) ?_
    show ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (cN ratR X'.length) (I ratR w' l' f'))) (ratR.neg (ratR.mul V' (m a))) = _
    generalize I ratR w' l' (g' a) = x
    generalize I ratR w' l' (fun _ => ratR.one) = y
    generalize ratR.mul (cN ratR X'.length) (I ratR w' l' f') = z
    generalize m a = u
    lib_ring

end FunAve
#print axioms FunAve.I_cw
#print axioms FunAve.up
#print axioms FunAve.low
#print axioms FunAve.loss
