/-
  ym/GridAve — T45, CL1-b3 (Band0, region of BandP, step 47m-15bg): the average over a grid of shifts, as a bridge from the Haar sum to Gaussian sums.
  Z = Σ_y w(y) f(y) is invariant under the shifts tr t, t in a list X, on f.  Then the grid sum S(y) = Σ_t f(tr t y) has the mean |X| Z.  S(y) is a sum over a grid of
  coordinates round y, so near a flat configuration it is a Gaussian sum; no density of the Haar measure enters.
    ave     **|X| Z = Σ_y w(y) S(y)**
    low     μ(c) m ≤ |X| Z if S ≥ m on the set c
    up      |X| Z ≤ Σ_c μ(c) M_c + r μ(1) if S ≤ Σ_(c ∋ y) M_c + r at every y
    loss    **with cells c of the box and doubled cells c' of the doubled box, m₀ (μ(c) M_c)² ≤ l μ'(c') m_c' and a remainder of at most half,
            m₀ (|X| Z₁)² ≤ 4 l n² |X'| Z₂**, n the number of cells
  The factor |X| for one link stands in μ(c) M_c with the volume of the cell, so the constants for each link cancel between Z₁² and Z₂ except for the links which the
  doubled box has less.  The invariance is needed for f only, not for the cells, so f may be a polynomial and w a finite sum exact up to its degree.
  The bounds of S for the lattice are hypotheses here and open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellDbl
import ym.CubeMono

namespace GridAve

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open GaussSum (sm sm_nn)
open CellLoss (sm_sc sm_ad sm_cg sm_mo)
open SU2Char (cN)
open CubeMono (I I_cg)

section
variable {Y : Type} (w : Y → Q) (l : List Y)

theorem I_ad (f g : Y → Q) : I ratR w l (fun y => ratR.add (f y) (g y)) = ratR.add (I ratR w l f) (I ratR w l g) := by
  unfold I
  rw [← sm_ad ratR]
  refine sm_cg ratR _ _ (fun y => ?_) l
  show ratR.mul (w y) (ratR.add (f y) (g y)) = ratR.add (ratR.mul (w y) (f y)) (ratR.mul (w y) (g y))
  generalize w y = a
  generalize f y = b
  generalize g y = c
  lib_ring

theorem I_ml (c : Q) (f : Y → Q) : I ratR w l (fun y => ratR.mul c (f y)) = ratR.mul c (I ratR w l f) := by
  unfold I
  rw [← sm_sc ratR]
  refine sm_cg ratR _ _ (fun y => ?_) l
  show ratR.mul (w y) (ratR.mul c (f y)) = ratR.mul c (ratR.mul (w y) (f y))
  generalize w y = a
  generalize f y = b
  lib_ring

variable (w0 : ∀ y, ratO.le ratR.zero (w y))

include w0 in
theorem I_mo (f g : Y → Q) (h : ∀ y, y ∈ l → ratO.le (f y) (g y)) : ratO.le (I ratR w l f) (I ratR w l g) :=
  sm_mo ratR ratO _ _ l (fun y hy => of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (w0 y) (to_sub ratR ratO _ _ (h y hy))) (by
    generalize w y = a
    generalize f y = b
    generalize g y = c
    lib_ring))

include w0 in
theorem I_nn (f : Y → Q) (h : ∀ y, y ∈ l → ratO.le ratR.zero (f y)) : ratO.le ratR.zero (I ratR w l f) := sm_nn ratR ratO _ l (fun y hy => ratO.mul_nonneg _ _ (w0 y) (h y hy))

/-- the value 1 on the set c -/
def on (c : Y → Bool) (y : Y) : Q := cond (c y) ratR.one ratR.zero

/-- the weight of the set c -/
def mu (c : Y → Bool) : Q := I ratR w l (on c)

theorem on_nn (c : Y → Bool) (y : Y) : ratO.le ratR.zero (on c y) := by
  unfold on
  cases c y with
  | true => exact RootLow.o1
  | false => exact ratO.le_refl _

include w0 in
theorem mu_nn (c : Y → Bool) : ratO.le ratR.zero (mu w l c) := I_nn w l w0 _ (fun y _ => on_nn c y)

section
variable {T : Type} (tr : T → Y → Y) (f : Y → Q)

/-- the grid sum -/
def Sg (X : List T) (y : Y) : Q := sm ratR (fun t => f (tr t y)) X

/-- **the average over the grid** -/
theorem ave : ∀ X : List T, (∀ t, t ∈ X → I ratR w l (fun y => f (tr t y)) = I ratR w l f) → ratR.mul (cN ratR X.length) (I ratR w l f) = I ratR w l (Sg tr f X)
  | [], _ => by
    have e : I ratR w l (Sg tr f []) = ratR.mul ratR.zero (I ratR w l (fun _ => ratR.zero)) := by
      rw [← I_ml]
      exact I_cg ratR w l _ _ (fun _ => by
        show ratR.zero = ratR.mul ratR.zero ratR.zero
        lib_ring)
    rw [e]
    show ratR.mul ratR.zero _ = _
    generalize I ratR w l f = a
    generalize I ratR w l (fun _ => ratR.zero) = b
    lib_ring
  | t :: X, h => by
    have a := ave X (fun t' g => h t' (List.Mem.tail _ g))
    have b := h t (List.Mem.head _)
    show ratR.mul (ratR.add ratR.one (cN ratR X.length)) (I ratR w l f) = I ratR w l (fun y => ratR.add (f (tr t y)) (Sg tr f X y))
    rw [I_ad, ← a, b]
    generalize I ratR w l f = z
    generalize cN ratR X.length = n
    lib_ring

variable (X : List T) (inv : ∀ t, t ∈ X → I ratR w l (fun y => f (tr t y)) = I ratR w l f)

include w0 inv in
/-- **from below by one set** -/
theorem low (f0 : ∀ y, ratO.le ratR.zero (f y)) (c : Y → Bool) (m : Q) (h : ∀ y, y ∈ l → c y = true → ratO.le m (Sg tr f X y)) : ratO.le (ratR.mul (mu w l c) m) (ratR.mul (cN ratR X.length) (I ratR w l f)) := by
  rw [ave w l tr f X inv, ratR.mul_comm, mu, ← I_ml]
  refine I_mo w l w0 _ _ (fun y hy => ?_)
  unfold on
  cases e : c y with
  | true =>
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (h y hy e)
    show ratR.mul m ratR.one = m
    lib_ring
  | false =>
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (sm_nn ratR ratO _ X (fun t _ => f0 _))
    show ratR.mul m ratR.zero = ratR.zero
    lib_ring

/-- the bound of the grid sum by the cells -/
def cv {A : Type} (c : A → Y → Bool) (M : A → Q) (C : List A) (y : Y) : Q := sm ratR (fun a => ratR.mul (M a) (on (c a) y)) C

theorem I_cv {A : Type} (c : A → Y → Bool) (M : A → Q) : ∀ C : List A, I ratR w l (cv c M C) = sm ratR (fun a => ratR.mul (mu w l (c a)) (M a)) C
  | [] => by
    have e : I ratR w l (cv c M []) = ratR.mul ratR.zero (I ratR w l (fun _ => ratR.zero)) := by
      rw [← I_ml]
      exact I_cg ratR w l _ _ (fun _ => by
        show ratR.zero = ratR.mul ratR.zero ratR.zero
        lib_ring)
    rw [e]
    show _ = ratR.zero
    generalize I ratR w l (fun _ => ratR.zero) = b
    lib_ring
  | a :: C => by
    show I ratR w l (fun y => ratR.add (ratR.mul (M a) (on (c a) y)) (cv c M C y)) = ratR.add (ratR.mul (mu w l (c a)) (M a)) (sm ratR (fun a => ratR.mul (mu w l (c a)) (M a)) C)
    rw [I_ad, I_ml, I_cv c M C, ratR.mul_comm (mu w l (c a))]
    rfl

include w0 inv in
/-- **from above by all cells** -/
theorem up {A : Type} (c : A → Y → Bool) (M : A → Q) (C : List A) (r : Q) (h : ∀ y, y ∈ l → ratO.le (Sg tr f X y) (ratR.add (cv c M C y) r)) :
    ratO.le (ratR.mul (cN ratR X.length) (I ratR w l f)) (ratR.add (sm ratR (fun a => ratR.mul (mu w l (c a)) (M a)) C) (ratR.mul r (I ratR w l (fun _ => ratR.one)))) := by
  rw [ave w l tr f X inv, ← I_cv, ← I_ml, ← I_ad]
  refine I_mo w l w0 _ _ (fun y hy => ratO.le_trans _ _ _ (h y hy) (R2aAbs.leq ratR ratO _ _ ?_))
  generalize cv c M C y = a
  lib_ring
end
end

/-! ## two boxes -/

/-- **the loss from the grid sums of the two boxes** -/
theorem loss {Y Y' T T' A : Type} (w : Y → Q) (l : List Y) (w0 : ∀ y, ratO.le ratR.zero (w y)) (w' : Y' → Q) (l' : List Y') (w0' : ∀ y, ratO.le ratR.zero (w' y)) (tr : T → Y → Y) (tr' : T' → Y' → Y') (f : Y → Q) (f' : Y' → Q)
    (X : List T) (X' : List T') (inv : ∀ t, t ∈ X → I ratR w l (fun y => f (tr t y)) = I ratR w l f) (inv' : ∀ t, t ∈ X' → I ratR w' l' (fun y => f' (tr' t y)) = I ratR w' l' f')
    (f0 : ∀ y, ratO.le ratR.zero (f y)) (f0' : ∀ y, ratO.le ratR.zero (f' y)) (c : A → Y → Bool) (c' : A → Y' → Bool) (M m : A → Q) (C : List A) (r m0 lc : Q) (hm : Pos ratR ratO m0) (l0 : ratO.le ratR.zero lc)
    (h1 : ∀ y, y ∈ l → ratO.le (Sg tr f X y) (ratR.add (cv c M C y) r))
    (hr : ratO.le (ratR.add (ratR.mul r (I ratR w l (fun _ => ratR.one))) (ratR.mul r (I ratR w l (fun _ => ratR.one)))) (ratR.mul (cN ratR X.length) (I ratR w l f)))
    (h2 : ∀ a, a ∈ C → ∀ y, y ∈ l' → c' a y = true → ratO.le (m a) (Sg tr' f' X' y))
    (h3 : ∀ a, a ∈ C → ratO.le (ratR.mul m0 (ratR.mul (ratR.mul (mu w l (c a)) (M a)) (ratR.mul (mu w l (c a)) (M a)))) (ratR.mul lc (ratR.mul (mu w' l' (c' a)) (m a)))) :
    ratO.le (ratR.mul m0 (ratR.mul (ratR.mul (cN ratR X.length) (I ratR w l f)) (ratR.mul (cN ratR X.length) (I ratR w l f))))
      (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul lc ratR.one)) (ratR.mul (cN ratR C.length) (cN ratR C.length))) (ratR.mul (cN ratR X'.length) (I ratR w' l' f'))) := by
  refine CellDbl.loss C (fun a => ratR.mul (mu w l (c a)) (M a)) (fun a => ratR.mul (mu w' l' (c' a)) (m a)) _ _ _ ratR.one m0 lc
    (ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO RootLow.o1 _) (I_nn w l w0 f (fun y _ => f0 y))) hm l0 ?_ (fun a ha => ?_) h3
  · have u := up w l w0 tr f X inv c M C r h1
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ u) (to_sub ratR ratO _ _ u)) (to_sub ratR ratO _ _ hr)) ?_
    generalize sm ratR (fun a => ratR.mul (mu w l (c a)) (M a)) C = x
    generalize ratR.mul r (I ratR w l (fun _ => ratR.one)) = y
    generalize ratR.mul (cN ratR X.length) (I ratR w l f) = z
    lib_ring
  · rw [ratR.one_mul]
    exact low w' l' w0' tr' f' X' inv' f0' (c' a) (m a) (h2 a ha)

end GridAve
#print axioms GridAve.I_ad
#print axioms GridAve.I_ml
#print axioms GridAve.I_mo
#print axioms GridAve.I_nn
#print axioms GridAve.on_nn
#print axioms GridAve.mu_nn
#print axioms GridAve.ave
#print axioms GridAve.low
#print axioms GridAve.I_cv
#print axioms GridAve.up
#print axioms GridAve.loss
