/-
  ym/CutPath — T45, CL1-b3 (Band0, region of BandP, step 47m-10j): the paths which leave the good points.
  V is a kernel ≥ 0 over a finite weighted sum, χ marks the good points, and cu x y = χ(x) V(x,y) χ(y) is the kernel cut to the good points.
    cu_le    the powers of cu lie below the powers of V
    En k     the paths of k + 1 steps, each counted with the number of the bad points on it, both ends included
    le_E     **V^(k+1)(x,y) ≤ cu^(k+1)(x,y) + En k x y**
    count    **the closed paths of k + r + 2 steps with the weight En on the first k + 1 steps are (k + 2) times the closed paths which start at a bad point**
  So the price of cutting the kernel at every step is the number of the steps times the probability of the bad points at one time.
  Lean 4 core only, no axioms.
-/
import ym.CrossGo

namespace CutPath

open YMChain UVRec GaussSum CellLoss CubeMono
open SU2Char (cN)
open CrossGo (Go Ba go_nn)
open CelMom (T1)
open TwGroup (mul2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (w : A → R) (l : List A) (V : A → A → R) (χ : A → Bool)

/-- the kernel cut to the good points -/
def cu (x y : A) : R := K.mul (Go K χ x) (K.mul (V x y) (Go K χ y))

theorem gb (x : A) : Go K χ x = K.add K.one (K.neg (Ba K χ x)) := by
  unfold Go Ba
  cases χ x with
  | true => dsimp only [cond]; lib_ring
  | false => dsimp only [cond]; lib_ring

theorem gg (x : A) : K.mul (Go K χ x) (Go K χ x) = Go K χ x := by
  unfold Go
  cases χ x with
  | true => exact K.one_mul _
  | false => dsimp only [cond]; lib_ring

theorem ba_nn (h1 : O.le K.zero K.one) (x : A) : O.le K.zero (Ba K χ x) := by
  unfold Ba
  cases χ x with
  | true => exact O.le_refl _
  | false => exact h1

theorem cu_nn (h1 : O.le K.zero K.one) (V0 : ∀ x y, O.le K.zero (V x y)) (x y : A) : O.le K.zero (cu K V χ x y) :=
  O.mul_nonneg _ _ (go_nn K O χ h1 x) (O.mul_nonneg _ _ (V0 x y) (go_nn K O χ h1 y))

theorem cu_1 (h1 : O.le K.zero K.one) (V0 : ∀ x y, O.le K.zero (V x y)) (x y : A) : O.le (cu K V χ x y) (V x y) := by
  have a := O.mul_nonneg _ _ (V0 x y) (ba_nn K O χ h1 y)
  have b := O.mul_nonneg _ _ (ba_nn K O χ h1 x) (O.mul_nonneg _ _ (V0 x y) (go_nn K O χ h1 y))
  refine of_cert K O _ _ _ (nn_add K O _ _ a b) ?_
  unfold cu
  rw [gb K χ x, gb K χ y]
  generalize Ba K χ x = x1
  generalize Ba K χ y = x2
  generalize V x y = x3
  lib_ring

/-- **the powers of the cut kernel lie below** -/
theorem cu_le (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) :
    ∀ n x y, O.le (pow K w (cu K V χ) l n x y) (pow K w V l n x y)
  | 0, x, y => cu_1 K O V χ h1 V0 x y
  | n + 1, x, y => I_mo K O w l w0 _ _ (fun z =>
      mul2 K O _ _ _ _ (cu_nn K O V χ h1 V0 x z) (PathShift.pow_nn K O w _ l w0 (cu_nn K O V χ h1 V0) n z y) (cu_1 K O V χ h1 V0 x z) (cu_le h1 w0 V0 n z y))

/-- a power of the cut kernel already carries the factor of its first point -/
theorem ab1 : ∀ n x y, K.mul (Go K χ x) (pow K w (cu K V χ) l n x y) = pow K w (cu K V χ) l n x y
  | 0, x, y => by
    show K.mul (Go K χ x) (K.mul (Go K χ x) (K.mul (V x y) (Go K χ y))) = K.mul (Go K χ x) (K.mul (V x y) (Go K χ y))
    rw [← K.mul_assoc, gg]
  | n + 1, x, y => by
    rw [PowSym.pow_s, ← I_c]
    refine I_cg K w l _ _ (fun z => ?_)
    show K.mul (Go K χ x) (K.mul (K.mul (Go K χ x) (K.mul (V x z) (Go K χ z))) (pow K w (cu K V χ) l n z y)) = K.mul (K.mul (Go K χ x) (K.mul (V x z) (Go K χ z))) (pow K w (cu K V χ) l n z y)
    rw [← K.mul_assoc, ← K.mul_assoc (Go K χ x) (Go K χ x), gg]

/-- and of its last point -/
theorem ab2 : ∀ n x y, K.mul (pow K w (cu K V χ) l n x y) (Go K χ y) = pow K w (cu K V χ) l n x y
  | 0, x, y => by
    show K.mul (K.mul (Go K χ x) (K.mul (V x y) (Go K χ y))) (Go K χ y) = K.mul (Go K χ x) (K.mul (V x y) (Go K χ y))
    rw [K.mul_assoc, K.mul_assoc, gg]
  | n + 1, x, y => by
    rw [PowSym.pow_s, K.mul_comm, ← I_c]
    refine I_cg K w l _ _ (fun z => ?_)
    rw [← ab2 n z y]
    generalize cu K V χ x z = x1
    generalize pow K w (cu K V χ) l n z y = x2
    have g := gg K χ y
    generalize Go K χ y = s at g ⊢
    refine Eq.trans (b := K.mul x1 (K.mul x2 (K.mul s s))) (by lib_ring) ?_
    rw [g]

/-- the paths counted with their bad points -/
def En : Nat → A → A → R
  | 0 => fun x y => K.mul (V x y) (K.add (Ba K χ x) (Ba K χ y))
  | k + 1 => fun x y => I K w l (fun z => K.mul (V x z) (K.add (K.mul (Ba K χ x) (pow K w V l k z y)) (En k z y)))

theorem en_nn (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) : ∀ k x y, O.le K.zero (En K w l V χ k x y)
  | 0, x, y => O.mul_nonneg _ _ (V0 x y) (nn_add K O _ _ (ba_nn K O χ h1 x) (ba_nn K O χ h1 y))
  | k + 1, x, y => I_nn K O w l w0 _ (fun z => O.mul_nonneg _ _ (V0 x z) (nn_add K O _ _ (O.mul_nonneg _ _ (ba_nn K O χ h1 x) (PathShift.pow_nn K O w V l w0 V0 k z y)) (en_nn h1 w0 V0 k z y)))

/-- **the paths which are cut** -/
theorem le_E (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) :
    ∀ k x y, O.le (pow K w V l k x y) (K.add (pow K w (cu K V χ) l k x y) (En K w l V χ k x y))
  | 0, x, y => by
    have a := O.mul_nonneg _ _ (V0 x y) (O.mul_nonneg _ _ (ba_nn K O χ h1 x) (ba_nn K O χ h1 y))
    refine of_cert K O _ _ _ a ?_
    show K.add (K.add (K.mul (Go K χ x) (K.mul (V x y) (Go K χ y))) (K.mul (V x y) (K.add (Ba K χ x) (Ba K χ y)))) (K.neg (V x y)) = _
    rw [gb K χ x, gb K χ y]
    generalize Ba K χ x = x1
    generalize Ba K χ y = x2
    generalize V x y = x3
    lib_ring
  | k + 1, x, y => by
    show O.le (I K w l (fun z => K.mul (V x z) (pow K w V l k z y))) (K.add (I K w l (fun z => K.mul (cu K V χ x z) (pow K w (cu K V χ) l k z y)))
      (I K w l (fun z => K.mul (V x z) (K.add (K.mul (Ba K χ x) (pow K w V l k z y)) (En K w l V χ k z y)))))
    rw [← I_ad]
    refine I_mo K O w l w0 _ _ (fun z => ?_)
    have a := O.mul_nonneg _ _ (V0 x z) (O.mul_nonneg _ _ (go_nn K O χ h1 x) (to_sub K O _ _ (le_E h1 w0 V0 k z y)))
    have b := O.mul_nonneg _ _ (V0 x z) (O.mul_nonneg _ _ (ba_nn K O χ h1 x) (en_nn K O w l V χ h1 w0 V0 k z y))
    have c : K.mul (cu K V χ x z) (pow K w (cu K V χ) l k z y) = K.mul (K.mul (Go K χ x) (V x z)) (pow K w (cu K V χ) l k z y) := by
      show K.mul (K.mul (Go K χ x) (K.mul (V x z) (Go K χ z))) (pow K w (cu K V χ) l k z y) = _
      refine Eq.trans (b := K.mul (K.mul (Go K χ x) (V x z)) (K.mul (Go K χ z) (pow K w (cu K V χ) l k z y))) ?_ (by rw [ab1])
      generalize Go K χ x = x1
      generalize Go K χ z = x2
      generalize V x z = x3
      generalize pow K w (cu K V χ) l k z y = x4
      lib_ring
    refine of_cert K O _ _ _ (nn_add K O _ _ a b) ?_
    show K.add (K.add (K.mul (cu K V χ x z) (pow K w (cu K V χ) l k z y)) (K.mul (V x z) (K.add (K.mul (Ba K χ x) (pow K w V l k z y)) (En K w l V χ k z y)))) (K.neg (K.mul (V x z) (pow K w V l k z y))) = _
    rw [c, gb K χ x]
    generalize Ba K χ x = x1
    generalize V x z = x2
    generalize pow K w (cu K V χ) l k z y = x3
    generalize pow K w V l k z y = x4
    generalize En K w l V χ k z y = x5
    lib_ring

/-- **the number of the cut paths** -/
theorem count : ∀ k r, I K w l (fun y => I K w l (fun z => K.mul (En K w l V χ k y z) (pow K w V l r z y))) = K.mul (cN K (k + 2)) (T1 K w l V (Ba K χ) (k + r + 1))
  | 0, r => by
    have e : ∀ y, I K w l (fun z => K.mul (En K w l V χ 0 y z) (pow K w V l r z y)) =
        K.add (K.mul (Ba K χ y) (pow K w V l (r + 1) y y)) (I K w l (fun z => K.mul (Ba K χ z) (K.mul (pow K w V l r z y) (V y z)))) := fun y => by
      rw [PowSym.pow_s K w l V r y y, ← I_c, ← I_ad]
      refine I_cg K w l _ _ (fun z => ?_)
      show K.mul (K.mul (V y z) (K.add (Ba K χ y) (Ba K χ z))) (pow K w V l r z y) = _
      generalize V y z = x1
      generalize Ba K χ y = x2
      generalize Ba K χ z = x3
      generalize pow K w V l r z y = x4
      lib_ring
    rw [I_cg K w l _ _ e, I_ad, I_sw K w l (fun y z => K.mul (Ba K χ z) (K.mul (pow K w V l r z y) (V y z)))]
    have e2 : ∀ z, I K w l (fun y => K.mul (Ba K χ z) (K.mul (pow K w V l r z y) (V y z))) = K.mul (Ba K χ z) (pow K w V l (r + 1) z z) := fun z => by
      rw [I_c]
      exact congrArg (K.mul (Ba K χ z)) (PowSym.sg K w l V 0 r z z).symm
    rw [I_cg K w l _ _ e2, show (0 + r + 1 : Nat) = r + 1 by rw [Nat.zero_add]]
    show K.add (T1 K w l V (Ba K χ) (r + 1)) (T1 K w l V (Ba K χ) (r + 1)) = K.mul (K.add K.one (K.add K.one K.zero)) (T1 K w l V (Ba K χ) (r + 1))
    generalize T1 K w l V (Ba K χ) (r + 1) = s
    lib_ring
  | k + 1, r => by
    have e : ∀ y z, K.mul (En K w l V χ (k + 1) y z) (pow K w V l r z y) =
        K.add (I K w l (fun u => K.mul (Ba K χ y) (K.mul (V y u) (K.mul (pow K w V l k u z) (pow K w V l r z y))))) (I K w l (fun u => K.mul (En K w l V χ k u z) (K.mul (pow K w V l r z y) (V y u)))) := fun y z => by
      show K.mul (I K w l (fun u => K.mul (V y u) (K.add (K.mul (Ba K χ y) (pow K w V l k u z)) (En K w l V χ k u z)))) (pow K w V l r z y) = _
      rw [K.mul_comm, ← I_c, ← I_ad]
      refine I_cg K w l _ _ (fun u => ?_)
      generalize V y u = x1
      generalize Ba K χ y = x2
      generalize pow K w V l k u z = x3
      generalize En K w l V χ k u z = x4
      generalize pow K w V l r z y = x5
      lib_ring
    rw [I_cg K w l _ _ (fun y => (I_cg K w l _ _ (e y)).trans (I_ad K w l _ _)), I_ad]
    have p : ∀ y, I K w l (fun z => I K w l (fun u => K.mul (Ba K χ y) (K.mul (V y u) (K.mul (pow K w V l k u z) (pow K w V l r z y))))) = K.mul (Ba K χ y) (pow K w V l (k + r + 1 + 1) y y) := fun y => by
      rw [I_sw K w l (fun z u => K.mul (Ba K χ y) (K.mul (V y u) (K.mul (pow K w V l k u z) (pow K w V l r z y)))), PowSym.pow_s K w l V (k + r + 1) y y, ← I_c]
      refine I_cg K w l _ _ (fun u => ?_)
      rw [I_c, I_c, ← PowSym.sg K w l V r k u y]
    have q : I K w l (fun y => I K w l (fun z => I K w l (fun u => K.mul (En K w l V χ k u z) (K.mul (pow K w V l r z y) (V y u))))) =
        I K w l (fun u => I K w l (fun z => K.mul (En K w l V χ k u z) (pow K w V l (r + 1) z u))) := by
      rw [I_cg K w l _ _ (fun y => I_sw K w l (fun z u => K.mul (En K w l V χ k u z) (K.mul (pow K w V l r z y) (V y u)))),
        I_sw K w l (fun y u => I K w l (fun z => K.mul (En K w l V χ k u z) (K.mul (pow K w V l r z y) (V y u))))]
      refine I_cg K w l _ _ (fun u => ?_)
      rw [I_sw K w l (fun y z => K.mul (En K w l V χ k u z) (K.mul (pow K w V l r z y) (V y u)))]
      refine I_cg K w l _ _ (fun z => ?_)
      rw [I_c]
      exact congrArg (K.mul (En K w l V χ k u z)) (PowSym.sg K w l V 0 r z u).symm
    rw [I_cg K w l _ _ p, q, count k (r + 1), show k + 1 + r + 1 = k + r + 1 + 1 by lib_nat, show k + (r + 1) + 1 = k + r + 1 + 1 by lib_nat]
    show K.add (T1 K w l V (Ba K χ) (k + r + 1 + 1)) (K.mul (cN K (k + 2)) (T1 K w l V (Ba K χ) (k + r + 1 + 1))) = K.mul (K.add K.one (cN K (k + 2))) (T1 K w l V (Ba K χ) (k + r + 1 + 1))
    generalize T1 K w l V (Ba K χ) (k + r + 1 + 1) = s
    generalize cN K (k + 2) = s'
    lib_ring

end CutPath
#print axioms CutPath.gb
#print axioms CutPath.gg
#print axioms CutPath.ba_nn
#print axioms CutPath.cu_nn
#print axioms CutPath.cu_1
#print axioms CutPath.cu_le
#print axioms CutPath.ab1
#print axioms CutPath.ab2
#print axioms CutPath.en_nn
#print axioms CutPath.le_E
#print axioms CutPath.count
