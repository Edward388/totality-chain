/-
  ym/SubLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 1): the loss of a kernel does not change under a
  substitution of the points, when the two weighted sums agree on the functions which occur.
    Sb f       the sum of f over A is the sum of f ∘ φ over B  (φ : B → A)
    Use n      the functions for which this is needed for the power n + 1: the steps V(p,·) V^(k)(·,q), the diagonal and the squares.  For a
               kernel which is a polynomial these are polynomials, so exact sums of large degree are enough; no invertible φ is needed
    pow_sb     the powers of V ∘ φ are the powers of V at the images
    los_sb     **Los R for V ∘ φ gives Los R for V**
    los_co     **if V, in the coordinates φ on B₁ × B₂, is up to a constant c between V₁ ⊗ V₂ and ρ (V₁ ⊗ V₂), and V₁, V₂ have losses at most
               R₁, R₂, the loss of V is at most ρ^(2(n+1)) R₁ R₂**
    Coord      the statement which is left for the kernel of a slice: such coordinates exist (open)
  With one point for B₂ and V₁ = V, Coord is the bound of the loss itself: it is a scheme for the proof, not a weaker statement.
  Coord is not proved here for any box.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ModeProd

namespace SubLoss

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain (Pos)
open GaussSum CellLoss CubeMono PushProd ModeProd
open HolMove (kk)

section
variable {A B : Type} (w : A → Q) (l : List A) (V : A → A → Q) (w' : B → Q) (l' : List B) (φ : B → A)

/-- the two sums agree on f -/
def Sb (f : A → Q) : Prop := I ratR w l f = I ratR w' l' (fun x => f (φ x))

/-- the kernel in the new coordinates -/
def Vs (x y : B) : Q := V (φ x) (φ y)

/-- the functions for which the agreement is used -/
structure Use (n : Nat) : Prop where
  st : ∀ k p q, k < n → Sb w l w' l' φ (fun z => ratR.mul (V p z) (pow ratR w V l k z q))
  di : Sb w l w' l' φ (fun p => pow ratR w V l n p p)
  sq : ∀ p, Sb w l w' l' φ (fun q => ratR.mul (pow ratR w V l n p q) (pow ratR w V l n p q))
  so : Sb w l w' l' φ (fun p => I ratR w l (fun q => ratR.mul (pow ratR w V l n p q) (pow ratR w V l n p q)))

/-- **the powers** -/
theorem pow_sb : ∀ n, (∀ k p q, k < n → Sb w l w' l' φ (fun z => ratR.mul (V p z) (pow ratR w V l k z q))) → ∀ x y : B,
    pow ratR w' (Vs V φ) l' n x y = pow ratR w V l n (φ x) (φ y)
  | 0, _, _, _ => rfl
  | n + 1, h, x, y => by
    show I ratR w' l' (fun z => ratR.mul (V (φ x) (φ z)) (pow ratR w' (Vs V φ) l' n z y)) = I ratR w l (fun z => ratR.mul (V (φ x) z) (pow ratR w V l n z (φ y)))
    refine (I_cg ratR w' l' _ (fun z => ratR.mul (V (φ x) (φ z)) (pow ratR w V l n (φ z) (φ y))) (fun z => ?_)).trans (h n (φ x) (φ y) (Nat.lt_succ_self n)).symm
    rw [pow_sb n (fun k p q hk => h k p q (Nat.lt_succ_of_lt hk)) z y]

theorem T_sb (n : Nat) (u : Use w l V w' l' φ n) : T w' l' (Vs V φ) n = T w l V n :=
  (I_cg ratR w' l' _ (fun x => pow ratR w V l n (φ x) (φ x)) (fun x => pow_sb w l V w' l' φ n u.st x x)).trans u.di.symm

theorem S_sb (n : Nat) (u : Use w l V w' l' φ n) : S w' l' (Vs V φ) n = S w l V n := by
  refine (I_cg ratR w' l' _ (fun x => I ratR w l (fun q => ratR.mul (pow ratR w V l n (φ x) q) (pow ratR w V l n (φ x) q))) (fun x => ?_)).trans u.so.symm
  refine (I_cg ratR w' l' _ (fun y => ratR.mul (pow ratR w V l n (φ x) (φ y)) (pow ratR w V l n (φ x) (φ y))) (fun y => ?_)).trans (u.sq (φ x)).symm
  rw [pow_sb w l V w' l' φ n u.st x y]

/-- **the loss in the new coordinates is the loss** -/
theorem los_sb (n : Nat) (u : Use w l V w' l' φ n) (R : Q) (h : Los w' l' (Vs V φ) n R) : Los w l V n R := by
  have k := h.2
  rw [T_sb w l V w' l' φ n u, S_sb w l V w' l' φ n u] at k
  exact ⟨h.1, k⟩
end

section
variable {A B₁ B₂ : Type} (w : A → Q) (l : List A) (V : A → A → Q)
variable (w₁ : B₁ → Q) (l₁ : List B₁) (V₁ : B₁ → B₁ → Q) (w₂ : B₂ → Q) (l₂ : List B₂) (V₂ : B₂ → B₂ → Q) (φ : B₁ × B₂ → A)

/-- **a kernel which is close to a product in some coordinates** -/
theorem los_co (n : Nat) (u : Use w l V (ww ratR w₁ w₂) (px l₂ l₁) φ n)
    (w0 : ∀ z, ratO.le ratR.zero (w₁ z)) (w0' : ∀ z, ratO.le ratR.zero (w₂ z)) (V0 : ∀ x y, ratO.le ratR.zero (V₁ x y)) (V0' : ∀ x y, ratO.le ratR.zero (V₂ x y))
    (c ρ : Q) (hc : Pos ratR ratO c) (ρ0 : ratO.le ratR.zero ρ)
    (h1 : ∀ x y, ratO.le (rr ratR V₁ V₂ x y) (ratR.mul c (V (φ x) (φ y)))) (h2 : ∀ x y, ratO.le (ratR.mul c (V (φ x) (φ y))) (ratR.mul ρ (rr ratR V₁ V₂ x y)))
    (R₁ R₂ : Q) (h : Los w₁ l₁ V₁ n R₁) (h' : Los w₂ l₂ V₂ n R₂) :
    Los w l V n (ratR.mul (ratR.mul (kk ratR ρ n) (kk ratR ρ n)) (ratR.mul R₁ R₂)) :=
  los_sb w l V (ww ratR w₁ w₂) (px l₂ l₁) φ n u _ (los_near w₁ l₁ V₁ w₂ l₂ V₂ w0 w0' V0 V0' (Vs V φ) c ρ hc ρ0 h1 h2 n R₁ R₂ h h')
end

/-- **open for the kernel V of a slice**: coordinates in which V is within the factor ρ of a product of a kernel with loss at most R₁ (the
    flat directions) and one with loss at most R₂ (the other modes) -/
def Coord {A : Type} (w : A → Q) (l : List A) (V : A → A → Q) (n : Nat) (ρ R₁ R₂ : Q) : Prop :=
  ∃ (B₁ B₂ : Type) (w₁ : B₁ → Q) (l₁ : List B₁) (V₁ : B₁ → B₁ → Q) (w₂ : B₂ → Q) (l₂ : List B₂) (V₂ : B₂ → B₂ → Q) (φ : B₁ × B₂ → A) (c : Q),
    Use w l V (ww ratR w₁ w₂) (px l₂ l₁) φ n ∧ (∀ z, ratO.le ratR.zero (w₁ z)) ∧ (∀ z, ratO.le ratR.zero (w₂ z)) ∧
    (∀ x y, ratO.le ratR.zero (V₁ x y)) ∧ (∀ x y, ratO.le ratR.zero (V₂ x y)) ∧ Pos ratR ratO c ∧
    (∀ x y, ratO.le (rr ratR V₁ V₂ x y) (ratR.mul c (V (φ x) (φ y)))) ∧ (∀ x y, ratO.le (ratR.mul c (V (φ x) (φ y))) (ratR.mul ρ (rr ratR V₁ V₂ x y))) ∧
    Los w₁ l₁ V₁ n R₁ ∧ Los w₂ l₂ V₂ n R₂

theorem los_coord {A : Type} (w : A → Q) (l : List A) (V : A → A → Q) (n : Nat) (ρ R₁ R₂ : Q) (ρ0 : ratO.le ratR.zero ρ) (h : Coord w l V n ρ R₁ R₂) :
    Los w l V n (ratR.mul (ratR.mul (kk ratR ρ n) (kk ratR ρ n)) (ratR.mul R₁ R₂)) := by
  obtain ⟨_, _, w₁, l₁, V₁, w₂, l₂, V₂, φ, c, u, w0, w0', V0, V0', hc, h1, h2, a, b⟩ := h
  exact los_co w l V w₁ l₁ V₁ w₂ l₂ V₂ φ n u w0 w0' V0 V0' c ρ hc ρ0 h1 h2 R₁ R₂ a b

end SubLoss
#print axioms SubLoss.pow_sb
#print axioms SubLoss.T_sb
#print axioms SubLoss.S_sb
#print axioms SubLoss.los_sb
#print axioms SubLoss.los_co
#print axioms SubLoss.los_coord
