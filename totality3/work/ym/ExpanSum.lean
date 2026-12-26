/-
  ym/ExpanSum — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 24-3b): a map which does not decrease distances compares
  weighted sums: Σ F(φ x) is at most a constant times Σ F(y).
  near is the relation of distance at most r, far that of distance at most 2 r, given as decisions.
    fib       if near(φx, y) and near(φx', y) give far(x, x'), then the weight of the x with near(φx, y) is at most the largest weight C of
              a set {x : far(x, x₀)}
    comp      **if moreover F(u) ≤ the sum of F over the points near u, up to the factor c, then c Σ_x F(φx) ≤ C Σ_y F(y)**
  For the third power near 1 the first hypothesis follows from ym/CubeExp and the triangle inequality; for the weights Vᵀ(y,y) Vᵀ(z,z) of
  ym/CellPair the second one is a comparison of the diagonal values at neighbouring points.  Neither is instantiated here.
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.CubeExp

namespace ExpanSum

open YMChain QBinom UVRec GaussSum CellLoss LoopMean

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the indicator -/
def ind (b : Bool) (a : R) : R := cond b a K.zero

theorem ind_nn (b : Bool) (a : R) (h : O.le K.zero a) : O.le K.zero (ind K b a) := by
  cases b with
  | true => exact h
  | false => exact O.le_refl _

section
variable {A : Type} (w : A → R) (φ : A → A) (near far : A → A → Bool)

/-- a point of the list which is mapped near y, or none -/
theorem find (y : A) : ∀ l : List A, (∀ x, x ∈ l → near (φ x) y = false) ∨ ∃ x, x ∈ l ∧ near (φ x) y = true
  | [] => Or.inl (fun _ h => nomatch h)
  | x :: l => by
    cases h : near (φ x) y with
    | true => exact Or.inr ⟨x, List.Mem.head _, h⟩
    | false =>
      cases find y l with
      | inl a => exact Or.inl (fun z hz => by
          cases hz with
          | head => exact h
          | tail _ hz => exact a z hz)
      | inr a =>
        obtain ⟨z, hz, e⟩ := a
        exact Or.inr ⟨z, List.Mem.tail _ hz, e⟩

/-- **the weight of the points mapped near y** -/
theorem fib (w0 : ∀ x, O.le K.zero (w x)) (l : List A) (C : R) (C0 : O.le K.zero C) (hf : ∀ x x' y, near (φ x) y = true → near (φ x') y = true → far x x' = true)
    (hC : ∀ x0, x0 ∈ l → O.le (sm K (fun x => ind K (far x x0) (w x)) l) C) (y : A) : O.le (sm K (fun x => ind K (near (φ x) y) (w x)) l) C := by
  cases find φ near y l with
  | inl a =>
    refine O.le_trans _ _ _ (sm_mo K O _ (fun _ => K.zero) l (fun x hx => ?_)) (by rw [sm_z]; exact C0)
    rw [a x hx]
    exact O.le_refl _
  | inr a =>
    obtain ⟨x0, h0, e0⟩ := a
    refine O.le_trans _ _ _ (sm_mo K O _ (fun x => ind K (far x x0) (w x)) l (fun x _ => ?_)) (hC x0 h0)
    cases h : near (φ x) y with
    | true =>
      rw [hf x x0 y h e0]
      exact O.le_refl _
    | false => exact ind_nn K O _ _ (w0 x)

/-- **the comparison of the sums** -/
theorem comp (w0 : ∀ x, O.le K.zero (w x)) (l : List A) (C : R) (C0 : O.le K.zero C) (hf : ∀ x x' y, near (φ x) y = true → near (φ x') y = true → far x x' = true)
    (hC : ∀ x0, x0 ∈ l → O.le (sm K (fun x => ind K (far x x0) (w x)) l) C) (F : A → R) (F0 : ∀ y, O.le K.zero (F y)) (c : R) (l' : List A)
    (hF : ∀ x, x ∈ l → O.le (K.mul c (F (φ x))) (sm K (fun y => ind K (near (φ x) y) (K.mul (w y) (F y))) l')) :
    O.le (K.mul c (sm K (fun x => K.mul (w x) (F (φ x))) l)) (K.mul C (sm K (fun y => K.mul (w y) (F y)) l')) := by
  have a := sm_mo K O (fun x => K.mul c (K.mul (w x) (F (φ x)))) (fun x => sm K (fun y => K.mul (ind K (near (φ x) y) (w x)) (K.mul (w y) (F y))) l') l (fun x hx => by
    have e : sm K (fun y => K.mul (ind K (near (φ x) y) (w x)) (K.mul (w y) (F y))) l' = K.mul (w x) (sm K (fun y => ind K (near (φ x) y) (K.mul (w y) (F y))) l') := by
      rw [← sm_sc]
      refine sm_cg K _ _ (fun y => ?_) l'
      cases near (φ x) y with
      | true => rfl
      | false =>
        show K.mul K.zero (K.mul (w y) (F y)) = K.mul (w x) K.zero
        lib_ring
    rw [e]
    exact of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 x) (to_sub K O _ _ (hF x hx))) (by lib_ring))
  rw [sm_sc, sw] at a
  refine O.le_trans _ _ _ a ?_
  rw [← sm_sc]
  refine sm_mo K O _ _ l' (fun y _ => ?_)
  have e : sm K (fun x => K.mul (ind K (near (φ x) y) (w x)) (K.mul (w y) (F y))) l = K.mul (K.mul (w y) (F y)) (sm K (fun x => ind K (near (φ x) y) (w x)) l) := by
    rw [← sm_sc]
    exact sm_cg K _ _ (fun x => K.mul_comm _ _) l
  rw [e]
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 y) (F0 y)) (to_sub K O _ _ (fib K O w φ near far w0 l C C0 hf hC y))) (by lib_ring)

end

end ExpanSum

#print axioms ExpanSum.find
#print axioms ExpanSum.fib
#print axioms ExpanSum.comp
