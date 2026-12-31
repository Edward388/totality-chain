/-
  T153 ((infinity,1)-categories), part 5. found/IC5 — terminal and initial
  objects of a quasi-category (Joyal): y is terminal when every vertex has
  an edge to y and every boundary ∂Delta^(n+2) whose last vertex is y fills.
  Then any two edges x -> y are homotopic, so y is terminal in the homotopy
  category (found/Cat Terminal); any two terminal objects are equivalent.
  Dually for initial objects (first vertex).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC4

namespace Found

namespace IC

open Simp

universe w

/-- the constant maps [0] -> [n] at n (last vertex) and at 0 (first vertex) -/
def cstL (n : Nat) : DHom 0 n := ⟨fun _ => n, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => Nat.le_refl n⟩
def cst0 (n : Nat) : DHom 0 n := ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => Nat.zero_le n⟩

variable {X : SSet.{w}}

def lastV {n : Nat} (s : (X.obj (n : Nat)).car) : (V X).car := X.map (a := (0 : Nat)) (b := (n : Nat)) (cstL n) s
def firstV {n : Nat} (s : (X.obj (n : Nat)).car) : (V X).car := X.map (a := (0 : Nat)) (b := (n : Nat)) (cst0 n) s

/-- a boundary ∂Delta^(n+2): faces x_i (i <= n+2) agreeing on common faces -/
structure Bdry (X : SSet.{w}) (n : Nat) where
  x : Nat → (X.obj (n + 1 : Nat)).car
  compat : ∀ i j, i ≤ j → j ≤ n + 1 → (X.obj (n : Nat)).eqv (dd X i (x (j + 1))) (dd X j (x i))

def BFills {n : Nat} (b : Bdry X n) (σ : (X.obj (n + 2 : Nat)).car) : Prop :=
  ∀ i, i ≤ n + 2 → (X.obj (n + 1 : Nat)).eqv (dd X i σ) (b.x i)

/-- terminal objects -/
def Term (y : (V X).car) : Prop :=
  (∀ x : (V X).car, Nonempty (Mor x y)) ∧
  ∀ n (b : Bdry X n), (V X).eqv (lastV (b.x 0)) y → ∃ σ, BFills b σ

/-- initial objects -/
def Init (x : (V X).car) : Prop :=
  (∀ y : (V X).car, Nonempty (Mor x y)) ∧
  ∀ n (b : Bdry X n), (V X).eqv (firstV (b.x (n + 2))) x → ∃ σ, BFills b σ

/-- the boundary of Delta^2 with d0 = a0, d1 = a1, d2 = a2 -/
def b20 (a0 a1 a2 : (E X).car) (c00 : (V X).eqv (dd X 0 a1) (dd X 0 a0))
    (c01 : (V X).eqv (dd X 0 a2) (dd X 1 a0)) (c11 : (V X).eqv (dd X 1 a2) (dd X 1 a1)) : Bdry X 0 where
  x i := match i with
    | 0 => a0
    | 1 => a1
    | _ + 2 => a2
  compat i j hij hj := match i, j, hij, hj with
    | 0, 0, _, _ => c00
    | 0, 1, _, _ => c01
    | 1, 0, h, _ => absurd h (Nat.not_succ_le_zero 0)
    | 1, 1, _, _ => c11
    | 0, _ + 2, _, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
    | 1, _ + 2, _, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
    | _ + 2, _, h, hj => absurd (Nat.le_of_succ_le_succ (Nat.le_trans h hj)) (Nat.not_succ_le_zero _)

theorem lastV_idv (y : (V X).car) : (V X).eqv (lastV (idv X y)) y :=
  map_cid X (cstL 1) (degen 0 0 (Nat.le_refl 0)) (le0_cases rfl) y

theorem firstV_idv (y : (V X).car) : (V X).eqv (firstV (idv X y)) y :=
  map_cid X (cst0 1) (degen 0 0 (Nat.le_refl 0)) (le0_cases rfl) y

/-- into a terminal object all edges are homotopic -/
theorem term_hty {y : (V X).car} (hT : Term y) {x : (V X).car} (f g : Mor x y) : Hty f g :=
  match hT.2 0 (b20 (idv X y) g.1 f.1 ((V X).trans g.2.2 ((V X).symm (d0_idv X y)))
      ((V X).trans f.2.2 ((V X).symm (d1_idv X y))) ((V X).trans f.2.1 ((V X).symm g.2.1)))
      (lastV_idv y) with
  | ⟨σ, hσ⟩ => ⟨σ, hσ 2 (Nat.le_refl 2), hσ 0 (Nat.zero_le 2), hσ 1 (Nat.le_succ 1)⟩

variable (hQ : Quasi X) (c2 : (h : Horn X 0 1) → { σ // Fills h σ })

include hQ in
/-- out of an initial object all edges are homotopic -/
theorem init_hty {x : (V X).car} (hI : Init x) {y : (V X).car} (f g : Mor x y) : Hty f g :=
  match hI.2 0 (b20 g.1 f.1 (idv X x) ((V X).trans f.2.2 ((V X).symm g.2.2))
      ((V X).trans (d0_idv X x) ((V X).symm g.2.1)) ((V X).trans (d1_idv X x) ((V X).symm f.2.1)))
      (firstV_idv x) with
  | ⟨σ, hσ⟩ =>
    have t : Tri X (idv X x) g.1 f.1 := ⟨σ, hσ 2 (Nat.le_refl 2), hσ 0 (Nat.zero_le 2), hσ 1 (Nat.le_succ 1)⟩
    hty_symm hQ g.2.2 (tri_uniq hQ g.2.2 (triL' g.1 g.2.1) t)

/-- a terminal object of a quasi-category is terminal in its homotopy category -/
def termH {y : (V X).car} (hT : Term y) (bang : (x : (V X).car) → Mor x y) : Terminal (hCat hQ c2) where
  one := y
  bang := bang
  uniq f := term_hty hT f (bang _)

/-- an initial object of a quasi-category is initial in its homotopy category -/
theorem initH {x : (V X).car} (hI : Init x) {y : (V X).car} (f g : (hCat hQ c2).Hom x y) :
    (hCat hQ c2).heq f g := init_hty hQ hI f g

/-- terminal objects are unique up to equivalence -/
theorem term_unique {y y' : (V X).car} (hT : Term y) (hT' : Term y') :
    ∃ f : Mor y y', IsEquiv c2 hQ f :=
  match hT'.1 y, hT.1 y' with
  | ⟨f⟩, ⟨g⟩ => ⟨f, g, term_hty hT _ _, term_hty hT' _ _⟩

/-- initial objects are unique up to equivalence -/
theorem init_unique {x x' : (V X).car} (hI : Init x) (hI' : Init x') :
    ∃ f : Mor x x', IsEquiv c2 hQ f :=
  match hI.1 x', hI'.1 x with
  | ⟨f⟩, ⟨g⟩ => ⟨f, g, init_hty hQ hI _ _, init_hty hQ hI' _ _⟩

end IC

end Found

#print axioms Found.IC.term_hty
#print axioms Found.IC.init_hty
#print axioms Found.IC.termH
#print axioms Found.IC.term_unique
#print axioms Found.IC.init_unique
#print axioms Found.IC.lastV_idv
#print axioms Found.IC.firstV_idv
#print axioms Found.IC.initH
