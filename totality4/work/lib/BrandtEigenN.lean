/-
  lib/BrandtEigenN.lean — T46 shared library (G2228, for agent1 T51/G4 (Brandt matrices of any level)):
  the Eisenstein eigenvector of an n-class Brandt matrix.  Vectors are lists of integers, a matrix is a list of rows.
    dot u r          Σ uᵢ rᵢ (truncated to the shorter list)
    addV, scV        vector sum (padded to the longer list) and scalar multiple
    mulV B r         (Σⱼ Bᵢⱼ rⱼ)ᵢ   (the Hecke operator on the theta coefficients r)
    vecM m B         Σᵢ mᵢ · rowᵢ(B) (left multiplication)
    dot_vecM         dot m (mulV B r) = dot (vecM m B) r
    eis_eigenN       vecM m B = s·m  ⇒  dot m (mulV B r) = s · dot m r
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IntRing

namespace LibBrandtEigenN

def dot : List Int → List Int → Int
  | [], _ => 0
  | a :: l, k => match k with
    | [] => 0
    | b :: k' => a * b + dot l k'

def addV : List Int → List Int → List Int
  | [], k => k
  | a :: l, k => match k with
    | [] => a :: l
    | b :: k' => (a + b) :: addV l k'

def scV (c : Int) : List Int → List Int
  | [] => []
  | a :: l => (c * a) :: scV c l

def mulV (B : List (List Int)) (r : List Int) : List Int := B.map (fun row => dot row r)

def vecM : List Int → List (List Int) → List Int
  | [], _ => []
  | a :: m, B => match B with
    | [] => []
    | row :: B' => addV (scV a row) (vecM m B')

theorem dot_nil_r : ∀ u : List Int, dot u [] = 0
  | [] => rfl
  | _ :: _ => rfl

theorem dot_addV : ∀ (u v r : List Int), dot (addV u v) r = dot u r + dot v r
  | [], v, r => by show dot v r = 0 + dot v r; lib_int
  | a :: l, [], r => by show dot (a :: l) r = dot (a :: l) r + dot [] r; show _ = _ + 0; lib_int
  | a :: l, b :: k, [] => by show (0 : Int) = 0 + 0; rfl
  | a :: l, b :: k, c :: r => by
    show (a + b) * c + dot (addV l k) r = (a * c + dot l r) + (b * c + dot k r)
    rw [dot_addV l k r]; lib_int

theorem dot_scV (s : Int) : ∀ (u r : List Int), dot (scV s u) r = s * dot u r
  | [], r => by show (0 : Int) = s * 0; lib_int
  | a :: l, [] => by show (0 : Int) = s * 0; lib_int
  | a :: l, c :: r => by
    show s * a * c + dot (scV s l) r = s * (a * c + dot l r)
    rw [dot_scV s l r]; lib_int

/-- **dot m (B r) = dot (m B) r** -/
theorem dot_vecM : ∀ (m : List Int) (B : List (List Int)) (r : List Int), dot m (mulV B r) = dot (vecM m B) r
  | [], B, r => rfl
  | a :: m, [], r => rfl
  | a :: m, row :: B, r => by
    show a * dot row r + dot m (mulV B r) = dot (addV (scV a row) (vecM m B)) r
    rw [dot_addV, dot_scV, dot_vecM m B r]

/-- **Eisenstein eigenvector of an n-class Brandt matrix**: if the mass vector m is a left eigenvector of B with
  eigenvalue s, then the mass-weighted sum of the theta coefficients is an eigenvector of the Hecke action. -/
theorem eis_eigenN {m : List Int} {B : List (List Int)} {s : Int} (h : vecM m B = scV s m) (r : List Int) :
    dot m (mulV B r) = s * dot m r := by
  rw [dot_vecM, h, dot_scV]

/-- level 11, p = 2: masses (3, 2), B(2) = [[1, 2], [3, 0]] -/
theorem ex11 : vecM [3, 2] [[1, 2], [3, 0]] = scV 3 [3, 2] := by decide

end LibBrandtEigenN

#print axioms LibBrandtEigenN.dot_addV
#print axioms LibBrandtEigenN.dot_scV
#print axioms LibBrandtEigenN.dot_vecM
#print axioms LibBrandtEigenN.eis_eigenN
#print axioms LibBrandtEigenN.ex11

#print axioms LibBrandtEigenN.dot_nil_r
