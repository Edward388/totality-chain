/-
  T325. found/RootHiggs -- the Higgs mechanism, one case: SU(2) x U(1) -> U(1).

  The Higgs doublet is a pair of complex numbers (z1, z2) (OneMove link 26, Gaussian
  integers), read as the real four-vector (Re z1, Im z1, Re z2, Im z2). The vacuum is
  v = (0, 1). The generators of su(2) + u(1), doubled to stay in the integers, are
  i sigma_1, i sigma_2, i sigma_3 and i (hypercharge). A generator is unbroken when it
  leaves v fixed (moves it by zero).
    * the four generators move v to (0,1,0,0), (1,0,0,0), (0,0,0,-1), (0,0,0,1);
    * the linear map c -> sum_a c_a T_a v is c -> (c2, c1, 0, c4 - c3);
    * its kernel is exactly the line c1 = c2 = 0, c3 = c4: the charge Q = T3 + Y, one
      unbroken generator (the photon, massless);
    * so dim G - dim H = 4 - 1 = 3 generators are broken: three massive gauge fields
      (W+, W-, Z), and the rank of the map is 3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.user.OneMove
import lib.IntRing

namespace Found.RootHiggs

open OneMove LibInt

/-- A doublet: two complex numbers. -/
abbrev Dbl := Pair Cx Cx

def dmulc (k : Cx) (z : Dbl) : Dbl := Pair.mk (cmul k (p1 z)) (cmul k (p2 z))
def vac : Dbl := Pair.mk c0 c1

/-- i sigma_1, i sigma_2, i sigma_3, i * 1 acting on a doublet. -/
def gen1 (z : Dbl) : Dbl := dmulc ci (Pair.mk (p2 z) (p1 z))
def gen2 (z : Dbl) : Dbl := dmulc ci (Pair.mk (cmul (cneg ci) (p2 z)) (cmul ci (p1 z)))
def gen3 (z : Dbl) : Dbl := dmulc ci (Pair.mk (p1 z) (cneg (p2 z)))
def genY (z : Dbl) : Dbl := dmulc ci z

/-- The real four-vector of a doublet. -/
def real4 (z : Dbl) : Int × Int × Int × Int := (p1 (p1 z), p2 (p1 z), p1 (p2 z), p2 (p2 z))

theorem col1 : real4 (gen1 vac) = (0, 1, 0, 0) := rfl
theorem col2 : real4 (gen2 vac) = (1, 0, 0, 0) := rfl
theorem col3 : real4 (gen3 vac) = (0, 0, 0, -1) := rfl
theorem colY : real4 (genY vac) = (0, 0, 0, 1) := rfl

/-- The map from generator coefficients to the motion of the vacuum. -/
def L (c1 c2 c3 c4 : Int) : Int × Int × Int × Int :=
  (c1 * 0 + c2 * 1 + c3 * 0 + c4 * 0, c1 * 1 + c2 * 0 + c3 * 0 + c4 * 0,
   c1 * 0 + c2 * 0 + c3 * 0 + c4 * 0, c1 * 0 + c2 * 0 + c3 * -1 + c4 * 1)

/-- In closed form: (c2, c1, 0, c4 - c3). -/
theorem L_form (c1 c2 c3 c4 : Int) : L c1 c2 c3 c4 = (c2, c1, 0, c4 + -c3) := by
  have a : c1 * 0 + c2 * 1 + c3 * 0 + c4 * 0 = c2 := by lib_int
  have b : c1 * 1 + c2 * 0 + c3 * 0 + c4 * 0 = c1 := by lib_int
  have c : c1 * 0 + c2 * 0 + c3 * 0 + c4 * 0 = 0 := by lib_int
  have d : c1 * 0 + c2 * 0 + c3 * -1 + c4 * 1 = c4 + -c3 := by lib_int
  show (c1 * 0 + c2 * 1 + c3 * 0 + c4 * 0, c1 * 1 + c2 * 0 + c3 * 0 + c4 * 0,
        c1 * 0 + c2 * 0 + c3 * 0 + c4 * 0, c1 * 0 + c2 * 0 + c3 * -1 + c4 * 1) = _
  rw [a, b, c, d]

/-- The unbroken generators: exactly the line c1 = c2 = 0, c3 = c4 (Q = T3 + Y). -/
theorem unbroken (c1 c2 c3 c4 : Int) :
    L c1 c2 c3 c4 = (0, 0, 0, 0) -> c1 = 0 /\ c2 = 0 /\ c3 = c4 := by
  intro h
  rw [L_form] at h
  have h2 : c2 = 0 := congrArg Prod.fst h
  have h1 : c1 = 0 := congrArg (fun t => t.2.1) h
  have h4 : c4 + -c3 = 0 := congrArg (fun t => t.2.2.2) h
  refine And.intro h1 (And.intro h2 ?_)
  calc c3 = c4 + -(c4 + -c3) := by lib_int
    _ = c4 + -0 := by rw [h4]
    _ = c4 := by lib_int

theorem charge_unbroken : L 0 0 1 1 = (0, 0, 0, 0) := rfl

/-- Three broken directions are independent: they move v to three different axes. -/
theorem broken_independent :
    L 1 0 0 0 = (0, 1, 0, 0) /\ L 0 1 0 0 = (1, 0, 0, 0) /\ L 0 0 1 0 = (0, 0, 0, -1) :=
  And.intro rfl (And.intro rfl rfl)

/-- The count: dim G - dim H = 4 - 1 = 3 massive gauge fields, 1 massless. -/
theorem count : 4 - 1 = 3 := rfl

end Found.RootHiggs

#print axioms Found.RootHiggs.col1
#print axioms Found.RootHiggs.col2
#print axioms Found.RootHiggs.col3
#print axioms Found.RootHiggs.colY
#print axioms Found.RootHiggs.L_form
#print axioms Found.RootHiggs.unbroken
#print axioms Found.RootHiggs.charge_unbroken
#print axioms Found.RootHiggs.broken_independent
#print axioms Found.RootHiggs.count
