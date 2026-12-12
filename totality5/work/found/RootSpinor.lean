/-
  T322. found/RootSpinor -- spinors and chirality, as a root of the chain.

  From the chain's division algebras (OneMove link 26: complex numbers and quaternions,
  computed on the core integers): a Dirac spinor in four Euclidean dimensions is a pair of
  quaternions (left, right); the Clifford generators are the 2x2 quaternion matrices
  gamma_mu = [[0, s_mu], [sb_mu, 0]] with s = (1, i, j, k) and sb = (1, -i, -j, -k).
    * Clifford algebra: gamma_mu^2 = 1 and gamma_mu gamma_nu = - gamma_nu gamma_mu (mu, nu
      different), i.e. gamma_mu gamma_nu + gamma_nu gamma_mu = 2 delta_mu_nu;
    * chirality: gamma_5 = gamma_1 gamma_2 gamma_3 gamma_4 = diag(-1, 1), gamma_5^2 = 1,
      gamma_5 anticommutes with every gamma_mu; with pL = 1 - gamma_5 and pR = 1 + gamma_5
      (twice the projectors, to stay in the integers): pL pR = 0, pL + pR = 2, pL^2 = 2 pL;
      each gamma_mu carries left spinors to right ones (gamma_mu pL = pR gamma_mu);
    * spin group: even products of gammas are block diagonal (Spin(4) = SU(2)_L x SU(2)_R,
      left and right Weyl spinors transform separately); the rotation x -> q x q^-1 is the
      same for q and -q, while the spinor q psi is not (the double cover).
  All facts are closed computations (rfl). Written with ASCII forms only.
  CIC dependence: none.
-/
import found.user.OneMove

namespace Found.RootSpinor

open OneMove

def hadd (x y : Hq) : Hq := Pair.mk (cadd (p1 x) (p1 y)) (cadd (p2 x) (p2 y))
def h0 : Hq := Pair.mk c0 c0
def h1 : Hq := Pair.mk c1 c0
def h2 : Hq := Pair.mk (Pair.mk 2 0) c0
def hconj (x : Hq) : Hq := Pair.mk (cconj (p1 x)) (cneg (p2 x))

/-- A 2x2 matrix of quaternions, acting on Dirac spinors (left, right). -/
structure QM where
  a : Hq
  b : Hq
  c : Hq
  d : Hq

def qmul (x y : QM) : QM :=
  QM.mk (hadd (hmul x.a y.a) (hmul x.b y.c)) (hadd (hmul x.a y.b) (hmul x.b y.d))
        (hadd (hmul x.c y.a) (hmul x.d y.c)) (hadd (hmul x.c y.b) (hmul x.d y.d))
def qadd (x y : QM) : QM := QM.mk (hadd x.a y.a) (hadd x.b y.b) (hadd x.c y.c) (hadd x.d y.d)
def qsub (x y : QM) : QM := QM.mk (hadd x.a (hneg y.a)) (hadd x.b (hneg y.b)) (hadd x.c (hneg y.c)) (hadd x.d (hneg y.d))
def qzero : QM := QM.mk h0 h0 h0 h0
def qone : QM := QM.mk h1 h0 h0 h1
def qtwo : QM := QM.mk h2 h0 h0 h2

def gam (s sb : Hq) : QM := QM.mk h0 s sb h0
def g1 : QM := gam h1 h1
def g2 : QM := gam hi (hneg hi)
def g3 : QM := gam hj (hneg hj)
def g4 : QM := gam hk (hneg hk)

/-! ## Clifford algebra -/

theorem sq1 : qmul g1 g1 = qone := rfl
theorem sq2 : qmul g2 g2 = qone := rfl
theorem sq3 : qmul g3 g3 = qone := rfl
theorem sq4 : qmul g4 g4 = qone := rfl
theorem anti12 : qadd (qmul g1 g2) (qmul g2 g1) = qzero := rfl
theorem anti13 : qadd (qmul g1 g3) (qmul g3 g1) = qzero := rfl
theorem anti14 : qadd (qmul g1 g4) (qmul g4 g1) = qzero := rfl
theorem anti23 : qadd (qmul g2 g3) (qmul g3 g2) = qzero := rfl
theorem anti24 : qadd (qmul g2 g4) (qmul g4 g2) = qzero := rfl
theorem anti34 : qadd (qmul g3 g4) (qmul g4 g3) = qzero := rfl

/-! ## Chirality -/

def g5 : QM := qmul (qmul (qmul g1 g2) g3) g4

theorem g5_val : g5 = QM.mk (hneg h1) h0 h0 h1 := rfl
theorem g5_sq : qmul g5 g5 = qone := rfl
theorem g5_anti1 : qadd (qmul g5 g1) (qmul g1 g5) = qzero := rfl
theorem g5_anti2 : qadd (qmul g5 g2) (qmul g2 g5) = qzero := rfl
theorem g5_anti3 : qadd (qmul g5 g3) (qmul g3 g5) = qzero := rfl
theorem g5_anti4 : qadd (qmul g5 g4) (qmul g4 g5) = qzero := rfl

def pL : QM := qsub qone g5
def pR : QM := qadd qone g5

theorem pL_pR : qmul pL pR = qzero := rfl
theorem pR_pL : qmul pR pL = qzero := rfl
theorem pL_add_pR : qadd pL pR = qtwo := rfl
theorem pL_sq : qmul pL pL = qadd pL pL := rfl
theorem pR_sq : qmul pR pR = qadd pR pR := rfl
theorem flip1 : qmul g1 pL = qmul pR g1 := rfl
theorem flip2 : qmul g2 pL = qmul pR g2 := rfl
theorem flip3 : qmul g3 pL = qmul pR g3 := rfl
theorem flip4 : qmul g4 pL = qmul pR g4 := rfl

/-! ## The spin group -/

/-- An even product is block diagonal: left and right spinors transform separately. -/
theorem g12_block : qmul g1 g2 = QM.mk (hneg hi) h0 h0 hi := rfl

/-- The rotation x -> q x conj(q) of the vectors (quaternions) is the same for q and -q. -/
theorem rot_double : hmul (hmul (hneg hi) hj) (hconj (hneg hi)) = hmul (hmul hi hj) (hconj hi) := rfl

/-- The spinor q psi is not: q = i and q = -i act differently on psi = 1. -/
theorem spin_sign : hmul hi h1 = hneg (hmul (hneg hi) h1) := rfl

end Found.RootSpinor

#print axioms Found.RootSpinor.anti12
#print axioms Found.RootSpinor.anti13
#print axioms Found.RootSpinor.anti14
#print axioms Found.RootSpinor.anti23
#print axioms Found.RootSpinor.anti24
#print axioms Found.RootSpinor.anti34
#print axioms Found.RootSpinor.sq1
#print axioms Found.RootSpinor.sq2
#print axioms Found.RootSpinor.sq3
#print axioms Found.RootSpinor.sq4
#print axioms Found.RootSpinor.g5_val
#print axioms Found.RootSpinor.g5_sq
#print axioms Found.RootSpinor.g5_anti1
#print axioms Found.RootSpinor.g5_anti2
#print axioms Found.RootSpinor.g5_anti3
#print axioms Found.RootSpinor.g5_anti4
#print axioms Found.RootSpinor.pL_pR
#print axioms Found.RootSpinor.pR_pL
#print axioms Found.RootSpinor.pL_add_pR
#print axioms Found.RootSpinor.pL_sq
#print axioms Found.RootSpinor.pR_sq
#print axioms Found.RootSpinor.flip1
#print axioms Found.RootSpinor.flip2
#print axioms Found.RootSpinor.flip3
#print axioms Found.RootSpinor.flip4
#print axioms Found.RootSpinor.g12_block
#print axioms Found.RootSpinor.rot_double
#print axioms Found.RootSpinor.spin_sign
