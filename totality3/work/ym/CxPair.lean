/-
  ym/CxPair — T45, G35a (first step): complex numbers as pairs over an abstract commutative ring, and SU(2) elements as
  pairs (a, b) of them (matrix (a, b; −b̄, ā)). Proved: ring laws used later (mul_comm, mul_assoc, distributivity,
  conj multiplicative), the SU(2) product formula (a, b)(c, d) = (ac − b d̄, ad + b c̄) and the norm identity
  |a|² + |b|² multiplicative. Lean 4 core only, no axioms.
-/
import ym.ChiGram

namespace CxPair

open YMChain

variable {R : Type} (K : DetChain.CRing R)

abbrev Cx (R : Type) := R × R

def cadd (z w : Cx R) : Cx R := (K.add z.1 w.1, K.add z.2 w.2)
def cmul (z w : Cx R) : Cx R := (K.add (K.mul z.1 w.1) (K.neg (K.mul z.2 w.2)), K.add (K.mul z.1 w.2) (K.mul z.2 w.1))
def cconj (z : Cx R) : Cx R := (z.1, K.neg z.2)
def cneg (z : Cx R) : Cx R := (K.neg z.1, K.neg z.2)
def nrm (z : Cx R) : R := K.add (K.mul z.1 z.1) (K.mul z.2 z.2)

theorem cmul_comm (z w : Cx R) : cmul K z w = cmul K w z := by
  dsimp only [cmul]; congr 1 <;> lib_ring

theorem cmul_assoc (z w u : Cx R) : cmul K (cmul K z w) u = cmul K z (cmul K w u) := by
  dsimp only [cmul]; congr 1 <;> lib_ring

theorem cmul_add (z w u : Cx R) : cmul K z (cadd K w u) = cadd K (cmul K z w) (cmul K z u) := by
  dsimp only [cmul, cadd]; congr 1 <;> lib_ring

theorem conj_mul (z w : Cx R) : cconj K (cmul K z w) = cmul K (cconj K z) (cconj K w) := by
  dsimp only [cconj, cmul]; congr 1 <;> lib_ring

theorem nrm_mul (z w : Cx R) : nrm K (cmul K z w) = K.mul (nrm K z) (nrm K w) := by
  dsimp only [nrm, cmul]; lib_ring

/-- SU(2) element (a, b) ↔ matrix (a, b; −b̄, ā) -/
abbrev SU (R : Type) := Cx R × Cx R

/-- matrix product (a, b; −b̄, ā)(c, d; −d̄, c̄) = (ac − b d̄, ad + b c̄; …) -/
def smul (g h : SU R) : SU R :=
  (cadd K (cmul K g.1 h.1) (cneg K (cmul K g.2 (cconj K h.2))),
   cadd K (cmul K g.1 h.2) (cmul K g.2 (cconj K h.1)))

def snrm (g : SU R) : R := K.add (nrm K g.1) (nrm K g.2)

/-- **|·|² is multiplicative on SU(2) pairs** (quaternion norm). -/
theorem snrm_mul (g h : SU R) : snrm K (smul K g h) = K.mul (snrm K g) (snrm K h) := by
  dsimp only [snrm, smul, nrm, cadd, cmul, cneg, cconj]; lib_ring

/-- g h† for the pair form: (a, b)(c, d)† = (a c̄ + b d̄, −a d + b c) -/
def sdag (h : SU R) : SU R := (cconj K h.1, cneg K h.2)

/-- real coordinates (Re a, Im a, Re b, Im b) -/
def q4 (g : SU R) : ChiGram.Q4 R := (g.1.1, g.1.2, g.2.1, g.2.2)

/-- **trace link:** Re tr(g h†) = 2 Re (g h†).a = 2 (x·y) in the quaternion coordinates. -/
theorem tr_dot (g h : SU R) :
    K.add (smul K g (sdag K h)).1.1 (smul K g (sdag K h)).1.1 = K.add (ChiGram.dot4 K (q4 g) (q4 h)) (ChiGram.dot4 K (q4 g) (q4 h)) := by
  dsimp only [smul, sdag, q4, ChiGram.dot4, ChiGram.c0, ChiGram.c1, ChiGram.c2, ChiGram.c3, cadd, cmul, cneg, cconj]; lib_ring

end CxPair

#print axioms CxPair.cmul_comm
#print axioms CxPair.cmul_assoc
#print axioms CxPair.cmul_add
#print axioms CxPair.conj_mul
#print axioms CxPair.nrm_mul
#print axioms CxPair.snrm_mul
#print axioms CxPair.tr_dot
