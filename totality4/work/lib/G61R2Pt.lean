/-
  lib/G61R2Pt.lean — T46 shared library (G1374k, L6 definitions): the grid coefficients whose symmetrizations must vanish.

  N = n+1. Relation weights r(m) (Q_mQ_(m+1) = U_mV_(m+1) as monomials), grid coefficients eQ (Q×Q grid) and eU (U×V grid):
    eQ i j = N(N+4) W(i,N)W(j,N) − (α′+β′)(i,j) − [1 ≤ j] β″(i+1, j−1) − [j = i+1] r(i)
    eU x y = −(N+1)(N+3) W(x,N−1)W(y,N+1) + [1 ≤ y](α″+β″)(x+1, y−1) + β′(y,x) + [y = x+1] r(x)
  symQ / symU are the sums over the 8 (resp. 4) images; symQ′ / symU′ take the reflected coordinates as arguments.
  Helper facts for generated case proofs: le_of_add, not_le_of_add, ne_of_add, sub_of_add.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.G61R2Rhs

namespace LibG61R2Pt
open DetChain LibRing LibSum LibSemi LibGridSym LibGridSym8 LibG61R2 LibG61R2Lhs LibG61R2Rhs

variable {R : Type} (K : CRing R)

def rhoPos : List (Nat × Nat × Nat × Nat) := [(6, 0, 2, 0), (40, 0, 3, 0), (8, 0, 4, 0), (36, 1, 3, 0), (12, 1, 4, 0), (64, 2, 0, 0), (56, 2, 1, 0), (4, 2, 4, 0), (80, 3, 0, 0), (112, 3, 1, 0), (32, 4, 0, 0), (28, 4, 2, 0), (16, 5, 0, 0), (8, 6, 0, 0)]
def rhoNeg : List (Nat × Nat × Nat × Nat) := [(10, 0, 0, 0), (12, 0, 1, 0), (40, 1, 1, 0), (112, 1, 2, 0), (148, 2, 2, 0), (20, 2, 3, 0), (16, 3, 3, 0), (24, 5, 1, 0)]

/-- relation weight: ρ(m, N) for 2m+1 < N, 4(m+1)³(m+2)³ (= (N+1)³(N+3)³/16) for 2m+1 = N, else 0. -/
def r (n m : Nat) : R :=
  K.add (K.mul (ind K (decide (2 * m + 1 < n + 1))) (sub K (peval K rhoPos m (n + 1) 0) (peval K rhoNeg m (n + 1) 0)))
    (K.mul (ind K (decide (2 * m + 1 = n + 1)))
      (K.mul (castN K 4) (K.mul (pw K (castN K (m + 1)) 3) (pw K (castN K (m + 2)) 3))))

def eQ (n i j : Nat) : R :=
  sub K (sub K (sub K (K.mul (K.mul (castN K (n + 1)) (castN K (n + 5))) (K.mul (W K i (n + 1)) (W K j (n + 1))))
      (K.add (alphaP K n i j) (betaP K n i j)))
      (K.mul (ind K (decide (1 ≤ j))) (betaR K n (i + 1) (j - 1))))
    (K.mul (ind K (decide (j = i + 1))) (r K n i))

def eU (n x y : Nat) : R :=
  K.add (K.add (K.add (K.neg (K.mul (K.mul (castN K (n + 2)) (castN K (n + 4))) (K.mul (W K x n) (W K y (n + 2)))))
      (K.mul (ind K (decide (1 ≤ y))) (K.add (alphaR K n (x + 1) (y - 1)) (betaR K n (x + 1) (y - 1)))))
      (betaP K n y x))
    (K.mul (ind K (decide (y = x + 1))) (r K n x))

/-- sum of eQ over the 8 images, reflected coordinates given as arguments. -/
def symQ' (n i j i' j' : Nat) : R :=
  K.add (K.add (K.add (eQ K n i j) (eQ K n i' j)) (K.add (eQ K n i j') (eQ K n i' j')))
    (K.add (K.add (eQ K n j i) (eQ K n j i')) (K.add (eQ K n j' i) (eQ K n j' i')))

def symU' (n x y x' y' : Nat) : R :=
  K.add (K.add (eU K n x y) (eU K n x' y)) (K.add (eU K n x y') (eU K n x' y'))

theorem le_of_add (x y c : Nat) (h : y = x + c) : x ≤ y := h ▸ Nat.le_add_right x c
theorem lt_of_add (x y c : Nat) (h : y = x + 1 + c) : x < y := h ▸ Nat.le_add_right (x + 1) c
theorem not_le_of_add (x y c : Nat) (h : x = y + 1 + c) : ¬ x ≤ y := fun hle =>
  Nat.lt_irrefl y (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self y) (h ▸ Nat.le_add_right (y + 1) c)) hle)
theorem not_lt_of_add (x y c : Nat) (h : x = y + c) : ¬ x < y := fun hlt =>
  Nat.lt_irrefl y (Nat.lt_of_le_of_lt (h ▸ Nat.le_add_right y c) hlt)
theorem ne_of_add_l (x y c : Nat) (h : x = y + 1 + c) : x ≠ y := fun he => not_le_of_add x y c h (he ▸ Nat.le_refl x)
theorem ne_of_add_r (x y c : Nat) (h : y = x + 1 + c) : x ≠ y := fun he => not_le_of_add y x c h (he ▸ Nat.le_refl y)
theorem sub_of_add (x y c : Nat) (h : x = y + c) : x - y = c := by rw [h]; exact LibMacMahon.sub_left' y c

end LibG61R2Pt

#print axioms LibG61R2Pt.le_of_add
#print axioms LibG61R2Pt.not_le_of_add
#print axioms LibG61R2Pt.ne_of_add_l
#print axioms LibG61R2Pt.ne_of_add_r
#print axioms LibG61R2Pt.not_lt_of_add
#print axioms LibG61R2Pt.lt_of_add
#print axioms LibG61R2Pt.sub_of_add
