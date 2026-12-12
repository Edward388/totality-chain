/-
  T327. found/RootBloch -- condensed matter, a branch: the discrete translation group and
  Bloch's theorem.

  Wave functions on the integer lattice with values in the chain's complex numbers
  (OneMove link 26, Gaussian integers). The translation T psi(x) = psi(x + 1) generates
  the discrete translation group (the shifts of T326).
    * the tight-binding Hamiltonian H psi(x) = psi(x + 1) + psi(x - 1) commutes with T;
    * Bloch's theorem: if psi is an eigenfunction of T, T psi = lambda psi, then
      psi(x + n) = lambda^n psi(x) for every n -- the wave function is a plane wave
      lambda^x times its value in one cell.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.user.OneMove
import lib.IntRing

namespace Found.RootBloch

open OneMove LibInt

theorem pair_eq {A B : Type} {u v : Pair A B} (h1 : p1 u = p1 v) (h2 : p2 u = p2 v) : u = v := by
  cases u
  cases v
  cases h1
  cases h2
  rfl

/-- Multiplication of the chain's complex numbers is associative. -/
theorem cmul_assoc (a b c : Cx) : cmul a (cmul b c) = cmul (cmul a b) c := by
  apply pair_eq
  · show p1 a * (p1 b * p1 c - p2 c * p2 b) - (p2 c * p1 b + p2 b * p1 c) * p2 a
        = (p1 a * p1 b - p2 b * p2 a) * p1 c - p2 c * (p2 b * p1 a + p2 a * p1 b)
    lib_int
  · show (p2 c * p1 b + p2 b * p1 c) * p1 a + p2 a * (p1 b * p1 c - p2 c * p2 b)
        = p2 c * (p1 a * p1 b - p2 b * p2 a) + (p2 b * p1 a + p2 a * p1 b) * p1 c
    lib_int

/-- Translation by one cell. -/
def T (psi : Int -> Cx) : Int -> Cx := fun x => psi (x + 1)

/-- The tight-binding Hamiltonian. -/
def H (psi : Int -> Cx) : Int -> Cx := fun x => cadd (psi (x + 1)) (psi (x + -1))

/-- H commutes with the translations. -/
theorem H_T (psi : Int -> Cx) (x : Int) : T (H psi) x = H (T psi) x := by
  show cadd (psi (x + 1 + 1)) (psi (x + 1 + -1)) = cadd (psi (x + 1 + 1)) (psi (x + -1 + 1))
  have e : x + 1 + -1 = x + -1 + 1 := by lib_int
  rw [e]

def cpow (l : Cx) : Nat -> Cx
  | 0 => c1
  | n + 1 => cmul l (cpow l n)

/-- Bloch's theorem: an eigenfunction of the translation is a plane wave. -/
theorem bloch (psi : Int -> Cx) (l : Cx) (eig : forall x, psi (x + 1) = cmul l (psi x)) (x : Int) :
    forall n : Nat, psi (x + Int.ofNat n) = cmul (cpow l n) (psi x)
  | 0 => by
      show psi (x + 0) = cmul c1 (psi x)
      have e : x + 0 = x := by lib_int
      rw [e]
      apply pair_eq
      · show p1 (psi x) = 1 * p1 (psi x) - p2 (psi x) * 0
        lib_int
      · show p2 (psi x) = p2 (psi x) * 1 + 0 * p1 (psi x)
        lib_int
  | n + 1 => by
      have e : x + Int.ofNat (n + 1) = (x + Int.ofNat n) + 1 := by
        show x + (Int.ofNat n + 1) = x + Int.ofNat n + 1
        lib_int
      rw [e, eig, bloch psi l eig x n, cmul_assoc]
      rfl

end Found.RootBloch

#print axioms Found.RootBloch.pair_eq
#print axioms Found.RootBloch.cmul_assoc
#print axioms Found.RootBloch.H_T
#print axioms Found.RootBloch.bloch
