/-
  ns/Stretch3D.lean — T37 cycle 14: in three dimensions a single triad transfers enstrophy.

  Lean 4 core; concrete integer computation by rfl.

  For the trilinear form of ns/FourierGalerkin (ι factored out),
      B(u, v, w) = Σ_{p,q,r distinct, k_p + k_q + k_r = 0} (u_p · k_q)(v_q · w_r),
  on the triad k₀ = (1,0,0), k₁ = (0,1,0), k₂ = (−1,−1,0) with divergence-free modes
  u₀ = (0,1,3), u₁ = (3,0,0), u₂ = (2,−2,−1):
    energy_zero        B(u, u, u) = 0                     (FourierGalerkin.neutral, here by computation)
    enstrophy_nonzero  B(u, u, |k|² u) = −9 ≠ 0            the |k|²-weighted product is not neutral
    planar_zero        with the out-of-plane components removed (a 2D flow), B(u, u, |k|² u) = 0
                       (Enstrophy2D.triad_enstrophy)
  So the hypothesis `neutral` of Enstrophy2D.cn_weighted with w = |k|² fails in 3D already for one
  triad: the vortex-stretching transfer, the place where the 2D argument stops (R1-gap).
-/
namespace Stretch3D

def dot (a b : Int × Int × Int) : Int := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def addv (a b : Int × Int × Int) : Int × Int × Int := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def z0 (z : Int) : Bool := match z with
  | Int.ofNat n => Nat.beq n 0
  | Int.negSucc _ => false
def isZero (a : Int × Int × Int) : Bool := z0 a.1 && z0 a.2.1 && z0 a.2.2

def kv : Nat → Int × Int × Int
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | _ => (-1, -1, 0)

def u3 : Nat → Int × Int × Int
  | 0 => (0, 1, 3)
  | 1 => (3, 0, 0)
  | _ => (2, -2, -1)

def u2 : Nat → Int × Int × Int
  | 0 => (0, 1, 0)
  | 1 => (3, 0, 0)
  | _ => (2, -2, 0)

def scale (c : Int) (a : Int × Int × Int) : Int × Int × Int := (c * a.1, c * a.2.1, c * a.2.2)

def idx : List Nat := [0, 1, 2]

def B (u v w : Nat → Int × Int × Int) : Int :=
  idx.foldl (fun s p => idx.foldl (fun s q => idx.foldl (fun s r =>
    cond ((!(Nat.beq p q) && !(Nat.beq q r) && !(Nat.beq p r)) && isZero (addv (addv (kv p) (kv q)) (kv r)))
      (s + dot (u p) (kv q) * dot (v q) (w r)) s) s) s) 0

def weighted (u : Nat → Int × Int × Int) : Nat → Int × Int × Int := fun i => scale (dot (kv i) (kv i)) (u i)

theorem div_free : dot (u3 0) (kv 0) = 0 ∧ dot (u3 1) (kv 1) = 0 ∧ dot (u3 2) (kv 2) = 0 ∧
    dot (u2 0) (kv 0) = 0 ∧ dot (u2 1) (kv 1) = 0 ∧ dot (u2 2) (kv 2) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem energy_zero : B u3 u3 u3 = 0 := rfl
theorem enstrophy_nonzero : B u3 u3 (weighted u3) = -9 := rfl
theorem planar_zero : B u2 u2 (weighted u2) = 0 := rfl

end Stretch3D

#print axioms Stretch3D.div_free
#print axioms Stretch3D.energy_zero
#print axioms Stretch3D.enstrophy_nonzero
#print axioms Stretch3D.planar_zero
