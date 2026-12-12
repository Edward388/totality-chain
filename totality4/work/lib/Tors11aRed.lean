/-
  lib/Tors11aRed.lean — T46 shared library (G2234, for agent2 BSD (11a)): the five rational 5-torsion points of 11a
  (O, T = (5, 5), 2T = (16, −61), 3T = (16, 60), 4T = (5, −6); lib/Tors11a) stay distinct modulo every good prime
  p = 2, 3, 5, 7, 13, so E(ℚ)[5] embeds in E(𝔽_p); the point counts #E(𝔽_p) = 5, 5, 5, 10, 10 (lib/Quat11Points) are
  multiples of 5 accordingly (lib/Quat11Cong5.pts_cong5).
    tors         the four affine torsion points
    distinctB    pairwise distinct after reduction mod p (Bool)
    inject       distinctB p = true for p = 2, 3, 5, 7, 13
    on_modp      each reduced point satisfies the curve equation mod p (from the integer equation, lib/Tors11a)
  Lean 4 core only, decided, no axioms.
-/
import lib.Tors11a

namespace LibTors11aRed
open LibTors11a

def tors : List (Int × Int) := [(5, 5), (16, -61), (16, 60), (5, -6)]

def red (p : Int) (P : Int × Int) : Int × Int := (P.1 % p, P.2 % p)

def allDistinct : List (Int × Int) → Bool
  | [] => true
  | P :: l => l.all (fun Q => !(decide (P = Q))) && allDistinct l

def distinctB (p : Int) : Bool := allDistinct (tors.map (red p))

/-- **E(ℚ)[5] → E(𝔽_p) is injective** for p = 2, 3, 5, 7, 13 (the four affine points stay distinct and affine). -/
theorem inject : distinctB 2 = true ∧ distinctB 3 = true ∧ distinctB 5 = true ∧ distinctB 7 = true ∧
    distinctB 13 = true := by decide

def cubE (x : Int) : Int := x * x * x - x * x - 10 * x - 20
def quyE (y : Int) : Int := y * y + y

/-- each torsion point satisfies the curve equation over ℤ, hence mod every p -/
theorem on_int : tors.all (fun P => decide (quyE P.2 = cubE P.1)) = true := by decide

/-- **the reduced points lie on E mod p** (p = 2, 3, 5, 7, 13) -/
theorem on_modp : [2, 3, 5, 7, 13].all (fun (p : Int) =>
    tors.all (fun P => decide ((quyE (P.2 % p) - cubE (P.1 % p)) % p = 0))) = true := by decide

end LibTors11aRed

#print axioms LibTors11aRed.inject
#print axioms LibTors11aRed.on_int
#print axioms LibTors11aRed.on_modp
