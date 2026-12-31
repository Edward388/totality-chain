/-
  lib/CMCurves.lean — T46 shared library (G2247, for agent1 T48 (CM curves of the class-number-one fields ℚ(√−d),
  d = 7, 11, 19, 43, 67, 163)): the CM pattern of the Frobenius traces, computed.
  Curves (minimal models, conductor d²):  49a  y² + xy = x³ − x² − 2x − 1;   121b  y² + y = x³ − x² − 7x + 10;
    361a  y² + y = x³ − 38x + 90;   1849a  y² + y = x³ − 860x + 9707;   4489a  y² + y = x³ − 7370x + 243528;
    26569a  y² + y = x³ − 2174420x + 1234136692.
  For every prime p < 60, p ≠ d:
    p inert in ℚ(√−d)  (−d not a square mod p; for p = 2: d ≢ 7 mod 8)  ⇒  aₚ = 0        (supersingular)
    p split                                                              ⇒  aₚ² + d b² = 4p for some b  (aₚ = ±trace of
                                                                              a generator π of norm p, 4p = (2u + v)² + dv²)
    ptsW c p     #E(𝔽_p) by counting (Int residues),  apW c p = p + 1 − #E(𝔽_p)
    cmB d c p    the pattern as a Bool,  cm_all: cmB holds for all six curves and all such p
  Lean 4 core only, decided, no axioms.
-/
import lib.Quat11Points

namespace LibCMCurves
open LibQuat11Points

structure W where
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a6 : Int

def onB (c : W) (p : Nat) (x y : Int) : Bool :=
  decide ((y * y + c.a1 * x * y + c.a3 * y - (x * x * x + c.a2 * x * x + c.a4 * x + c.a6)) % (p : Int) = 0)

def ptsW (c : W) (p : Nat) : Nat :=
  1 + ((rangeN p).map (fun (x : Nat) => ((rangeN p).filter (fun (y : Nat) => onB c p (x : Int) (y : Int))).length)).foldr (· + ·) 0

def apW (c : W) (p : Nat) : Int := ((p + 1 : Nat) : Int) - ((ptsW c p : Nat) : Int)

/-- p splits in ℚ(√−d) (d odd): for p = 2, d ≡ 7 mod 8; for odd p, −d is a square mod p -/
def splitB (d p : Nat) : Bool :=
  if p = 2 then decide (d % 8 = 7) else (rangeN p).any (fun x => decide ((x * x + d) % p = 0))

def normB (d p : Nat) (a : Int) : Bool :=
  (rangeN (p + 1)).any (fun (b : Nat) => decide (a * a + (d : Int) * (b : Int) * (b : Int) = 4 * (p : Int)))

def cmB (d : Nat) (c : W) (p : Nat) : Bool := if splitB d p then normB d p (apW c p) else decide (apW c p = 0)

def c7 : W := ⟨1, -1, 0, -2, -1⟩
def c11 : W := ⟨0, -1, 1, -7, 10⟩
def c19 : W := ⟨0, 0, 1, -38, 90⟩
def c43 : W := ⟨0, 0, 1, -860, 9707⟩
def c67 : W := ⟨0, 0, 1, -7370, 243528⟩
def c163 : W := ⟨0, 0, 1, -2174420, 1234136692⟩

def primes60 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

def allCM (d : Nat) (c : W) : Bool := (primes60.filter (fun p => !(decide (p = d)))).all (fun p => cmB d c p)

theorem cm7 : allCM 7 c7 = true := by decide +kernel
theorem cm11 : allCM 11 c11 = true := by decide +kernel
theorem cm19 : allCM 19 c19 = true := by decide +kernel
theorem cm43 : allCM 43 c43 = true := by decide +kernel
theorem cm67 : allCM 67 c67 = true := by decide +kernel
theorem cm163 : allCM 163 c163 = true := by decide +kernel

/-- **CM pattern for the six class-number-one CM curves** at all primes p < 60, p ≠ d. -/
theorem cm_all : allCM 7 c7 = true ∧ allCM 11 c11 = true ∧ allCM 19 c19 = true ∧ allCM 43 c43 = true ∧
    allCM 67 c67 = true ∧ allCM 163 c163 = true := ⟨cm7, cm11, cm19, cm43, cm67, cm163⟩

end LibCMCurves

#print axioms LibCMCurves.cm_all

#print axioms LibCMCurves.cm7
#print axioms LibCMCurves.cm11
#print axioms LibCMCurves.cm19
#print axioms LibCMCurves.cm43
#print axioms LibCMCurves.cm67
#print axioms LibCMCurves.cm163
