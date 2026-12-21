/-
  lib/acc/AccPolyAmp.lean — T46 shared library, ACC0 groundwork (P vs NP step 3, Beigel–Tarui): the amplifying
  polynomial applied to a bit-mask polynomial (lib/acc/AccMultilin, lib/acc/AccModAmp), with its value and size.
    scM a P          every coefficient times a
    ampM n P         3·P·P − 2·P·P·P as a list of monomials (concatenation is the sum)
    evalM_scM        eval (a·P) = a · eval P
    evalM_ampM       eval (ampM P) = amp (eval P) at every input mask
    lenM_ampM        ampM P has |P|^2 + |P|^3 monomials
    ampMN, evalM_ampMN, lenM_ampMN  j-fold iterate: value ampN j (eval P), size ampSz j |P| (s ↦ s^2 + s^3)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMultilin
import lib.acc.AccModAmp

namespace LibAccPolyAmp
open LibInt LibAccMultilin LibAccModAmp

def scM (a : Int) : PolM → PolM
  | [] => []
  | t :: P => (t.1, a * t.2) :: scM a P

theorem evalM_scM (n x : Nat) (a : Int) : ∀ P : PolM, evalM n x (scM a P) = a * evalM n x P
  | [] => by show (0 : Int) = a * 0; lib_int
  | t :: P => by
    show a * t.2 * ind (subB n t.1 x) + evalM n x (scM a P) = a * (t.2 * ind (subB n t.1 x) + evalM n x P)
    rw [evalM_scM n x a P]; generalize t.2 = b; generalize ind (subB n t.1 x) = c; generalize evalM n x P = d; lib_int

theorem lenM_scM (a : Int) : ∀ P : PolM, lenM (scM a P) = lenM P
  | [] => rfl
  | _ :: P => congrArg (· + 1) (lenM_scM a P)

/-- 3·P² − 2·P³. -/
def ampM (n : Nat) (P : PolM) : PolM :=
  scM 3 (mulM n P P) ++ scM (-2) (mulM n (mulM n P P) P)

/-- **The polynomial ampM P has value amp (eval P).** -/
theorem evalM_ampM (n x : Nat) (P : PolM) : evalM n x (ampM n P) = amp (evalM n x P) := by
  unfold ampM amp
  rw [evalM_app, evalM_scM, evalM_scM, evalM_mulM, evalM_mulM, evalM_mulM]
  generalize evalM n x P = y; lib_int

/-- **ampM P has |P|² + |P|³ monomials.** -/
theorem lenM_ampM (n : Nat) (P : PolM) : lenM (ampM n P) = lenM P * lenM P + lenM P * lenM P * lenM P := by
  unfold ampM; rw [lenM_app, lenM_scM, lenM_scM, lenM_mulM, lenM_mulM, lenM_mulM]

/-- the j-fold iterate. -/
def ampMN (n : Nat) : Nat → PolM → PolM
  | 0, P => P
  | j + 1, P => ampM n (ampMN n j P)

theorem evalM_ampMN (n x : Nat) : ∀ j (P : PolM), evalM n x (ampMN n j P) = ampN j (evalM n x P)
  | 0, _ => rfl
  | j + 1, P => by
    show evalM n x (ampM n (ampMN n j P)) = amp (ampN j (evalM n x P))
    rw [evalM_ampM, evalM_ampMN n x j P]

/-- size of the iterate (s ↦ s^2 + s^3, j times). -/
def ampSz : Nat → Nat → Nat
  | 0, s => s
  | j + 1, s => ampSz j s * ampSz j s + ampSz j s * ampSz j s * ampSz j s

theorem lenM_ampMN (n : Nat) : ∀ j (P : PolM), lenM (ampMN n j P) = ampSz j (lenM P)
  | 0, _ => rfl
  | j + 1, P => by
    show lenM (ampM n (ampMN n j P)) = _
    rw [lenM_ampM, lenM_ampMN n j P]; rfl

end LibAccPolyAmp

#print axioms LibAccPolyAmp.scM
#print axioms LibAccPolyAmp.evalM_scM
#print axioms LibAccPolyAmp.lenM_scM
#print axioms LibAccPolyAmp.ampM
#print axioms LibAccPolyAmp.evalM_ampM
#print axioms LibAccPolyAmp.lenM_ampM
#print axioms LibAccPolyAmp.ampMN
#print axioms LibAccPolyAmp.evalM_ampMN
#print axioms LibAccPolyAmp.ampSz
#print axioms LibAccPolyAmp.lenM_ampMN
