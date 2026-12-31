/-
  lib/PolyDiv.lean — T46 shared library, cycle 104: division by a monic polynomial (general form of the remainder theorem).

  Polynomials are LibPoly coefficient lists (lowest degree first). For monic q = qc ++ [1] (degree m = |qc|):
    divM qc p          (quotient, remainder), remainder of length m
    div_spec           p(x) = q(x)·quotient(x) + remainder(x)          (any commutative ring; no division)
    len_rem            |remainder| = m   (degree < m)
  (agent1 LANGLANDS: "irreducible cubic ⇒ field — needs polynomial division"; general form of PolyFactor/Poly.divLin.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerCrit
import lib.IntRing

namespace LibPolyDiv
open DetChain LibRing LibPoly

variable {R : Type} (K : CRing R)

/-- Split off the last element: c :: l = ini ++ [ld]. -/
def initLast : R → List R → List R × R
  | c, [] => ([], c)
  | c, d :: l => (c :: (initLast d l).1, (initLast d l).2)

theorem len_initLast : ∀ (c : R) (l : List R), (initLast c l).1.length = l.length
  | _, [] => rfl
  | _, d :: l => congrArg (· + 1) (len_initLast d l)

theorem ev_initLast (x : R) : ∀ (c : R) (l : List R),
    ev K (c :: l) x = K.add (ev K (initLast c l).1 x) (K.mul (LibRing.pw K x l.length) (initLast c l).2)
  | c, [] => by show K.add c (K.mul x K.zero) = K.add K.zero (K.mul K.one c); lib_ring
  | c, d :: l => by
    show K.add c (K.mul x (ev K (d :: l) x))
      = K.add (K.add c (K.mul x (ev K (initLast d l).1 x))) (K.mul (K.mul (LibRing.pw K x l.length) x) (initLast d l).2)
    rw [ev_initLast x d l]; lib_ring

/-- a − ld·b for lists of equal length. -/
def smul (ld : R) : List R → List R → List R
  | [], [] => []
  | [], _ :: _ => []
  | a :: l, [] => a :: l
  | a :: l, b :: m => K.add a (K.neg (K.mul ld b)) :: smul ld l m

theorem smul_spec (ld x : R) : ∀ (a b : List R), a.length = b.length →
    ev K (smul K ld a b) x = K.add (ev K a x) (K.neg (K.mul ld (ev K b x))) ∧ (smul K ld a b).length = a.length
  | [], [], _ => ⟨by show K.zero = K.add K.zero (K.neg (K.mul ld K.zero)); lib_ring, rfl⟩
  | [], _ :: _, h => absurd h (fun h' => Nat.noConfusion h')
  | _ :: _, [], h => absurd h (fun h' => Nat.noConfusion h')
  | a :: l, b :: m, h => by
    have ⟨e, hl⟩ := smul_spec ld x l m (Nat.succ.inj h)
    refine ⟨?_, congrArg (· + 1) hl⟩
    show K.add (K.add a (K.neg (K.mul ld b))) (K.mul x (ev K (smul K ld l m) x))
      = K.add (K.add a (K.mul x (ev K l x))) (K.neg (K.mul ld (K.add b (K.mul x (ev K m x)))))
    rw [e]; lib_ring

/-- **Division.** q = qc ++ [1]. -/
def divM (qc : List R) : List R → List R × List R
  | [] => ([], LibEulerCrit.zeros K qc.length)
  | c :: p =>
    let r := divM qc p
    let il := initLast c r.2
    (il.2 :: r.1, smul K il.2 il.1 qc)

theorem ev_zeros (x : R) : ∀ n, ev K (LibEulerCrit.zeros K n) x = K.zero
  | 0 => rfl
  | n + 1 => by show K.add K.zero (K.mul x (ev K (LibEulerCrit.zeros K n) x)) = K.zero; rw [ev_zeros x n]; lib_ring

theorem len_zeros : ∀ n, (LibEulerCrit.zeros K n : List R).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_zeros n)

theorem ev_q (qc : List R) (x : R) : ev K (qc ++ [K.one]) x = K.add (ev K qc x) (LibRing.pw K x qc.length) := by
  induction qc with
  | nil => show K.add K.one (K.mul x K.zero) = K.add K.zero K.one; lib_ring
  | cons a l ih =>
    show K.add a (K.mul x (ev K (l ++ [K.one]) x)) = K.add (K.add a (K.mul x (ev K l x))) (K.mul (LibRing.pw K x l.length) x)
    rw [ih]; lib_ring

/-- **Division identity and length of the remainder.** -/
theorem div_spec (qc : List R) (x : R) : ∀ p : List R,
    ev K p x = K.add (K.mul (ev K (qc ++ [K.one]) x) (ev K (divM K qc p).1 x)) (ev K (divM K qc p).2 x) ∧
    (divM K qc p).2.length = qc.length
  | [] => ⟨by
      show K.zero = K.add (K.mul _ K.zero) (ev K (LibEulerCrit.zeros K qc.length) x)
      rw [ev_zeros]; lib_ring, len_zeros K _⟩
  | c :: p => by
    have ⟨e, hl⟩ := div_spec qc x p
    have hil := len_initLast c (divM K qc p).2
    rw [hl] at hil
    have ⟨es, ls⟩ := smul_spec K (initLast c (divM K qc p).2).2 x (initLast c (divM K qc p).2).1 qc hil
    refine ⟨?_, ls.trans hil⟩
    show K.add c (K.mul x (ev K p x)) = K.add (K.mul (ev K (qc ++ [K.one]) x)
        (K.add (initLast c (divM K qc p).2).2 (K.mul x (ev K (divM K qc p).1 x))))
      (ev K (smul K (initLast c (divM K qc p).2).2 (initLast c (divM K qc p).2).1 qc) x)
    rw [es, ev_q, e]
    have ei := ev_initLast K x c (divM K qc p).2
    rw [hl] at ei
    -- in c + x(qQ' + R'), c + x R' = ini + x^m ld
    have : K.add c (K.mul x (ev K (divM K qc p).2 x)) = ev K (c :: (divM K qc p).2) x := rfl
    generalize (initLast c (divM K qc p).2).1 = ini at ei ⊢
    generalize (initLast c (divM K qc p).2).2 = ld at ei ⊢
    rw [ev_q] at *
    generalize ev K (divM K qc p).1 x = Q at *
    generalize ev K (divM K qc p).2 x = Rr at *
    rw [← this] at ei
    generalize LibRing.pw K x qc.length = xm at *
    generalize ev K qc x = Qc at *
    generalize ev K ini x = I at *
    -- c + x((Qc + xm) Q + Rr) = (Qc + xm)(ld + x Q) + (I − ld Qc), c + x Rr = I + xm ld
    calc K.add c (K.mul x (K.add (K.mul (K.add Qc xm) Q) Rr))
        = K.add (K.add c (K.mul x Rr)) (K.mul x (K.mul (K.add Qc xm) Q)) := by lib_ring
      _ = K.add (K.add I (K.mul xm ld)) (K.mul x (K.mul (K.add Qc xm) Q)) := by rw [ei]
      _ = _ := by lib_ring

/-- Test: x³ + 2 divided by x² − 1 (qc = [−1, 0]): quotient x (coefficient list [0, 1, 0, 0]), remainder x + 2. -/
example : divM LibInt.intR [-1, 0] [2, 0, 0, 1] = ([0, 1, 0, 0], [2, 1]) := by decide

end LibPolyDiv

#print axioms LibPolyDiv.ev_initLast
#print axioms LibPolyDiv.smul_spec
#print axioms LibPolyDiv.div_spec

#print axioms LibPolyDiv.len_initLast
#print axioms LibPolyDiv.ev_zeros
#print axioms LibPolyDiv.len_zeros
#print axioms LibPolyDiv.ev_q
