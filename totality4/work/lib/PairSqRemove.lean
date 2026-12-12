/-
  lib/PairSqRemove.lean — T46 shared library: removal sums of the pair-square sum (any commutative ring).

    rowSq_remove    Σ_i rowSq c (l∖x_i) + rowSq c l = n · rowSq c l
    pairSq_remove   Σ_i pairSq (l∖x_i) + 2 pairSq l = n · pairSq l      (each pair survives n − 2 removals)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumRemove
import lib.PsumVar

namespace LibPairSqRemove
open DetChain LibRing LibDerivEsym LibPsumVar LibPsumRemove

variable {R : Type} (K : CRing R)

theorem rowSq_remove (c : R) : ∀ l : List R,
    K.add (R1 K (fun o => rowSq K c o) l) (rowSq K c l) = K.mul (castN K l.length) (rowSq K c l)
  | [] => by show K.add K.zero K.zero = K.mul K.zero K.zero; lib_ring
  | b :: l => by
    have e : R1 K (fun o => rowSq K c (b :: o)) l =
        K.add (R1 K (fun _ => K.mul (sub K c b) (sub K c b)) l) (R1 K (fun o => rowSq K c o) l) :=
      R1_add K l (fun _ => K.mul (sub K c b) (sub K c b)) (fun o => rowSq K c o)
    have ih := rowSq_remove c l
    have h2 : R1 K (fun o => rowSq K c o) l =
        K.add (K.mul (castN K l.length) (rowSq K c l)) (K.neg (rowSq K c l)) := by
      rw [← ih]; lib_ring
    show K.add (K.add (rowSq K c l) (R1 K (fun o => rowSq K c (b :: o)) l))
        (K.add (K.mul (sub K c b) (sub K c b)) (rowSq K c l)) =
      K.mul (K.add K.one (castN K l.length)) (K.add (K.mul (sub K c b) (sub K c b)) (rowSq K c l))
    rw [e, R1_const K _ l, h2]; lib_ring

theorem pairSq_remove : ∀ l : List R,
    K.add (R1 K (pairSq K) l) (K.add (pairSq K l) (pairSq K l)) = K.mul (castN K l.length) (pairSq K l)
  | [] => by show K.add K.zero (K.add K.zero K.zero) = K.mul K.zero K.zero; lib_ring
  | b :: l => by
    have e : R1 K (fun o => pairSq K (b :: o)) l =
        K.add (R1 K (fun o => rowSq K b o) l) (R1 K (pairSq K) l) :=
      R1_add K l (fun o => rowSq K b o) (pairSq K)
    have ih := pairSq_remove l
    have h1 : R1 K (fun o => rowSq K b o) l =
        K.add (K.mul (castN K l.length) (rowSq K b l)) (K.neg (rowSq K b l)) := by
      rw [← rowSq_remove K b l]; lib_ring
    have h2 : R1 K (pairSq K) l =
        K.add (K.mul (castN K l.length) (pairSq K l)) (K.neg (K.add (pairSq K l) (pairSq K l))) := by
      rw [← ih]; lib_ring
    show K.add (K.add (pairSq K l) (R1 K (fun o => pairSq K (b :: o)) l))
        (K.add (K.add (rowSq K b l) (pairSq K l)) (K.add (rowSq K b l) (pairSq K l))) =
      K.mul (K.add K.one (castN K l.length)) (K.add (rowSq K b l) (pairSq K l))
    rw [e, h1, h2]; lib_ring

end LibPairSqRemove

#print axioms LibPairSqRemove.rowSq_remove
#print axioms LibPairSqRemove.pairSq_remove
