/-
  lib/acc/AccMagDiag.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, path 4): the localized diagonal
  lower bound. Candidates are indexed by bit lists v of length n (at most 2^n of them); the diagonal language reads
  its first n bits as an index and flips that candidate there.
    nthD, blk_shift, blk_nth   the input whose first n bits are v
    diagL E n x                 !(E (first n bits of x) x)
    diag_beats                  every candidate E v with |v| = n is wrong on diagL somewhere
    Cover E n s l               every oracle formula of size ≤ s and fan-in ≤ l, with any oracle that is false above
                                length l, computes on all inputs the same function as some candidate E v, |v| = n
    diag_loc                    Cover E n s l  ⇒  LBloc (diagL E n) s l    (with AccMagOrcFin.loc_of_trunc)
  So a localized lower bound by diagonalization exists as soon as the (formula, truncated oracle) functions can be
  covered by 2^n candidates; the cost is evaluating E, which is where the language leaves NP (diag_loc_np).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagOrcFin

namespace LibAccMagDiag
open Found.Pnp815 LibAccMagLocal LibAccMagOrcFin

def nthD : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: v, j + 1 => nthD v j

theorem blk_shift (x : Nat → Bool) : ∀ l o, blk x (o + 1) l = blk (fun j => x (j + 1)) o l
  | 0, _ => rfl
  | l + 1, o => by
    show x (o + 1) :: blk x (o + 1 + 1) l = x (o + 1) :: blk (fun j => x (j + 1)) (o + 1) l
    rw [blk_shift x l (o + 1)]

theorem blk_nth : ∀ v : List Bool, blk (nthD v) 0 v.length = v
  | [] => rfl
  | b :: v => by
    show nthD (b :: v) 0 :: blk (nthD (b :: v)) (0 + 1) v.length = b :: v
    rw [blk_shift]
    exact congrArg (b :: ·) (blk_nth v)

/-- the diagonal language. -/
def diagL (E : List Bool → (Nat → Bool) → Bool) (n : Nat) (x : Nat → Bool) : Bool := !(E (blk x 0 n) x)

theorem ne_not (b : Bool) : (!b) ≠ b := by cases b <;> exact fun h => Bool.noConfusion h

/-- **The diagonal beats every candidate.** -/
theorem diag_beats (E : List Bool → (Nat → Bool) → Bool) (n : Nat) (v : List Bool) (hv : v.length = n) :
    ∃ x, diagL E n x ≠ E v x :=
  ⟨nthD v, by
    show (!(E (blk (nthD v) 0 n) (nthD v))) ≠ E v (nthD v)
    rw [← hv, blk_nth]; exact ne_not _⟩

/-- the candidates cover every truncated-oracle formula of size ≤ s and fan-in ≤ l. -/
def Cover (E : List Bool → (Nat → Bool) → Bool) (n s l : Nat) : Prop :=
  ∀ O : List Bool → Bool, TruncAt l O → ∀ g : OF, szO g ≤ s → fiO g ≤ l →
    ∃ v : List Bool, v.length = n ∧ ∀ x, evO O x g = E v x

/-- **The localized diagonal lower bound.** -/
theorem diag_loc (E : List Bool → (Nat → Bool) → Bool) (n s l : Nat) (hC : Cover E n s l) : LBloc (diagL E n) s l :=
  loc_of_trunc _ s l (fun O hO g hs hl => match hC O hO g hs hl with
    | ⟨v, hv, he⟩ => match diag_beats E n v hv with
      | ⟨x, hx⟩ => ⟨x, fun e => hx (e.symm.trans (he x))⟩)

end LibAccMagDiag

#print axioms LibAccMagDiag.blk_shift
#print axioms LibAccMagDiag.blk_nth
#print axioms LibAccMagDiag.ne_not
#print axioms LibAccMagDiag.diag_beats
#print axioms LibAccMagDiag.diag_loc
