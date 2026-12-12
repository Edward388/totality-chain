/-
  T75. found/Sequent — the sequent calculus LJ (→, ∧) and cut elimination.

  * `LJ c Γ A`: sequents with left rules acting on a hypothesis; the cut
    rule is available only when `c = true`.
  * LJ → ND: every sequent derivation (with cuts) is a natural deduction
    term (cut and left rules become β-redexes).
  * ND normal forms → cut-free LJ: Nf/Ne translate into cut-free sequent
    derivations (eliminations on a hypothesis become left rules).
  * Cut elimination: LJ with cut → ND → normalize (T74) → cut-free LJ.
    Hence ND, LJ and cut-free LJ prove the same sequents; no cut-free (so no)
    derivation of an atom from no hypotheses.

  Lean 4 core only, hand-written, structural recursion, no axioms.
-/
import found.ND

namespace Found

namespace ND

inductive LJ (c : Bool) : List Ty → Ty → Type where
  | ax {Γ A} : Var Γ A → LJ c Γ A
  | impR {Γ A B} : LJ c (A :: Γ) B → LJ c Γ (.arr A B)
  | impL {Γ A B C} : Var Γ (.arr A B) → LJ c Γ A → LJ c (B :: Γ) C → LJ c Γ C
  | andR {Γ A B} : LJ c Γ A → LJ c Γ B → LJ c Γ (.prod A B)
  | andL {Γ A B C} : Var Γ (.prod A B) → LJ c (A :: B :: Γ) C → LJ c Γ C
  | cut {Γ A C} : c = true → LJ c Γ A → LJ c (A :: Γ) C → LJ c Γ C

/-! ## LJ → ND -/

def toTm {c : Bool} {Γ : List Ty} {A : Ty} : LJ c Γ A → Tm Γ A
  | .ax v => .var v
  | .impR d => .lam (toTm d)
  | .impL v d e => .app (.lam (toTm e)) (.app (.var v) (toTm d))
  | .andR d e => .pair (toTm d) (toTm e)
  | .andL v e => .app (.app (.lam (.lam (toTm e))) (.snd (.var v))) (.fst (.var v))
  | .cut _ d e => .app (.lam (toTm e)) (toTm d)

/-! ## renaming of sequent derivations -/

def Ren (Γ Δ : List Ty) : Type := (X : Ty) → Var Γ X → Var Δ X

def Ren.lift {Γ Δ : List Ty} {A : Ty} (r : Ren Γ Δ) : Ren (A :: Γ) (A :: Δ) :=
  fun _ v => match v with
    | .z => .z
    | .s v => .s (r _ v)

def renLJ {c : Bool} {Γ Δ : List Ty} {C : Ty} (r : Ren Γ Δ) : LJ c Γ C → LJ c Δ C
  | .ax v => .ax (r _ v)
  | .impR d => .impR (renLJ r.lift d)
  | .impL v d e => .impL (r _ v) (renLJ r d) (renLJ r.lift e)
  | .andR d e => .andR (renLJ r d) (renLJ r e)
  | .andL v e => .andL (r _ v) (renLJ r.lift.lift e)
  | .cut h d e => .cut h (renLJ r d) (renLJ r.lift e)

def wk1 {Γ : List Ty} {B : Ty} : Ren Γ (B :: Γ) := fun _ v => .s v

/-- use an existing hypothesis for the first one -/
def contractTo {Γ : List Ty} {A : Ty} (v : Var Γ A) : Ren (A :: Γ) Γ :=
  fun _ u => match u with
    | .z => v
    | .s u => u

def renFst {Γ : List Ty} {A B : Ty} : Ren (A :: Γ) (A :: B :: Ty.prod A B :: Γ) :=
  fun _ u => match u with
    | .z => .z
    | .s u => .s (.s (.s u))

def renSnd {Γ : List Ty} {A B : Ty} : Ren (B :: Γ) (A :: B :: Ty.prod A B :: Γ) :=
  fun _ u => match u with
    | .z => .s .z
    | .s u => .s (.s (.s u))

/-! ## normal forms → cut-free LJ -/

mutual
def nfLJ {Γ : List Ty} {A : Ty} : Nf Γ A → LJ false Γ A
  | .ne n => neLJ n _ (.ax .z)
  | .lam m => .impR (nfLJ m)
  | .pair a b => .andR (nfLJ a) (nfLJ b)
def neLJ {Γ : List Ty} {A : Ty} : Ne Γ A → (C : Ty) → LJ false (A :: Γ) C → LJ false Γ C
  | .var v, _, k => renLJ (contractTo v) k
  | .app n m, _, k => neLJ n _ (.impL .z (renLJ wk1 (nfLJ m)) (renLJ wk1.lift k))
  | .fst n, _, k => neLJ n _ (.andL .z (renLJ renFst k))
  | .snd n, _, k => neLJ n _ (.andL .z (renLJ renSnd k))
end

/-- cut elimination -/
def cutElim {Γ : List Ty} {A : Ty} (d : LJ true Γ A) : LJ false Γ A := nfLJ (nf (toTm d))

/-- cut-free derivations are derivations -/
def withCut {Γ : List Ty} {A : Ty} : LJ false Γ A → LJ true Γ A
  | .ax v => .ax v
  | .impR d => .impR (withCut d)
  | .impL v d e => .impL v (withCut d) (withCut e)
  | .andR d e => .andR (withCut d) (withCut e)
  | .andL v e => .andL v (withCut e)
  | .cut h _ _ => Bool.noConfusion h

/-- ND → cut-free LJ (so ND, LJ, cut-free LJ prove the same sequents) -/
def ndToLJ {Γ : List Ty} {A : Ty} (t : Tm Γ A) : LJ false Γ A := nfLJ (nf t)

/-- no cut-free derivation of an atom from no hypotheses (subformula argument) -/
theorem cutfree_no_atom (n : Nat) (d : LJ false [] (.base n)) : False :=
  match d with
  | .ax v => nomatch v
  | .impL v _ _ => nomatch v
  | .andL v _ => nomatch v
  | .cut h _ _ => Bool.noConfusion h

/-- hence none with cuts either -/
theorem lj_no_atom (n : Nat) (d : LJ true [] (.base n)) : False := cutfree_no_atom n (cutElim d)

end ND

end Found

#print axioms Found.ND.toTm
#print axioms Found.ND.renLJ
#print axioms Found.ND.nfLJ
#print axioms Found.ND.neLJ
#print axioms Found.ND.cutElim
#print axioms Found.ND.withCut
#print axioms Found.ND.ndToLJ
#print axioms Found.ND.cutfree_no_atom
#print axioms Found.ND.lj_no_atom
