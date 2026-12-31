/-
  lib/acc/AccSpanAgree.lean — T46 shared library, P vs NP cell 5' (round 1486). Two 0/1 points that give every form
  of B the same value give every form in the span of B the same value (span_agree; from LibAccLinSpan.forced and
  lcE_congr). Use (round 1485): if the all-ones form lies in the F_2 span of the large gates' weight forms (mod 2),
  then any two inputs with the same large-gate counts mod 2 have counts of ones of the same parity, so a unit that
  keeps every large gate mod 6 changes the count of ones by an even number: no unit with net change 1 mod 4 exists.
    Agree (definition); lcE_congr, span_agree
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLinSpan
namespace LibAccSpanAgree
set_option autoImplicit false
open DetChain
open LibAccALMSol (linEv)
open LibAccVecSp (InSp)
open LibAccLinSpan (lcE forced)

variable {R : Type} (K : CRing R)

/-- p and q give every form of the list the same value. -/
def Agree (p q : Nat → Bool) (n : Nat) : List (Nat → R) → Prop
  | [] => True
  | v :: L => linEv K v p n = linEv K v q n ∧ Agree p q n L

theorem lcE_congr (p q : Nat → Bool) (n : Nat) : ∀ (L : List (Nat → R)) (a : Nat → R),
    Agree K p q n L → lcE K p n L a = lcE K q n L a
  | [], _, _ => rfl
  | v :: L, a, h => by
    show K.add (K.mul (a 0) (linEv K v p n)) (lcE K p n L (fun i => a (i + 1))) =
      K.add (K.mul (a 0) (linEv K v q n)) (lcE K q n L (fun i => a (i + 1)))
    rw [h.1, lcE_congr p q n L (fun i => a (i + 1)) h.2]

/-- **Spanned forms agree where the spanning forms agree.** -/
theorem span_agree (N : Nat) (B : List (Nat → R)) (u : Nat → R) (hu : InSp K N B u) (p q : Nat → Bool)
    (h : Agree K p q N B) : linEv K u p N = linEv K u q N :=
  match forced K N B u hu with
  | ⟨a, ha⟩ => by rw [ha p, ha q]; exact lcE_congr K p q N B a h

end LibAccSpanAgree
#print axioms LibAccSpanAgree.Agree
#print axioms LibAccSpanAgree.lcE_congr
#print axioms LibAccSpanAgree.span_agree
