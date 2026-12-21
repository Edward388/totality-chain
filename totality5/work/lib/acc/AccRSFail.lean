/-
  lib/acc/AccRSFail.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B2): the failure counts of the
  probabilistic OR and AND polynomials in the form the union bound (AccUnion) takes. A seed tuple is bad for a gate at an
  input when the polynomial's residue differs from the gate value: for OR on an input with a true entry this is
  !anyR (every round 0), for AND on an input with a false entry it is the same on the negated input.
    cntT_congr     pointwise equal indicators have equal counts
    or_fail        anyT x = true    ⇒  p^t · #{as : !anyR p x as} = p^(|x| t)
    andT, anyT_nb  some entry false ⇔ the negated list has a true entry
    and_fail       andT (lB b ys) = false  ⇒  p^t · #{as : AND polynomial says 1} = p^(|ys| t)
    or_rare, and_rare   the same as the ≤ bound of AccUnion.AllRare
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAndRS

namespace LibAccRSFail
open LibMod LibAccMultilin LibAccGateI LibAccRSCount LibAccRSRounds LibAccOrRS LibAccAndRS

theorem cntT_congr (p n : Nat) : ∀ t {P Q : List (List Nat) → Nat}, (∀ a, P a = Q a) → cntT p n t P = cntT p n t Q
  | 0, _, _, h => h []
  | t + 1, _, _, h => cntV_congr p n _ _ (fun a => cntT_congr p n t (fun as => h (a :: as)))

/-- **Bad seeds of the OR polynomial.** -/
theorem or_fail {p : Nat} (hp : 0 < p) (x : List Bool) (h : anyT x = true) (t : Nat) :
    p ^ t * cntT p x.length t (fun as => ib (!anyR p x as)) = p ^ (x.length * t) := by
  rw [← cntT_congr p x.length t (allZ_anyR p x)]
  exact rounds_fail hp x h t

/-- every entry true. -/
def andT : List Bool → Bool
  | [] => true
  | b :: bs => (b && andT bs)

theorem anyT_nb (b : Nat → Bool) : ∀ ys : List Nat, anyT (lB (nb b) ys) = !andT (lB b ys)
  | [] => rfl
  | y :: ys => by
    show (!b y || anyT (lB (nb b) ys)) = !(b y && andT (lB b ys))
    rw [anyT_nb b ys]; cases b y <;> rfl

theorem len_lB (b : Nat → Bool) : ∀ ys : List Nat, (lB b ys).length = ys.length
  | [] => rfl
  | _ :: ys => by show (lB b ys).length + 1 = ys.length + 1; rw [len_lB b ys]

/-- **Bad seeds of the AND polynomial.** -/
theorem and_fail {p : Nat} (hp : 0 < p) (b : Nat → Bool) (ys : List Nat) (h : andT (lB b ys) = false) (t : Nat) :
    p ^ t * cntT p ys.length t (fun as => ib (!anyR p (lB (nb b) ys) as)) = p ^ (ys.length * t) := by
  have hx : anyT (lB (nb b) ys) = true := by rw [anyT_nb, h]; rfl
  have e := or_fail hp (lB (nb b) ys) hx t
  rw [len_lB] at e
  exact e

theorem or_rare {p : Nat} (hp : 0 < p) (x : List Bool) (h : anyT x = true) (t : Nat) :
    p ^ t * cntT p x.length t (fun as => ib (!anyR p x as)) ≤ p ^ (x.length * t) :=
  Nat.le_of_eq (or_fail hp x h t)

theorem and_rare {p : Nat} (hp : 0 < p) (b : Nat → Bool) (ys : List Nat) (h : andT (lB b ys) = false) (t : Nat) :
    p ^ t * cntT p ys.length t (fun as => ib (!anyR p (lB (nb b) ys) as)) ≤ p ^ (ys.length * t) :=
  Nat.le_of_eq (and_fail hp b ys h t)

end LibAccRSFail

#print axioms LibAccRSFail.cntT_congr
#print axioms LibAccRSFail.or_fail
#print axioms LibAccRSFail.anyT_nb
#print axioms LibAccRSFail.len_lB
#print axioms LibAccRSFail.and_fail
#print axioms LibAccRSFail.or_rare
#print axioms LibAccRSFail.and_rare
