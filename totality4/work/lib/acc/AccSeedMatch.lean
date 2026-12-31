/-
  lib/acc/AccSeedMatch.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B2): at a good seed the
  Razborov–Smolensky polynomials take the exact gate values. The bad-seed indicators orBad, andBad are 1 exactly when
  the polynomial's residue is wrong; each is rare in the AccUnion.AllRare sense on every input, and where the
  indicator is 0 the residue of orRS / andRS is the OR / AND of the inputs.
    orBad, andBad          bad-seed indicators of one gate at one input
    or_good, and_good      indicator 0  ⇒  bmod p (polynomial at the 0/1 point) = bInt (gate value)
    orBad_rare, andBad_rare  p^t · #{bad tuples} ≤ p^(|ys| t) on every input
    anyI_zero              anyI (B :: Bs) s = 0  ⇒  B s = 0 ∧ anyI Bs s = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRSFail
import lib.acc.AccGoodSeed

namespace LibAccSeedMatch
open LibMod LibInt LibZp LibAccMultilin LibAccBMod LibAccEvalI LibAccGateI LibAccRSCount LibAccRSRounds LibAccOrRS
  LibAccAndRS LibAccUnion LibAccRSFail

theorem ib_zero : ∀ {c : Bool}, ib c = 0 → c = false
  | false, _ => rfl
  | true, h => nomatch h

/-- the OR polynomial is wrong at this seed (only possible when some input is true). -/
def orBad (p : Nat) (x : List Bool) (s : List (List Nat)) : Nat := ib (anyT x && !anyR p x s)

/-- the AND polynomial is wrong at this seed (only possible when some input is false). -/
def andBad (p : Nat) (b : Nat → Bool) (ys : List Nat) (s : List (List Nat)) : Nat :=
  ib (!andT (lB b ys) && !anyR p (lB (nb b) ys) s)

theorem or_ok {p : Nat} (hp : 0 < p) (x : List Bool) (s : List (List Nat)) (h : orBad p x s = 0) :
    anyR p x s = anyT x := by
  have h1 := ib_zero h
  revert h1
  cases hx : anyT x with
  | false => intro _; exact anyR_zero hp x hx s
  | true => cases anyR p x s with
    | false => intro h2; exact nomatch h2
    | true => intro _; rfl

theorem andT_nb (b : Nat → Bool) (ys : List Nat) (h : andT (lB b ys) = true) : anyT (lB (nb b) ys) = false := by
  rw [anyT_nb, h]; rfl

section
variable {k : Nat} (hk : 1 ≤ k) (hp : Prime1 k)

include hk hp in
/-- **OR polynomial at a good seed.** -/
theorem or_good (ys : List Nat) (s : List (List Nat)) (b : Nat → Bool) (h : orBad (k + 1) (lB b ys) s = 0) :
    bmod (k + 1) (evalI (orRS k ys s) (vB b)) = bInt (anyT (lB b ys)) := by
  rw [orRS_val hk hp, or_ok (Nat.succ_pos k) _ s h]

include hk hp in
/-- **AND polynomial at a good seed.** -/
theorem and_good (ys : List Nat) (s : List (List Nat)) (b : Nat → Bool) (h : andBad (k + 1) b ys s = 0) :
    bmod (k + 1) (evalI (andRS k ys s) (vB b)) = bInt (andT (lB b ys)) := by
  rw [andRS_val hk hp]
  have h1 := ib_zero h
  revert h1
  cases ha : andT (lB b ys) with
  | true => intro _; rw [anyR_zero (Nat.succ_pos k) _ (andT_nb b ys ha) s]; rfl
  | false => cases anyR (k + 1) (lB (nb b) ys) s with
    | false => intro h2; exact nomatch h2
    | true => intro _; rfl

end

theorem zero_rare (p n t : Nat) : p ^ t * cntT p n t (fun _ => 0) ≤ p ^ (n * t) := by
  rw [cntT_zero, Nat.mul_zero]; exact Nat.zero_le _

theorem orBad_rare {p : Nat} (hp : 0 < p) (x : List Bool) (t : Nat) :
    p ^ t * cntT p x.length t (orBad p x) ≤ p ^ (x.length * t) := by
  cases hx : anyT x with
  | false =>
    rw [cntT_congr p x.length t (Q := fun _ => 0) (fun s => by show ib (anyT x && _) = 0; rw [hx]; rfl)]
    exact zero_rare p _ t
  | true =>
    rw [cntT_congr p x.length t (Q := fun s => ib (!anyR p x s)) (fun s => by show ib (anyT x && _) = _; rw [hx]; rfl)]
    exact or_rare hp x hx t

theorem andBad_rare {p : Nat} (hp : 0 < p) (b : Nat → Bool) (ys : List Nat) (t : Nat) :
    p ^ t * cntT p ys.length t (andBad p b ys) ≤ p ^ (ys.length * t) := by
  cases ha : andT (lB b ys) with
  | true =>
    rw [cntT_congr p ys.length t (Q := fun _ => 0) (fun s => by show ib (!andT (lB b ys) && _) = 0; rw [ha]; rfl)]
    exact zero_rare p _ t
  | false =>
    rw [cntT_congr p ys.length t (Q := fun s => ib (!anyR p (lB (nb b) ys) s))
      (fun s => by show ib (!andT (lB b ys) && _) = _; rw [ha]; rfl)]
    exact and_rare hp b ys ha t

theorem anyI_zero {α : Type} (B : α → Nat) (Bs : List (α → Nat)) (s : α) (h : anyI (B :: Bs) s = 0) :
    B s = 0 ∧ anyI Bs s = 0 := by
  revert h
  show (match B s with | 0 => anyI Bs s | _ + 1 => 1) = 0 → B s = 0 ∧ anyI Bs s = 0
  cases B s with
  | zero => intro h; exact ⟨rfl, h⟩
  | succ _ => intro h; exact nomatch h

end LibAccSeedMatch

#print axioms LibAccSeedMatch.ib_zero
#print axioms LibAccSeedMatch.or_ok
#print axioms LibAccSeedMatch.or_good
#print axioms LibAccSeedMatch.and_good
#print axioms LibAccSeedMatch.orBad_rare
#print axioms LibAccSeedMatch.andBad_rare
#print axioms LibAccSeedMatch.anyI_zero

#print axioms LibAccSeedMatch.andT_nb
#print axioms LibAccSeedMatch.zero_rare
