/-
  lib/acc/AccSumSeeds.lean — T46 shared library, P vs NP cell 5' (round 34, step (c) of the conversion Conv in
  AccNofGoal): summing the per-seed polynomials of Beigel–Tarui into one. If every seed polynomial P reads its seed's
  bit modulo M (md M (valN x P) = [bit]), and there are fewer seeds than M, then the concatenated polynomial read
  modulo M is exactly the number of good seeds, so a majority over seeds is a function of one term count.
    catP, valN_cat     concatenation of polynomials adds their values
    cntG               the number of seeds whose bit is true
    sum_seeds          md M (valN x (catP Ps)) = cntG x Ps        (all seeds read their bit mod M, length Ps < M)
    maj_of_seeds       F x = maj (cntG x Ps)  ⇒  F x = maj (md M (cntT x (expand (catP Ps))))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccConvExpand

namespace LibAccSumSeeds
open LibAccMagNof LibAccConvExpand LibMod

def catP : List (List (Nat × List Nat)) → List (Nat × List Nat)
  | [] => []
  | P :: Ps => P ++ catP Ps

def sumV (x : Nat → Bool) : List (List (Nat × List Nat)) → Nat
  | [] => 0
  | P :: Ps => valN x P + sumV x Ps

theorem valN_app (x : Nat → Bool) : ∀ A B : List (Nat × List Nat), valN x (A ++ B) = valN x A + valN x B
  | [], B => (Nat.zero_add _).symm
  | (a, T) :: A, B => by
    show valN x (A ++ B) + a * cond (evT x T) 1 0 = (valN x A + a * cond (evT x T) 1 0) + valN x B
    rw [valN_app x A B]
    generalize valN x A = p; generalize valN x B = q; generalize a * cond (evT x T) 1 0 = r
    lib_nat

theorem valN_cat (x : Nat → Bool) : ∀ Ps, valN x (catP Ps) = sumV x Ps
  | [] => rfl
  | P :: Ps => by show valN x (P ++ catP Ps) = valN x P + sumV x Ps; rw [valN_app, valN_cat x Ps]

def cntG (bit : List (Nat × List Nat) → (Nat → Bool) → Bool) (x : Nat → Bool) : List (List (Nat × List Nat)) → Nat
  | [] => 0
  | P :: Ps => cond (bit P x) 1 0 + cntG bit x Ps

def AllRead (M : Nat) (bit : List (Nat × List Nat) → (Nat → Bool) → Bool) (x : Nat → Bool) :
    List (List (Nat × List Nat)) → Prop
  | [] => True
  | P :: Ps => md M (valN x P) = cond (bit P x) 1 0 ∧ AllRead M bit x Ps

theorem cntG_le (bit : List (Nat × List Nat) → (Nat → Bool) → Bool) (x : Nat → Bool) :
    ∀ Ps, cntG bit x Ps ≤ Ps.length
  | [] => Nat.le_refl 0
  | P :: Ps => by
    show cond (bit P x) 1 0 + cntG bit x Ps ≤ Ps.length + 1
    rw [Nat.add_comm]
    exact Nat.add_le_add (cntG_le bit x Ps) (by cases bit P x <;> decide)

theorem sum_md (M : Nat) (hM : 0 < M) (bit : List (Nat × List Nat) → (Nat → Bool) → Bool) (x : Nat → Bool) :
    ∀ Ps, AllRead M bit x Ps → md M (sumV x Ps) = md M (cntG bit x Ps)
  | [], _ => rfl
  | P :: Ps, h => by
    show md M (valN x P + sumV x Ps) = md M (cond (bit P x) 1 0 + cntG bit x Ps)
    rw [md_add hM, sum_md M hM bit x Ps h.2, h.1, md_add_r hM]

/-- **Summing seeds.** -/
theorem sum_seeds (M : Nat) (hM : 0 < M) (bit : List (Nat × List Nat) → (Nat → Bool) → Bool) (x : Nat → Bool)
    (Ps : List (List (Nat × List Nat))) (hr : AllRead M bit x Ps) (hl : Ps.length < M) :
    md M (valN x (catP Ps)) = cntG bit x Ps := by
  rw [valN_cat, sum_md M hM bit x Ps hr]
  exact md_of_lt hM (Nat.lt_of_le_of_lt (cntG_le bit x Ps) hl)

/-- **A majority over seeds is read from one term count.** -/
theorem maj_of_seeds (M : Nat) (hM : 0 < M) (bit : List (Nat × List Nat) → (Nat → Bool) → Bool)
    (Ps : List (List (Nat × List Nat))) (hl : Ps.length < M) (F : (Nat → Bool) → Bool) (maj : Nat → Bool)
    (hr : ∀ x, AllRead M bit x Ps) (hF : ∀ x, F x = maj (cntG bit x Ps)) :
    ∀ x, F x = maj (md M (cntT x (expand (catP Ps)))) :=
  fun x => by rw [cnt_expand, sum_seeds M hM bit x Ps (hr x) hl]; exact hF x

end LibAccSumSeeds

#print axioms LibAccSumSeeds.valN_app
#print axioms LibAccSumSeeds.valN_cat
#print axioms LibAccSumSeeds.cntG_le
#print axioms LibAccSumSeeds.sum_md
#print axioms LibAccSumSeeds.sum_seeds
#print axioms LibAccSumSeeds.maj_of_seeds
