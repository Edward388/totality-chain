/-
  lib/acc/AccMcspNech.lean — T46 shared library, P vs NP cell 5' (S5, GoodW, item (b) exact MCSP; work/PNP_MAG.md 15:20):
  the Nechiporuk measure of exact MCSP is small. Fix a block of inputs (inB on n-bit inputs) and an outside table z; the
  table seen is mix y z (block from y, rest from z). The description of z is the first formula of formsB n s whose table
  agrees with z outside the block (or none) — at most |formsB n s| + 1 values. Equal descriptions give equal subfunctions
  (mcsp_desc_det): with the same formula, z1 and z2 agree outside the block; with none, the subfunction is constantly
  false (desc_none). So on every block MCSP[s] has at most |formsB n s| + 1 subfunctions, and summed over a partition
  into blocks the Nechiporuk measure is at most N·log₂(|formsB n s| + 1) = N·O(s log s) = N^{1+1/c+o(1)} for s = 2^{n/c} —
  below the magnification threshold N^{1+ε}, ε ≥ (2+2k)/c (AccMagGapWindow): Nechiporuk counting cannot prove GoodW for
  exact MCSP either.
    mixT, outAgree, descM, agree_congr, mcsp_congr, desc_none, mcsp_desc_det
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMcspSearch

namespace LibAccMcspNech
open LibAccMcsp LibAccMcspSearch

variable (inB : List Bool → Bool)

def mixT (y z : List Bool → Bool) : List Bool → Bool := fun a => match inB a with
  | true => y a
  | false => z a

/-- f agrees with z outside the block (on n-bit inputs). -/
def outAgree (n : Nat) (z : List Bool → Bool) (f : BF) : Bool :=
  allL (fun a => match inB a with | true => true | false => eqB (evB a f) (z a)) (bitsL n)

def descM (n s : Nat) (z : List Bool → Bool) : Option BF := findB (outAgree inB n z) (formsB n s)

theorem all_congr {A : Type} (p q : A → Bool) : ∀ l : List A, (∀ a, Mem a l → p a = q a) → allL p l = allL q l
  | [], _ => rfl
  | a :: l, h => by
    show (p a && allL p l) = (q a && allL q l)
    rw [h a (Or.inl rfl), all_congr p q l (fun b hb => h b (Or.inr hb))]

theorem any_congr {A : Type} (p q : A → Bool) : ∀ l : List A, (∀ a, Mem a l → p a = q a) → anyL p l = anyL q l
  | [], _ => rfl
  | a :: l, h => by
    show (p a || anyL p l) = (q a || anyL q l)
    rw [h a (Or.inl rfl), any_congr p q l (fun b hb => h b (Or.inr hb))]

/-- MCSP reads the table only on n-bit inputs. -/
theorem mcsp_congr (n s : Nat) (T1 T2 : List Bool → Bool) (h : ∀ a, Mem a (bitsL n) → T1 a = T2 a) :
    mcspB n s T1 = mcspB n s T2 :=
  any_congr _ _ _ (fun f _ => all_congr _ _ _ (fun a ha => by rw [h a ha]))

theorem out_of_agree (n : Nat) (y z : List Bool → Bool) (f : BF) (h : agreeB n (mixT inB y z) f = true) :
    outAgree inB n z f = true :=
  all_of _ _ (fun a ha => by
    have e : eqB (evB a f) (mixT inB y z a) = true := all_true _ _ h a ha
    show (match inB a with | true => true | false => eqB (evB a f) (z a)) = true
    have e' : eqB (evB a f) (match inB a with | true => y a | false => z a) = true := e
    cases hb : inB a with
    | true => rfl
    | false => rw [hb] at e'; exact e')

/-- **No outside-agreeing formula: the subfunction is constantly false.** -/
theorem desc_none (n s : Nat) (z : List Bool → Bool) (h : descM inB n s z = none) (y : List Bool → Bool) :
    mcspB n s (mixT inB y z) = false := by
  cases hm : mcspB n s (mixT inB y z) with
  | false => rfl
  | true =>
    have hm' : anyL (agreeB n (mixT inB y z)) (formsB n s) = true := hm
    match any_true _ _ hm' with
    | ⟨f, hf, ha⟩ =>
      have h1 := find_none _ _ h f hf
      rw [out_of_agree inB n y z f ha] at h1; exact nomatch h1

theorem out_eq (n : Nat) (z : List Bool → Bool) (f : BF) (h : outAgree inB n z f = true) :
    ∀ a, Mem a (bitsL n) → inB a = false → z a = evB a f := fun a ha hb => by
  have e : (match inB a with | true => true | false => eqB (evB a f) (z a)) = true := all_true _ _ h a ha
  rw [hb] at e; exact (eqB_iff _ _ e).symm

/-- **Equal descriptions give equal subfunctions of exact MCSP on the block.** -/
theorem mcsp_desc_det (n s : Nat) (z1 z2 : List Bool → Bool) (h : descM inB n s z1 = descM inB n s z2)
    (y : List Bool → Bool) : mcspB n s (mixT inB y z1) = mcspB n s (mixT inB y z2) := by
  cases hd : descM inB n s z1 with
  | none =>
    rw [hd] at h
    rw [desc_none inB n s z1 hd y, desc_none inB n s z2 h.symm y]
  | some f =>
    rw [hd] at h
    have o1 := out_eq inB n z1 f (find_some _ _ f hd).2
    have o2 := out_eq inB n z2 f (find_some _ _ f h.symm).2
    apply mcsp_congr
    intro a ha
    show (match inB a with | true => y a | false => z1 a) = (match inB a with | true => y a | false => z2 a)
    cases hb : inB a with
    | true => rfl
    | false => rw [o1 a ha hb, o2 a ha hb]

/-- the description takes at most |formsB n s| + 1 values: none, or a member of formsB n s. -/
theorem desc_range (n s : Nat) (z : List Bool → Bool) : descM inB n s z = none ∨
    ∃ f, descM inB n s z = some f ∧ Mem f (formsB n s) := by
  cases hd : descM inB n s z with
  | none => exact Or.inl rfl
  | some f => exact Or.inr ⟨f, rfl, (find_some _ _ f hd).1⟩

end LibAccMcspNech

#print axioms LibAccMcspNech.all_congr
#print axioms LibAccMcspNech.any_congr
#print axioms LibAccMcspNech.mcsp_congr
#print axioms LibAccMcspNech.out_of_agree
#print axioms LibAccMcspNech.desc_none
#print axioms LibAccMcspNech.out_eq
#print axioms LibAccMcspNech.mcsp_desc_det
#print axioms LibAccMcspNech.desc_range
