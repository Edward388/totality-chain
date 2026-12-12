/-
  T106 (b), slice N4d(i). found/NFNear — in the classical point, over a
  parameter value with ℕ ↪ μ: there are at most μ near-litters.  A
  near-litter N is coded by its litter N° and the small set N Δ L_{N°};
  equal codes give pointwise equivalent near-litters.  (A counting
  ingredient of |TSet α| ≤ μ.)

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFAlt
import found.NFCode

namespace Found

namespace NFN

open CP WO Card NFP NFPO NFB NFS NFL NFA NFC NFD

variable (K : Classical') {P : ParamsO} {e : Nat → P.μ} (he : Inj e)

/-- the symmetric difference with the associated litter, as a small set -/
def diffSet (N : NLit P) : SSet P (Atom P) where
  S a := (N.val a ∧ ¬ litter P (litterOf K N) a) ∨ (litter P (litterOf K N) a ∧ ¬ N.val a)
  small := litterOf_spec K N

def nlCode (N : NLit P) : P.μ := pair K P he (litterOf K N, codeA K P he (diffSet K N))

include K in
/-- recover a set from a litter and the symmetric difference -/
theorem recover (S S' Lt : Atom P → Prop)
    (hd : ∀ a, ((S a ∧ ¬ Lt a) ∨ (Lt a ∧ ¬ S a)) ↔ ((S' a ∧ ¬ Lt a) ∨ (Lt a ∧ ¬ S' a))) (a : Atom P) :
    S a ↔ S' a := by
  have h := hd a
  constructor
  · intro hs
    refine (K.lem (Lt a)).elim (fun hl => dne K _ (fun hn => ?_)) (fun hl => ?_)
    · exact (h.2 (Or.inr ⟨hl, hn⟩)).elim (fun x => x.2 hl) (fun x => x.2 hs)
    · exact (h.1 (Or.inl ⟨hs, hl⟩)).elim (fun x => x.1) (fun x => (hl x.1).elim)
  · intro hs
    refine (K.lem (Lt a)).elim (fun hl => dne K _ (fun hn => ?_)) (fun hl => ?_)
    · exact (h.1 (Or.inr ⟨hl, hn⟩)).elim (fun x => x.2 hl) (fun x => x.2 hs)
    · exact (h.2 (Or.inl ⟨hs, hl⟩)).elim (fun x => x.1) (fun x => (hl x.1).elim)

/-- near-litters inject into μ, up to pointwise equivalence -/
theorem nlCode_inj (N N' : NLit P) (h : nlCode K he N = nlCode K he N') : ∀ a, N.val a ↔ N'.val a := by
  have hp := pair_inj K P he _ _ h
  have h1' := congrArg Prod.fst hp
  have h2' := congrArg Prod.snd hp
  have hl : litterOf K N = litterOf K N' := h1'
  have hd := codeA_inj K P he _ _ h2'
  refine recover K N.val N'.val (litter P (litterOf K N)) (fun a => ?_)
  have this : (N.val a ∧ ¬ litter P (litterOf K N) a ∨ litter P (litterOf K N) a ∧ ¬ N.val a) ↔
      (N'.val a ∧ ¬ litter P (litterOf K N') a ∨ litter P (litterOf K N') a ∧ ¬ N'.val a) := hd a
  rw [← hl] at this
  exact this

end NFN

end Found

#print axioms Found.NFN.recover
#print axioms Found.NFN.nlCode_inj
