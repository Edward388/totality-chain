/-
  lang/KronDivs — the positive divisors of a natural number as a computed list (first tool of Kronecker's
  factorisation over ℤ, TowerExists step T4, number-field route: a monic integer factor g of f has g(i) | f(i), so
  its values at the nodes range over finite divisor lists).
    isZ0, consIf            Bool helpers (non-overlapping patterns)
    divsTo n k              the d ∈ {1, …, k} with d | n (remainder test FTAChain.rem)
    dv_of_rem, rem_of_dv    d | n ⇔ rem d n = 0 (d ≥ 1)
    mem_divs                d | n, 1 ≤ d ≤ k ⇒ d ∈ divsTo n k        (completeness)
    divs_sound              d ∈ divsTo n k ⇒ d | n and d ≥ 1          (soundness)
  Lean 4 core plus FTAChain; proofs by hand, no axioms.
-/
import FTAChain

namespace KronDivs

open FTAChain

/-- zero test on Nat. -/
def isZ0 : Nat → Bool
  | 0 => true
  | _ + 1 => false

/-- x :: l if b, else l. -/
def consIf (b : Bool) (x : Nat) (l : List Nat) : List Nat :=
  match b with
  | true => x :: l
  | false => l

/-- the divisors of n among 1, …, k. -/
def divsTo (n : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => consIf (isZ0 (rem (m + 1) n)) (m + 1) (divsTo n m)

theorem rem_of_dv (m n : Nat) (h : Dv (m + 1) n) : rem (m + 1) n = 0 :=
  match h with
  | ⟨e, he⟩ => (congrArg (rem (m + 1)) he).trans (rem_div m e 0 m (nzero_add (m + 1)))

theorem dv_of_rem (m n : Nat) (h : rem (m + 1) n = 0) : Dv (m + 1) n :=
  match rem_spec m n with
  | ⟨q, r, _, hn, _, hrem⟩ =>
    have hr : r = 0 := hrem.symm.trans h
    ⟨q, hn.trans (congrArg (fun t => q * (m + 1) + t) hr)⟩

theorem isZ0_of (n : Nat) (h : n = 0) : isZ0 n = true := by
  rw [h]; rfl

theorem eq_of_isZ0 : ∀ n : Nat, isZ0 n = true → n = 0
  | 0, _ => rfl
  | _ + 1, h => Bool.noConfusion h

theorem mem_consIf (b : Bool) (x y : Nat) (l : List Nat) (h : List.Mem y l) : List.Mem y (consIf b x l) :=
  match b with
  | true => List.Mem.tail x h
  | false => h

theorem mem_top (j n : Nat) (h : Dv (j + 1) n) : List.Mem (j + 1) (divsTo n (j + 1)) := by
  show List.Mem (j + 1) (consIf (isZ0 (rem (j + 1) n)) (j + 1) (divsTo n j))
  rw [isZ0_of _ (rem_of_dv j n h)]
  exact List.Mem.head _

/-- **completeness**: every divisor d = j + 1 ≤ k = j + 1 + t is listed. -/
theorem mem_divs (j n : Nat) (h : Dv (j + 1) n) : ∀ t, List.Mem (j + 1) (divsTo n (j + 1 + t))
  | 0 => mem_top j n h
  | t + 1 => mem_consIf _ _ _ _ (mem_divs j n h t)

theorem sound_cons (n m d : Nat) (b : Bool) (hb : b = isZ0 (rem (m + 1) n))
    (ih : List.Mem d (divsTo n m) → Dv d n ∧ 1 ≤ d)
    (h : List.Mem d (consIf b (m + 1) (divsTo n m))) : Dv d n ∧ 1 ≤ d :=
  match b, hb, h with
  | true, hb, h => by
    have hc : List.Mem d ((m + 1) :: divsTo n m) := h
    cases hc with
    | head => exact ⟨dv_of_rem m n (eq_of_isZ0 _ hb.symm), Nat.succ_le_succ (Nat.zero_le m)⟩
    | tail _ h' => exact ih h'
  | false, _, h => ih h

/-- **soundness**: listed numbers are positive divisors. -/
theorem divs_sound (n : Nat) : ∀ k d, List.Mem d (divsTo n k) → Dv d n ∧ 1 ≤ d
  | 0, _, h => nomatch h
  | m + 1, d, h => sound_cons n m d _ rfl (divs_sound n m d) h

end KronDivs

#print axioms KronDivs.rem_of_dv
#print axioms KronDivs.dv_of_rem
#print axioms KronDivs.isZ0_of
#print axioms KronDivs.eq_of_isZ0
#print axioms KronDivs.mem_consIf
#print axioms KronDivs.mem_top
#print axioms KronDivs.mem_divs
#print axioms KronDivs.sound_cons
#print axioms KronDivs.divs_sound
