/-
  lib/acc/AccDegDFail.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 193 (wall W34b closed for
  every degree): an AND of k MOD_6 gates of degree d cannot compute AND_n once n is large. Colour every set T by the
  base-6 code of its k coefficients a j T mod 6 (6^k colours); applying the d-uniform Ramsey theorem for each size
  t = d, …, 1 in turn (monoAll, bound G) gives an ascending M on which every size-t set has one colour; its first
  2^α·3^γ elements F (d < 2^α, 3^γ) have all degree-t coefficients equal mod 6, so every gate vanishes on F
  (gval_eq, gval_zero): a nonempty false set accepted by every gate (degd_fail). The bound is a tower in d and k.
    G, beta, subl_tk, gval_eq, monoAll, degd_fail
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDegDSym
import lib.acc.AccDeg2Ramsey

namespace LibAccDegDFail
open LibMod LibAccRamsey LibAccSubs LibAccRamseyD LibAccDegDSym LibAccDavBound LibAccDeg2Ramsey

def G (C : Nat) : Nat → Nat → Nat
  | 0, s => s
  | t + 1, s => RD C t (G C t s)

/-- the common residue of the degree-t coefficients on F (read off the first t-subset). -/
def beta (a : List Nat → Nat) (F : List Nat) (t : Nat) : Nat :=
  match subs t F with
  | [] => 0
  | T0 :: _ => md 6 (a T0)

theorem subl_tk : ∀ (n : Nat) (l : List Nat), SubL (tk n l) l
  | 0, l => sn l
  | _ + 1, [] => trivial
  | n + 1, _ :: l => Or.inl ⟨rfl, subl_tk n l⟩

theorem gval_eq (a : List Nat → Nat) (F : List Nat) (α γ D : Nat) (hF : F.length = 2 ^ α * 3 ^ γ)
    (heq : ∀ t T T', t ≤ D → T ∈ subs t F → T' ∈ subs t F → md 6 (a T) = md 6 (a T'))
    (h2 : D < 2 ^ α) (h3 : D < 3 ^ γ) : md 6 (gval a F D) = 0 := by
  refine gval_zero a F α γ D hF (beta a F) (fun t T ht hT => ?_) D (Nat.le_refl D) h2 h3
  show md 6 (a T) = (match subs t F with | [] => 0 | T0 :: _ => md 6 (a T0))
  revert hT
  match hs : subs t F with
  | [] => exact fun h => nomatch h
  | T0 :: rest => exact fun hT => heq t T T0 ht (by rw [hs]; exact hT) (by rw [hs]; exact List.Mem.head _)

/-- Ramsey for every size 1..d at once. -/
theorem monoAll (C : Nat) (hC : 0 < C) (col : List Nat → Nat) (hc : ∀ T, col T < C) :
    ∀ (d s : Nat) (L : List Nat), Asc L → G C d s ≤ L.length →
    ∃ M : List Nat, (∀ x, x ∈ M → x ∈ L) ∧ Asc M ∧ s ≤ M.length ∧
      ∀ t, 1 ≤ t → t ≤ d → ∀ T T', SubL T M → SubL T' M → T.length = t → T'.length = t → col T = col T'
  | 0, s, L, hA, hl => ⟨L, fun _ h => h, hA, hl, fun t h1 h2 => absurd (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_irrefl 0)⟩
  | d + 1, s, L, hA, hl => by
    obtain ⟨M1, c, hM1m, hM1A, hM1l, hM1c⟩ := ramseyD C hC d col hc (G C d s) L hA hl
    obtain ⟨M, hMm, hMA, hMl, hMc⟩ := monoAll C hC col hc d s M1 hM1A hM1l
    refine ⟨M, fun x hx => hM1m x (hMm x hx), hMA, hMl, fun t h1 h2 T T' hT hT' hl1 hl2 => ?_⟩
    match Nat.lt_or_ge t (d + 1) with
    | Or.inl hlt => exact hMc t h1 (Nat.le_of_lt_succ hlt) T T' hT hT' hl1 hl2
    | Or.inr hge =>
      have htd : t = d + 1 := Nat.le_antisymm h2 hge
      have sub : ∀ U, SubL U M → SubL U M1 := fun U hU =>
        subl_of_mem U M1 hM1A (asc_subl U M hMA hU) (fun u hu => hMm u (mem_of_subl u U M hU hu))
      rw [hM1c T (sub T hT) (hl1.trans htd), hM1c T' (sub T' hT') (hl2.trans htd)]

/-- **AND of k degree-d MOD_6 gates fails on AND_n for large n.** -/
theorem degd_fail (k d n α γ : Nat) (a : Nat → List Nat → Nat) (h2 : d < 2 ^ α) (h3 : d < 3 ^ γ)
    (hn : G (6 ^ k) d (2 ^ α * 3 ^ γ) ≤ n) :
    ∃ F : List Nat, F.length = 2 ^ α * 3 ^ γ ∧ (∀ v, v ∈ F → v < n) ∧ Asc F ∧
      ∀ j, j < k → md 6 (gval (a j) F d) = 0 := by
  have hC : 0 < 6 ^ k := LibAccMod6Kummer.pw_pos 6 (by decide) k
  let col : List Nat → Nat := fun T => code 6 (fun j => a j T) k
  have hc : ∀ T, col T < 6 ^ k := fun T => code_lt 6 (by decide) _ k
  have hL : G (6 ^ k) d (2 ^ α * 3 ^ γ) ≤ (up 0 n).length := by rw [len_up]; exact hn
  obtain ⟨M, hMm, hMA, hMl, hMc⟩ := monoAll (6 ^ k) hC col hc d (2 ^ α * 3 ^ γ) (up 0 n) (asc_up n 0) hL
  let F := tk (2 ^ α * 3 ^ γ) M
  have hFM : SubL F M := subl_tk _ M
  refine ⟨F, len_tk _ M hMl, fun v hv => ?_, asc_subl F M hMA hFM, fun j hj => ?_⟩
  · have := mem_up v n 0 (hMm v (mem_of_subl v F M hFM hv))
    exact Nat.lt_of_lt_of_le this.2 (Nat.le_of_eq (Nat.zero_add n))
  · refine gval_eq (a j) F α γ d (len_tk _ M hMl) (fun t T T' ht hT hT' => ?_) h2 h3
    have sT := subs_mem t F T hT
    have sT' := subs_mem t F T' hT'
    match t with
    | 0 =>
      rw [subs_zero] at hT hT'
      match T, hT, T', hT' with
      | _, List.Mem.head _, _, List.Mem.head _ => rfl
    | t + 1 =>
      have hcol := hMc (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) ht T T' (subl_trans T F M sT.2 hFM)
        (subl_trans T' F M sT'.2 hFM) sT.1 sT'.1
      exact code_inj 6 (by decide) (fun j => a j T) (fun j => a j T') k hcol j hj

end LibAccDegDFail

#print axioms LibAccDegDFail.subl_tk
#print axioms LibAccDegDFail.gval_eq
#print axioms LibAccDegDFail.monoAll
#print axioms LibAccDegDFail.degd_fail
