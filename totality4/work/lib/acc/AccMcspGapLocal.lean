/-
  lib/acc/AccMcspGapLocal.lean — T46 shared library, P vs NP cell 5' (S5, GoodW route g1 in work/PNP_MAG.md): a local upper
  bound for gap-MCSP by counting. A fixed family Y_1 … Y_m of k-point sets works for every truth table in a given list Ts
  (the "far" no-instances): each T in Ts is refuted by some Y_j (gap_local), while a yes-instance is refuted by none
  (yes_not_refuted). So on yes-instances and on Ts, gap-MCSP[s](T) = AND_j [T restricted to Y_j is consistent with some
  formula of size ≤ s] — m oracle gates, each reading k truth-table bits. The counting condition is
  Σ_{T ∈ Ts} (Σ_f agree(T, f)^k)^m < (N^k)^m; with |Ts| ≤ 2^N and every f at distance ≥ δN from every T ∈ Ts it holds for
  k ≈ ln(2|forms|)/δ and m ≈ N/k·O(1): a local oracle formula of size m ≈ N and fan-in k = O(s log s/δ) — so for gap-MCSP the
  locality barrier applies with these parameters (mcsp_tech_blocked) and GoodW for gap-MCSP needs a non-localizing technique.
    sampler          avg_good over families: Σ_g cnt(bad g)^m < |C|^m ⇒ a family of m candidates meets every g
    pow_le           monotonicity of x^m (by induction)
    nonref_le        #k-tuples failing to refute T ≤ Σ_f agree(T, f)^k  (union bound)
    gap_local, yes_not_refuted
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMcspSmallAnti

namespace LibAccMcspGapLocal
open LibAccMcsp LibAccMcspSearch LibAccMcspAnti LibAccMcspSmallAnti

theorem all_false_any {A : Type} (p : A → Bool) : ∀ l : List A, allL (fun a => !p a) l = false → ∃ a, Mem a l ∧ p a = true
  | [], h => nomatch h
  | a :: l, h => by
    cases hp : p a with
    | true => exact ⟨a, Or.inl rfl, hp⟩
    | false =>
      have h' : ((!p a) && allL (fun a => !p a) l) = false := h
      rw [hp] at h'
      match all_false_any p l h' with
      | ⟨b, hb, hb'⟩ => exact ⟨b, Or.inr hb, hb'⟩

/-- **Sampler**: a family of m candidates meeting every obstacle. -/
theorem sampler {A G : Type} (good : G → A → Bool) (gs : List G) (C : List A) (m : Nat)
    (h : sumG (fun g => cntL (fun a => !good g a) C ^ m) gs < lenX C ^ m) :
    ∃ fam, Mem fam (tup C m) ∧ ∀ g, Mem g gs → ∃ a, Mem a fam ∧ good g a = true := by
  have h' : sumG (fun g => cntL (allT (fun a => !good g a)) (tup C m)) gs < lenX (tup C m) := by
    rw [len_tup]
    have e : ∀ hs : List G, sumG (fun g => cntL (allT (fun a => !good g a)) (tup C m)) hs
        = sumG (fun g => cntL (fun a => !good g a) C ^ m) hs := by
      intro hs; induction hs with
      | nil => rfl
      | cons g hs ih =>
        show cntL (allT (fun a => !good g a)) (tup C m) + _ = cntL (fun a => !good g a) C ^ m + _
        rw [ih, cnt_tup]
    rw [e]; exact h
  match avg_good (fun g fam => allT (fun a => !good g a) fam) gs (tup C m) h' with
  | ⟨fam, hf, hg⟩ => exact ⟨fam, hf, fun g hm => all_false_any (good g) fam (hg g hm)⟩

theorem pow_le {x y : Nat} (h : x ≤ y) : ∀ m, x ^ m ≤ y ^ m
  | 0 => Nat.le_refl 1
  | m + 1 => Nat.mul_le_mul (pow_le h m) h

theorem sum_le {G : Type} (u w : G → Nat) (hw : ∀ g, u g ≤ w g) : ∀ gs : List G, sumG u gs ≤ sumG w gs
  | [] => Nat.le_refl 0
  | g :: gs => Nat.add_le_add (hw g) (sum_le u w hw gs)

/-- refuting T with Y means refuting every formula: the negation is "some formula is not refuted". -/
theorem not_anti (n s : Nat) (T : List Bool → Bool) (Y : List (List Bool)) :
    (!antiB n s T Y) = anyBad (fun f Y => allT (agreeP T f) Y) (formsB n s) Y := by
  show (!allL (refutes T Y) (formsB n s)) = anyL (fun f => allT (agreeP T f) Y) (formsB n s)
  have e : ∀ f, refutes T Y f = !allT (agreeP T f) Y := by
    intro f
    show anyL (neqP T f) Y = !allL (agreeP T f) Y
    induction Y with
    | nil => rfl
    | cons a Y ih =>
      show (neqP T f a || anyL (neqP T f) Y) = !(agreeP T f a && allL (agreeP T f) Y)
      rw [ih]; show (neqP T f a || !allL (agreeP T f) Y) = !((!neqP T f a) && allL (agreeP T f) Y)
      cases neqP T f a <;> cases allL (agreeP T f) Y <;> rfl
  induction formsB n s with
  | nil => rfl
  | cons f fs ih =>
    show (!(refutes T Y f && allL (refutes T Y) fs)) = (allT (agreeP T f) Y || anyL (fun f => allT (agreeP T f) Y) fs)
    rw [← ih, e]; cases allT (agreeP T f) Y <;> cases allL (refutes T Y) fs <;> rfl

/-- **Union bound**: the k-tuples failing to refute T number at most Σ_f agree(T, f)^k. -/
theorem nonref_le (n s k : Nat) (T : List Bool → Bool) :
    cntL (fun Y => !antiB n s T Y) (tup (bitsL n) k) ≤ sumG (fun f => cntL (agreeP T f) (bitsL n) ^ k) (formsB n s) := by
  have e : ∀ l : List (List (List Bool)), cntL (fun Y => !antiB n s T Y) l
      = cntL (anyBad (fun f Y => allT (agreeP T f) Y) (formsB n s)) l := by
    intro l; induction l with
    | nil => rfl
    | cons Y l ih =>
      show cntL _ l + (if (!antiB n s T Y) = true then 1 else 0) = _ + _
      rw [ih, not_anti]
  rw [e]
  refine Nat.le_trans (cnt_any _ _ _) (Nat.le_of_eq ?_)
  induction formsB n s with
  | nil => rfl
  | cons f fs ih =>
    show cntL (allT (agreeP T f)) (tup (bitsL n) k) + _ = cntL (agreeP T f) (bitsL n) ^ k + _
    rw [ih, cnt_tup]

/-- **Gap-MCSP local upper bound by counting**: one family of m k-point sets refutes every table of Ts. -/
theorem gap_local (n s k m : Nat) (Ts : List (List Bool → Bool))
    (h : sumG (fun T => sumG (fun f => cntL (agreeP T f) (bitsL n) ^ k) (formsB n s) ^ m) Ts
      < (lenX (bitsL n) ^ k) ^ m) :
    ∃ fam, Mem fam (tup (tup (bitsL n) k) m) ∧ ∀ T, Mem T Ts → ∃ Y, Mem Y fam ∧ antiB n s T Y = true := by
  have h' : sumG (fun T => cntL (fun Y => !antiB n s T Y) (tup (bitsL n) k) ^ m) Ts < lenX (tup (bitsL n) k) ^ m := by
    rw [len_tup]
    exact Nat.lt_of_le_of_lt (sum_le _ _ (fun T => pow_le (nonref_le n s k T) m) Ts) h
  exact sampler (fun T Y => antiB n s T Y) Ts (tup (bitsL n) k) m h'

/-- **A yes-instance is refuted by no point set of n-bit inputs.** -/
theorem yes_not_refuted (n s : Nat) (T : List Bool → Bool) (h : mcspB n s T = true) (Y : List (List Bool))
    (hY : ∀ a, Mem a Y → Mem a (bitsL n)) : antiB n s T Y = false := by
  cases ha : antiB n s T Y with
  | false => rfl
  | true => rw [anti_sound n s T Y hY ha] at h; exact nomatch h

end LibAccMcspGapLocal

#print axioms LibAccMcspGapLocal.all_false_any
#print axioms LibAccMcspGapLocal.sampler
#print axioms LibAccMcspGapLocal.pow_le
#print axioms LibAccMcspGapLocal.sum_le
#print axioms LibAccMcspGapLocal.not_anti
#print axioms LibAccMcspGapLocal.nonref_le
#print axioms LibAccMcspGapLocal.gap_local
#print axioms LibAccMcspGapLocal.yes_not_refuted
