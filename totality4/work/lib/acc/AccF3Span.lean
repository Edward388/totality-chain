/-
  lib/acc/AccF3Span.lean — T46 shared library, P vs NP cell 5' (round 1264, ladder J2 part 1: spans mod 3).
  lc v b r a t: combination of v (b 0), ..., v (b (r-1)) with coefficients a. spanB decides by bounded search over
  base-3 codes whether w is such a combination mod 3; coef_spec gives the coefficients when it is, span_false rules
  out every coefficient choice when it is not. Indep and indep_le: at most m vectors of F_3^m are independent
  (AccDepModP.dep_modp). No choice: all witnesses come from finite searches.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOddCore
import lib.acc.AccSpanLe
import lib.acc.AccCode3
import lib.acc.AccBBR
namespace LibAccF3Span
open LibMod (md md_add md_mul_l md_mul_r md_lt)
open LibAccCoverB (sumN)
open LibAccOddCore (anyN anyN_true anyN_false)
open LibAccCode3 (dec enc dec_enc dec_lt enc_lt)
open LibAccDepModP (natS dep_modp)
open LibAccGramF2 (natS_rng)

theorem three_pos : 0 < 3 := Nat.zero_lt_succ 2

/-- Linear combination of the vectors v (b 0), ..., v (b (r-1)) with coefficients a, at coordinate t. -/
def lc (v : Nat → Nat → Nat) (b : Nat → Nat) (r : Nat) (a : Nat → Nat) (t : Nat) : Nat :=
  sumN (fun p => a p * v (b p) t) r

def allN (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allN f k && f k

theorem allN_true (f : Nat → Bool) : ∀ k : Nat, allN f k = true → ∀ j, j < k → f j = true
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, h, j, hj => by
    have h1 : allN f k = true := by
      cases ha : allN f k
      · rw [show allN f (k + 1) = (allN f k && f k) from rfl, ha] at h; exact Bool.noConfusion h
      · rfl
    have h2 : f k = true := by
      rw [show allN f (k + 1) = (allN f k && f k) from rfl, h1] at h; exact h
    cases Nat.lt_or_ge j k with
    | inl l => exact allN_true f k h1 j l
    | inr g => rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) g]; exact h2

theorem allN_of (f : Nat → Bool) : ∀ k : Nat, (∀ j, j < k → f j = true) → allN f k = true
  | 0, _ => rfl
  | k + 1, h => by
    show (allN f k && f k) = true
    rw [allN_of f k (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]; rfl

/-- The code e gives coefficients matching w on all m coordinates mod 3. -/
def matchB (v : Nat → Nat → Nat) (b : Nat → Nat) (r m : Nat) (w : Nat → Nat) (e : Nat) : Bool :=
  allN (fun t => Nat.beq (md 3 (lc v b r (dec e) t)) (md 3 (w t))) m

def spanB (v : Nat → Nat → Nat) (b : Nat → Nat) (r m : Nat) (w : Nat → Nat) : Bool :=
  anyN (matchB v b r m w) (3 ^ r)

/-- Coefficients of w found by bounded search. -/
def coef (v : Nat → Nat → Nat) (b : Nat → Nat) (r m : Nat) (w : Nat → Nat) : Nat → Nat :=
  dec (LibAccSpanLe.fnd (fun e => cond (matchB v b r m w e) 1 0) 1 (3 ^ r))

theorem md3_sum (f g : Nat → Nat) : ∀ n : Nat, (∀ i, i < n → md 3 (f i) = md 3 (g i)) →
    md 3 (sumN f n) = md 3 (sumN g n)
  | 0, _ => rfl
  | n + 1, h => by
    show md 3 (sumN f n + f n) = md 3 (sumN g n + g n)
    rw [md_add three_pos, md3_sum f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n),
      ← md_add three_pos]

theorem lc_congr (v : Nat → Nat → Nat) (b : Nat → Nat) (r : Nat) (a a' : Nat → Nat)
    (h : ∀ p, p < r → md 3 (a p) = md 3 (a' p)) (t : Nat) : md 3 (lc v b r a t) = md 3 (lc v b r a' t) :=
  md3_sum _ _ r (fun p hp => by rw [← md_mul_l three_pos, h p hp, md_mul_l three_pos])

theorem coef_spec (v : Nat → Nat → Nat) (b : Nat → Nat) (r m : Nat) (w : Nat → Nat) (h : spanB v b r m w = true) :
    ∀ t, t < m → md 3 (lc v b r (coef v b r m w) t) = md 3 (w t) := by
  obtain ⟨e, he, hm⟩ := anyN_true _ _ h
  have hs := (LibAccSpanLe.fnd_spec (fun e => cond (matchB v b r m w e) 1 0) 1 (3 ^ r)
    ⟨e, he, by show cond (matchB v b r m w e) 1 0 = 1; rw [hm]; rfl⟩).2
  have hm2 : matchB v b r m w (LibAccSpanLe.fnd (fun e => cond (matchB v b r m w e) 1 0) 1 (3 ^ r)) = true := by
    cases hc : matchB v b r m w (LibAccSpanLe.fnd (fun e => cond (matchB v b r m w e) 1 0) 1 (3 ^ r))
    · rw [hc] at hs
      exact Nat.noConfusion hs
    · rfl
  exact fun t ht => LibMod.beq_true (allN_true _ m hm2 t ht)

theorem coef_lt (v : Nat → Nat → Nat) (b : Nat → Nat) (r m : Nat) (w : Nat → Nat) (p : Nat) :
    coef v b r m w p < 3 := dec_lt p _

/-- **span_false.** If spanB fails, no coefficients (any Nat values) give w mod 3 on all m coordinates. -/
theorem span_false (v : Nat → Nat → Nat) (b : Nat → Nat) (r m : Nat) (w : Nat → Nat) (h : spanB v b r m w = false)
    (a : Nat → Nat) (ha : ∀ t, t < m → md 3 (lc v b r a t) = md 3 (w t)) : False := by
  have hm : matchB v b r m w (enc a r) = true := allN_of _ m (fun t ht => by
    show Nat.beq (md 3 (lc v b r (dec (enc a r)) t)) (md 3 (w t)) = true
    rw [lc_congr v b r (dec (enc a r)) a (fun p hp => by rw [dec_enc r a p hp, LibMod.md_md three_pos]) t, ha t ht]
    exact LibMod.beq_self _)
  have := anyN_false _ (3 ^ r) h (enc a r) (enc_lt r a)
  rw [hm] at this
  exact Bool.noConfusion this

/-- The vectors v (b 0), ..., v (b (r-1)) are independent mod 3 on m coordinates. -/
def Indep (v : Nat → Nat → Nat) (b : Nat → Nat) (r m : Nat) : Prop :=
  ∀ a : Nat → Nat, (∀ p, p < r → a p < 3) → (∀ t, t < m → md 3 (lc v b r a t) = 0) → ∀ p, p < r → a p = 0

theorem sum_zero_f (h : Nat → Nat) : ∀ n : Nat, (∀ i, i < n → h i = 0) → sumN h n = 0
  | 0, _ => rfl
  | n + 1, hz => by
    show sumN h n + h n = 0
    rw [sum_zero_f h n (fun i hi => hz i (Nat.lt_succ_of_lt hi)), hz n (Nat.lt_succ_self n)]

/-- **indep_le.** At most m vectors of F_3^m are independent. -/
theorem indep_le (v : Nat → Nat → Nat) (b : Nat → Nat) (r m : Nat) (hi : Indep v b r m) : r ≤ m := by
  cases Nat.lt_or_ge m r with
  | inr h => exact h
  | inl hlt =>
    exfalso
    obtain ⟨c, hc3, ⟨i0, hi0, hc0⟩, hdep⟩ := dep_modp 2 (Nat.le_succ_of_le (Nat.le_refl 1)) LibAccBBR.prime1_two m
      (fun i j => v (b i) j)
    obtain ⟨d, hd⟩ := Nat.le.dest hlt
    let a : Nat → Nat := fun p => cond (Nat.blt p (m + 1)) (c p) 0
    have ha3 : ∀ p, p < r → a p < 3 := fun p _ => by
      show cond (Nat.blt p (m + 1)) (c p) 0 < 3
      cases Nat.blt p (m + 1)
      · exact three_pos
      · exact hc3 p
    have hz : ∀ t, t < m → md 3 (lc v b r a t) = 0 := fun t ht => by
      unfold lc
      rw [← hd, LibAccTernPar.sum_split, sum_zero_f (fun i => a (m + 1 + i) * v (b (m + 1 + i)) t) d (fun i _ => by
        show cond (Nat.blt (m + 1 + i) (m + 1)) (c (m + 1 + i)) 0 * _ = 0
        rw [LibAccTernPar.blt_f]; exact Nat.zero_mul _)]
      rw [show sumN (fun p => a p * v (b p) t) (m + 1) + 0 = sumN (fun p => c p * v (b p) t) (m + 1) from
        LibAccTernPar.sum_congr _ _ (m + 1) (fun p hp => by
          show cond (Nat.blt p (m + 1)) (c p) 0 * v (b p) t = c p * v (b p) t
          rw [LibAccTernPar.blt_t hp]; rfl)]
      rw [← natS_rng]
      exact hdep t ht
    have := hi a ha3 hz i0 (Nat.lt_of_lt_of_le hi0 hlt)
    apply hc0
    have e : a i0 = c i0 := by
      show cond (Nat.blt i0 (m + 1)) (c i0) 0 = c i0
      rw [LibAccTernPar.blt_t hi0]; rfl
    rw [← e]; exact this

end LibAccF3Span

#print axioms LibAccF3Span.three_pos
#print axioms LibAccF3Span.allN_true
#print axioms LibAccF3Span.allN_of
#print axioms LibAccF3Span.md3_sum
#print axioms LibAccF3Span.lc_congr
#print axioms LibAccF3Span.coef_spec
#print axioms LibAccF3Span.coef_lt
#print axioms LibAccF3Span.span_false
#print axioms LibAccF3Span.sum_zero_f
#print axioms LibAccF3Span.indep_le
