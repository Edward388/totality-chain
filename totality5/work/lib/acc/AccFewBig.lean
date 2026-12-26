/-
  lib/acc/AccFewBig.lean — T46 shared library, P vs NP cell 5' (round 569). Switching off several large gates with
  private inputs: in an XOR of MOD_3 gates (0/1 weights) computing b2, let B be the number of gates with more than
  s inputs, and suppose each such gate g has a set P g of at least 2 of its inputs that no other large gate
  reads. Then the m >= n - 2B inputs left free satisfy m*m <= m + r*s*s (few_big).
    anyG, anyG_only, anyG_le, cnt_congr, few_big
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOneBig
namespace LibAccFewBig
set_option autoImplicit false
open LibAccDelta3 (T3)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap)
open LibAccHashCnt (ind gsum_const)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccMod3Gates (sz)
open LibAccKillRes (killR kill_exists)
open LibAccOneBig (firstK cnt_firstK and_firstK ind_split killR_le2)

theorem cnt_sub (S P y : Nat → Bool) (hy : ∀ j, y j = true → P j = true) (hPS : ∀ j, P j = true → S j = true) :
    ∀ n, cntS S y n = cntS P y n
  | 0 => rfl
  | n + 1 => by
    show cntS S y n + cond (S n && y n) 1 0 = cntS P y n + cond (P n && y n) 1 0
    rw [cnt_sub S P y hy hPS n]
    cases e : y n
    · rw [Bool.and_false, Bool.and_false]
    · rw [hPS n (hy n e), hy n e]

theorem firstK_le (P : Nat → Bool) (k n : Nat) : cntS P (firstK P k) n ≤ k :=
  match Nat.le_total (sz P n) k with
  | Or.inl h => by rw [(cnt_firstK P k n).1 h]; exact h
  | Or.inr h => by rw [(cnt_firstK P k n).2 h]; exact Nat.le_refl k

/-- Boolean "some g < r". -/
def anyG (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | r + 1 => anyG f r || f r

theorem anyG_false (f : Nat → Bool) : ∀ r, (∀ g, g < r → f g = false) → anyG f r = false
  | 0, _ => rfl
  | r + 1, h => by
    show (anyG f r || f r) = false
    rw [anyG_false f r (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r)]; rfl

theorem anyG_only (f : Nat → Bool) (g0 : Nat) : ∀ r, g0 < r → (∀ g, g < r → g ≠ g0 → f g = false) → anyG f r = f g0
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | r + 1, h, hf => by
    show (anyG f r || f r) = f g0
    cases Nat.decEq r g0 with
    | isTrue e =>
      subst e
      rw [anyG_false f r (fun g hg => hf g (Nat.lt_succ_of_lt hg) (Nat.ne_of_lt hg))]; rfl
    | isFalse ne =>
      rw [hf r (Nat.lt_succ_self r) ne, Bool.or_false]
      have l : g0 < r := match Nat.lt_or_ge g0 r with
        | Or.inl q => q
        | Or.inr q => absurd (Nat.le_antisymm (Nat.le_of_lt_succ h) q) (fun e => ne e.symm)
      exact anyG_only f g0 r l (fun g hg hne => hf g (Nat.lt_succ_of_lt hg) hne)

theorem anyG_le (f : Nat → Bool) : ∀ r, ind (anyG f r) ≤ gsum (fun g => ind (f g)) r
  | 0 => Nat.le_refl 0
  | r + 1 => by
    show ind (anyG f r || f r) ≤ gsum (fun g => ind (f g)) r + ind (f r)
    cases f r
    · rw [Bool.or_false]; exact anyG_le f r
    · rw [Bool.or_true]; exact Nat.le_add_left _ _

theorem cnt_congr (P y z : Nat → Bool) : ∀ n, (∀ j, j < n → (P j && y j) = (P j && z j)) → cntS P y n = cntS P z n
  | 0, _ => rfl
  | n + 1, h => by
    show cntS P y n + cond (P n && y n) 1 0 = cntS P z n + cond (P n && z n) 1 0
    rw [cnt_congr P y z n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

/-- **Several large gates with private inputs can be switched off together.** -/
theorem few_big (n r s : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (P : Nat → Nat → Bool) (hPS : ∀ g j, P g j = true → S g j = true)
    (hP2 : ∀ g, g < r → Nat.ble (s + 1) (sz (S g) n) = true → 2 ≤ sz (P g) n)
    (hdis : ∀ g g', g < r → g' < r → Nat.ble (s + 1) (sz (S g) n) = true → Nat.ble (s + 1) (sz (S g') n) = true →
      g ≠ g' → ∀ j, P g' j = true → S g j = false) :
    ∃ m, n ≤ m + 2 * gsum (fun g => ind (Nat.ble (s + 1) (sz (S g) n))) r ∧ m * m ≤ m + r * (s * s) := by
  let L : Nat → Bool := fun g => Nat.ble (s + 1) (sz (S g) n)
  let f : Nat → Nat → Bool := fun j g => L g && firstK (P g) (killR (t g)) j
  let x : Nat → Bool := fun j => anyG (f j) r
  have hK : ∀ g, g < r → Nat.ble (s + 1) (sz (S g) n) = true →
      ev (t g) (cntS (S g) x n) = ev (t g) (cntS (S g) x n + 2) := by
    intro g hg hL
    have e1 : cntS (S g) x n = cntS (S g) (firstK (P g) (killR (t g))) n := by
      refine cnt_congr _ _ _ n (fun j _ => ?_)
      cases sj : S g j
      · rfl
      · show (true && anyG (f j) r) = (true && firstK (P g) (killR (t g)) j)
        rw [anyG_only (f j) g r hg (fun g' hg' hne => ?_)]
        · show (true && (L g && firstK (P g) (killR (t g)) j)) = _
          show (true && (Nat.ble (s + 1) (sz (S g) n) && firstK (P g) (killR (t g)) j)) = _
          rw [hL]; rfl
        · show (L g' && (P g' j && Nat.blt (sz (P g') j) (killR (t g')))) = false
          cases lg : L g'
          · rfl
          · cases pj : P g' j
            · rfl
            · exact absurd sj (by rw [hdis g g' hg hg' hL lg (fun e => hne e.symm) j pj]; exact Bool.noConfusion)
    have e2 : cntS (S g) (firstK (P g) (killR (t g))) n = cntS (P g) (firstK (P g) (killR (t g))) n :=
      cnt_sub (S g) (P g) _ (fun j hj => by
        have q : (P g j && Nat.blt (sz (P g) j) (killR (t g))) = true := hj
        revert q; cases P g j <;> intro q <;> first | rfl | exact Bool.noConfusion q) (hPS g) n
    have k2 : killR (t g) ≤ sz (P g) n := Nat.le_trans (killR_le2 _) (hP2 g hg hL)
    rw [e1, e2, (cnt_firstK (P g) (killR (t g)) n).2 k2]
    exact kill_exists (t g)
  refine ⟨gsum (fun b => ind (!x b)) n, ?_, LibAccPairFree.free_small n r s S t x hC hK⟩
  have sp := ind_split x n
  have ones : gsum (fun b => ind (x b)) n ≤ 2 * gsum (fun g => ind (L g)) r := by
    refine Nat.le_trans (gsum_le _ (fun b => gsum (fun g => ind (f b g)) r) n (fun b _ => anyG_le (f b) r)) ?_
    rw [gsum_swap (fun b g => ind (f b g)) r n, ← gsum_mul]
    refine gsum_le _ _ r (fun g _ => ?_)
    show gsum (fun b => ind (L g && firstK (P g) (killR (t g)) b)) n ≤ 2 * ind (L g)
    cases L g
    · exact Nat.le_trans (gsum_le _ (fun _ => 0) n (fun b _ => Nat.le_refl 0)) (Nat.le_of_eq (Eq.trans (gsum_const 0 n) (Nat.mul_zero n)))
    · show gsum (fun b => ind (firstK (P g) (killR (t g)) b)) n ≤ 2 * 1
      rw [and_firstK]
      exact Nat.le_trans (firstK_le (P g) (killR (t g)) n) (killR_le2 _)
  exact Nat.le_trans (Nat.le_of_eq sp.symm) (Nat.add_le_add_left ones _)

end LibAccFewBig

#print axioms LibAccFewBig.cnt_sub
#print axioms LibAccFewBig.firstK_le
#print axioms LibAccFewBig.anyG
#print axioms LibAccFewBig.anyG_false
#print axioms LibAccFewBig.anyG_only
#print axioms LibAccFewBig.anyG_le
#print axioms LibAccFewBig.cnt_congr
#print axioms LibAccFewBig.few_big
