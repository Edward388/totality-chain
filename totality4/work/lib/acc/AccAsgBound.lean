/-
  lib/acc/AccAsgBound.lean — T46 shared library, P vs NP cell 5' (round 755). **How many pairs one gate can win.**
  aG counts the ordered pairs of distinct inputs won by gate g (AccAssign). If eligibility implies membership in the
  set S of g, then aG <= |S|^2 (aG_sq). If moreover a gate G of strictly larger weight is eligible for every pair inside
  a list L, then g only wins pairs touching S minus L: aG <= 2 |S| u with u = |S minus L| (aG_big).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAssign
namespace LibAccAsgBound
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccHashSum (gsum_add)
open LibAccFacetList (memB)
open LibAccMod3Gates (sz sz_gsum)
open LibAccAssign (win win_spec)

/-- Ordered pairs of distinct inputs won by g. -/
def aG (n r : Nat) (P : Nat → Nat → Nat → Bool) (w : Nat → Nat) (g : Nat) : Nat :=
  gsum (fun x => gsum (fun y => ind (!Nat.beq x y && win (P x y) w r g)) n) n

theorem prod_sum (A B : Nat → Nat) (n m : Nat) :
    gsum (fun x => gsum (fun y => A x * B y) m) n = gsum A n * gsum B m := by
  rw [gsum_congr _ (fun x => gsum B m * A x) n (fun x _ => by rw [gsum_mul, Nat.mul_comm])]
  rw [gsum_mul, Nat.mul_comm]

theorem aG_sq (n r : Nat) (P : Nat → Nat → Nat → Bool) (w : Nat → Nat) (g : Nat) (S : Nat → Bool)
    (hP : ∀ x y, P x y g = true → S x = true ∧ S y = true) : aG n r P w g ≤ sz S n * sz S n := by
  have pt : ∀ x y, ind (!Nat.beq x y && win (P x y) w r g) ≤ ind (S x) * ind (S y) := by
    intro x y
    cases e : win (P x y) w r g
    · cases Nat.beq x y <;> exact Nat.zero_le _
    · have s' := hP x y (win_spec (P x y) w r g e).1
      rw [s'.1, s'.2]; cases Nat.beq x y <;> decide
  refine Nat.le_trans (gsum_le _ _ n (fun x _ => gsum_le _ _ n (fun y _ => pt x y))) ?_
  rw [prod_sum (fun x => ind (S x)) (fun y => ind (S y)) n n, sz_gsum S n]
  exact Nat.le_refl _

theorem pt_big (a b la lb wn : Bool) (hw : wn = true → a = true ∧ b = true ∧ (la && lb) = false) :
    ind wn ≤ ind (a && !la) * ind b + ind a * ind (b && !lb) := by
  cases wn
  · exact Nat.zero_le _
  · obtain ⟨ha, hb, hl⟩ := hw rfl
    rw [ha, hb]
    cases la <;> cases lb
    · decide
    · decide
    · decide
    · exact Bool.noConfusion hl

/-- **A strictly larger eligible gate over L leaves g only the pairs touching S minus L.** -/
theorem aG_big (n r : Nat) (P : Nat → Nat → Nat → Bool) (w : Nat → Nat) (g : Nat) (S : Nat → Bool)
    (hP : ∀ x y, P x y g = true → S x = true ∧ S y = true)
    (L : List Nat) (G : Nat) (hG : G < r) (hPG : ∀ x y, memB L x = true → memB L y = true → P x y G = true)
    (hw : w g < w G) :
    aG n r P w g ≤ 2 * (sz (fun j => S j && !memB L j) n * sz S n) := by
  have pt : ∀ x y, ind (!Nat.beq x y && win (P x y) w r g)
      ≤ ind (S x && !memB L x) * ind (S y) + ind (S x) * ind (S y && !memB L y) := by
    intro x y
    have h1 : ind (!Nat.beq x y && win (P x y) w r g) ≤ ind (win (P x y) w r g) := by
      cases Nat.beq x y <;> cases win (P x y) w r g <;> decide
    refine Nat.le_trans h1 (pt_big _ _ _ _ _ (fun e => ?_))
    have sp := win_spec (P x y) w r g e
    have m := hP x y sp.1
    refine ⟨m.1, m.2, ?_⟩
    cases lx : memB L x
    · rfl
    · cases ly : memB L y
      · rfl
      · exfalso
        cases sp.2 G hG (hPG x y lx ly) with
        | inl l => exact Nat.lt_asymm l hw
        | inr e2 => rw [e2.1] at hw; exact Nat.lt_irrefl _ hw
  refine Nat.le_trans (gsum_le _ _ n (fun x _ => gsum_le _ _ n (fun y _ => pt x y))) ?_
  have e1 : gsum (fun x => gsum (fun y => ind (S x && !memB L x) * ind (S y) + ind (S x) * ind (S y && !memB L y)) n) n
      = gsum (fun x => gsum (fun y => ind (S x && !memB L x) * ind (S y)) n) n
        + gsum (fun x => gsum (fun y => ind (S x) * ind (S y && !memB L y)) n) n := by
    rw [← gsum_add]
    exact gsum_congr _ _ n (fun x _ => gsum_add _ _ n)
  rw [e1, prod_sum (fun x => ind (S x && !memB L x)) (fun y => ind (S y)) n n,
    prod_sum (fun x => ind (S x)) (fun y => ind (S y && !memB L y)) n n,
    sz_gsum S n]
  have hu : gsum (fun x => ind (S x && !memB L x)) n = sz (fun j => S j && !memB L j) n := sz_gsum _ n
  rw [hu]
  rw [Nat.mul_comm (sz S n) (sz (fun j => S j && !memB L j) n)]
  exact Nat.le_of_eq (by lib_nat)

end LibAccAsgBound

#print axioms LibAccAsgBound.aG
#print axioms LibAccAsgBound.prod_sum
#print axioms LibAccAsgBound.aG_sq
#print axioms LibAccAsgBound.pt_big
#print axioms LibAccAsgBound.aG_big
