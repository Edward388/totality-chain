/-
  lib/acc/AccOneBig.lean — T46 shared library, P vs NP cell 5' (round 568). One large gate can always be switched off:
  in an XOR of MOD_3 gates (0/1 weights) computing b2, if every gate except g0 has at most s >= 1 inputs, then fixing
  the first killR(t_g0) <= 2 inputs of S_g0 to 1 switches g0 off, and the m >= n - 2 remaining inputs satisfy
  m*m <= m + r*s*s (one_big). Tools: firstK (the first k points of P), cnt_firstK, ones_firstK.
    firstK, cnt_firstK, and_firstK, ind_split, killR_le2, one_big
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairFree
namespace LibAccOneBig
set_option autoImplicit false
open LibAccDelta3 (T3)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccMod3Gates (sz)
open LibAccKillRes (killR kill_exists)

/-- The first k points of P. -/
def firstK (P : Nat → Bool) (k : Nat) : Nat → Bool := fun j => P j && Nat.blt (sz P j) k

theorem blt_t (a b : Nat) (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

theorem blt_f (a b : Nat) (h : b ≤ a) : Nat.blt a b = false := by
  cases e : Nat.blt a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_lt (Nat.lt_succ_of_le h))

theorem cnt_firstK (P : Nat → Bool) (k : Nat) : ∀ n,
    (sz P n ≤ k → cntS P (firstK P k) n = sz P n) ∧ (k ≤ sz P n → cntS P (firstK P k) n = k)
  | 0 => ⟨fun _ => rfl, fun h => (Nat.le_zero.mp h).symm ▸ rfl⟩
  | n + 1 => by
    have ih := cnt_firstK P k n
    have ez : sz P (n + 1) = sz P n + cond (P n && true) 1 0 := rfl
    have ef : cntS P (firstK P k) (n + 1) = cntS P (firstK P k) n + cond (P n && (P n && Nat.blt (sz P n) k)) 1 0 := rfl
    rw [ez, ef]
    cases p : P n
    · exact ih
    · show (sz P n + 1 ≤ k → cntS P (firstK P k) n + cond (Nat.blt (sz P n) k) 1 0 = sz P n + 1) ∧
          (k ≤ sz P n + 1 → cntS P (firstK P k) n + cond (Nat.blt (sz P n) k) 1 0 = k)
      match Nat.lt_or_ge (sz P n) k with
      | Or.inl hl =>
        rw [blt_t _ _ hl]
        have f := ih.1 (Nat.le_of_lt hl)
        refine ⟨fun _ => by rw [f]; rfl, fun h2 => ?_⟩
        rw [f]
        exact Nat.le_antisymm hl h2
      | Or.inr hg =>
        rw [blt_f _ _ hg]
        have f := ih.2 hg
        refine ⟨fun h1 => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1) (Nat.not_lt_of_le hg), fun _ => f⟩

theorem and_firstK (P : Nat → Bool) (k : Nat) : ∀ n, gsum (fun b => ind (firstK P k b)) n = cntS P (firstK P k) n
  | 0 => rfl
  | n + 1 => by
    show gsum (fun b => ind (firstK P k b)) n + ind (P n && Nat.blt (sz P n) k)
      = cntS P (firstK P k) n + cond (P n && (P n && Nat.blt (sz P n) k)) 1 0
    rw [and_firstK P k n]
    cases P n <;> rfl

theorem ind_split (x : Nat → Bool) : ∀ n, gsum (fun b => ind (!x b)) n + gsum (fun b => ind (x b)) n = n
  | 0 => rfl
  | n + 1 => by
    show (gsum (fun b => ind (!x b)) n + ind (!x n)) + (gsum (fun b => ind (x b)) n + ind (x n)) = n + 1
    rw [Nat.add_add_add_comm, ind_split x n]
    cases x n <;> rfl

theorem killR_le2 (t : T3) : killR t ≤ 2 := Nat.le_of_lt_succ (LibAccKillRes.killR_lt t)

/-- **One large gate can be switched off.** -/
theorem one_big (n r s g0 : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hs : 1 ≤ s) (hg : ∀ g, g < r → g ≠ g0 → sz (S g) n ≤ s) :
    ∃ m, n ≤ m + 2 ∧ m * m ≤ m + r * (s * s) := by
  let x := firstK (S g0) (killR (t g0))
  have hK : ∀ g, g < r → Nat.ble (s + 1) (sz (S g) n) = true →
      ev (t g) (cntS (S g) x n) = ev (t g) (cntS (S g) x n + 2) := by
    intro g hgr hb
    have big : s + 1 ≤ sz (S g) n := Nat.le_of_ble_eq_true hb
    cases Nat.decEq g g0 with
    | isFalse hne => exact absurd (hg g hgr hne) (Nat.not_le_of_lt big)
    | isTrue he =>
      subst he
      have k2 : killR (t g) ≤ sz (S g) n := Nat.le_trans (killR_le2 (t g)) (Nat.le_trans (Nat.succ_le_succ hs) big)
      show ev (t g) (cntS (S g) (firstK (S g) (killR (t g))) n) = ev (t g) (cntS (S g) (firstK (S g) (killR (t g))) n + 2)
      rw [(cnt_firstK (S g) (killR (t g)) n).2 k2]
      exact kill_exists (t g)
  refine ⟨gsum (fun b => ind (!x b)) n, ?_, LibAccPairFree.free_small n r s S t x hC hK⟩
  have sp := ind_split x n
  have ones : gsum (fun b => ind (x b)) n ≤ 2 := by
    show gsum (fun b => ind (firstK (S g0) (killR (t g0)) b)) n ≤ 2
    rw [and_firstK]
    match Nat.le_total (sz (S g0) n) (killR (t g0)) with
    | Or.inl h => rw [(cnt_firstK _ _ n).1 h]; exact Nat.le_trans h (killR_le2 _)
    | Or.inr h => rw [(cnt_firstK _ _ n).2 h]; exact killR_le2 _
  exact Nat.le_trans (Nat.le_of_eq sp.symm) (Nat.add_le_add_left ones _)

end LibAccOneBig

#print axioms LibAccOneBig.firstK
#print axioms LibAccOneBig.blt_t
#print axioms LibAccOneBig.blt_f
#print axioms LibAccOneBig.cnt_firstK
#print axioms LibAccOneBig.and_firstK
#print axioms LibAccOneBig.ind_split
#print axioms LibAccOneBig.killR_le2
#print axioms LibAccOneBig.one_big
