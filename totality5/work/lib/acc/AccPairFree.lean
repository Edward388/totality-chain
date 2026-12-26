/-
  lib/acc/AccPairFree.lean — T46 shared library, P vs NP cell 5' (round 566a). Pair counting on a subset F of the
  inputs (pair_countP: if every pair of distinct b, c in F below k is covered by some gate, then m*m <= m + sum_g
  (number of F-points of gate g)^2, m = |F|), and its use with live_pair: if an assignment x is 0 on F and every gate
  with more than s inputs sits at a switch-off point (t_g(c) = t_g(c+2), c = cntS S_g x n), then m*m <= m + r*s*s
  (free_small).
    one_le_pairP, pair_countP, cnt_off_pair, free_cover, free_small
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLivePair
namespace LibAccPairFree
set_option autoImplicit false
open LibAccDelta3 (T3)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccFacetList (allL Pm)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap)
open LibAccHashCnt (ind gsum_const)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccIndep (gsum_pos)
open LibAccPairCount (ind_and sum_diag sq_sum)
open LibAccMod3Gates (sz sz_gsum)

theorem one_le_pairP (k r : Nat) (T : Nat → Nat → Bool) (F : Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → F b = true → F c = true → ∃ g, g < r ∧ T g b = true ∧ T g c = true)
    (b c : Nat) (hb : b < k) (hc : c < k) :
    ind (F b && F c) ≤ ind (Nat.beq b c) * ind (F b) + gsum (fun g => ind ((T g b && F b) && (T g c && F c))) r := by
  cases fb : F b
  · exact Nat.zero_le _
  cases fc : F c
  · exact Nat.zero_le _
  cases q : Nat.beq b c
  · obtain ⟨g, hg, h1, h2⟩ := h b c hb hc (fun e => by rw [e, LibMod.beq_self] at q; exact Bool.noConfusion q) fb fc
    have p := gsum_pos (fun g => ind ((T g b && true) && (T g c && true))) g r hg
    have v : ind ((T g b && true) && (T g c && true)) = 1 := by rw [h1, h2]; rfl
    rw [v] at p
    exact Nat.le_trans p (Nat.le_add_left _ _)
  · exact Nat.le_add_right 1 _

/-- **Pair counting on a subset.** -/
theorem pair_countP (k r : Nat) (T : Nat → Nat → Bool) (F : Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → F b = true → F c = true → ∃ g, g < r ∧ T g b = true ∧ T g c = true) :
    gsum (fun b => ind (F b)) k * gsum (fun b => ind (F b)) k ≤ gsum (fun b => ind (F b)) k +
      gsum (fun g => gsum (fun b => ind (T g b && F b)) k * gsum (fun b => ind (T g b && F b)) k) r := by
  have s1 := gsum_le _ _ k (fun b hb => gsum_le _ _ k (fun c hc => one_le_pairP k r T F h b c hb hc))
  rw [sq_sum k F] at s1
  have s2 : gsum (fun b => gsum (fun c => ind (Nat.beq b c) * ind (F b)
        + gsum (fun g => ind ((T g b && F b) && (T g c && F c))) r) k) k
      = gsum (fun b => gsum (fun c => ind (Nat.beq b c) * ind (F b)) k) k
        + gsum (fun b => gsum (fun c => gsum (fun g => ind ((T g b && F b) && (T g c && F c))) r) k) k := by
    rw [← LibAccHashSum.gsum_add]
    apply gsum_congr
    intro b _
    exact LibAccHashSum.gsum_add _ _ k
  have s3 : gsum (fun b => gsum (fun c => ind (Nat.beq b c) * ind (F b)) k) k ≤ gsum (fun b => ind (F b)) k := by
    refine gsum_le _ _ k (fun b _ => ?_)
    show gsum (fun c => ind (Nat.beq b c) * ind (F b)) k ≤ ind (F b)
    have e : gsum (fun c => ind (Nat.beq b c) * ind (F b)) k = ind (F b) * gsum (fun c => ind (Nat.beq b c)) k := by
      rw [← gsum_mul]
      apply gsum_congr
      intro c _
      exact Nat.mul_comm _ _
    rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (sum_diag b k)) (Nat.le_of_eq (Nat.mul_one _))
  have s4 : gsum (fun b => gsum (fun c => gsum (fun g => ind ((T g b && F b) && (T g c && F c))) r) k) k
      = gsum (fun g => gsum (fun b => ind (T g b && F b)) k * gsum (fun b => ind (T g b && F b)) k) r := by
    have i1 : gsum (fun b => gsum (fun c => gsum (fun g => ind ((T g b && F b) && (T g c && F c))) r) k) k
        = gsum (fun b => gsum (fun g => gsum (fun c => ind ((T g b && F b) && (T g c && F c))) k) r) k := by
      apply gsum_congr
      intro b _
      exact gsum_swap (fun c g => ind ((T g b && F b) && (T g c && F c))) r k
    rw [i1, gsum_swap (fun b g => gsum (fun c => ind ((T g b && F b) && (T g c && F c))) k) r k]
    apply gsum_congr
    intro g _
    exact sq_sum k (fun b => T g b && F b)
  rw [s2, s4] at s1
  exact Nat.le_trans s1 (Nat.add_le_add_right s3 _)

theorem cnt_off_pair (P x : Nat → Bool) (L : List Nat) (hx : ∀ m, LibAccFacetList.memB L m = true → x m = false) :
    ∀ n, cntS (Pm L P) x n = cntS P x n
  | 0 => rfl
  | n + 1 => by
    show cntS (Pm L P) x n + cond ((P n && !LibAccFacetList.memB L n) && x n) 1 0 = cntS P x n + cond (P n && x n) 1 0
    rw [cnt_off_pair P x L hx n]
    cases e : LibAccFacetList.memB L n
    · cases P n <;> rfl
    · rw [hx n e]; cases P n <;> rfl

theorem ind_and_le (p q : Bool) : ind (p && q) ≤ ind p := by
  cases p <;> cases q <;> decide

/-- **Free pairs are covered by small gates.** -/
theorem free_cover (n r s : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (x : Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hK : ∀ g, g < r → Nat.ble (s + 1) (sz (S g) n) = true →
      ev (t g) (cntS (S g) x n) = ev (t g) (cntS (S g) x n + 2))
    (b c : Nat) (hb : b < n) (hc : c < n) (hbc : b ≠ c) (fb : (!x b) = true) (fc : (!x c) = true) :
    ∃ g, g < r ∧ (S g b && !Nat.ble (s + 1) (sz (S g) n)) = true ∧ (S g c && !Nat.ble (s + 1) (sz (S g) n)) = true := by
  obtain ⟨g, hg, hA, hL⟩ := LibAccLivePair.live_pair n r S t hC b c hb hc hbc x
  have xb : x b = false := by revert fb; cases x b <;> intro h <;> first | rfl | exact Bool.noConfusion h
  have xc : x c = false := by revert fc; cases x c <;> intro h <;> first | rfl | exact Bool.noConfusion h
  have hx : ∀ m, LibAccFacetList.memB [b, c] m = true → x m = false := by
    intro m hm
    have hm' : (Nat.beq m b || (Nat.beq m c || false)) = true := hm
    cases a : Nat.beq m b
    · rw [a, Bool.false_or, Bool.or_false] at hm'; rw [LibAccFacetList.beqT m c hm']; exact xc
    · rw [LibAccFacetList.beqT m b a]; exact xb
  rw [cnt_off_pair (S g) x [b, c] hx n] at hL
  have hA' : (S g b && (S g c && true)) = true := hA
  refine ⟨g, hg, ?_⟩
  cases e : Nat.ble (s + 1) (sz (S g) n)
  · revert hA'
    cases S g b <;> cases S g c <;> intro h <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h
  · rw [LibAccLivePair.killed_not_live (t g) _ (hK g hg e)] at hL
    exact Bool.noConfusion hL

/-- **Switching off the large gates leaves a quadratic count.** -/
theorem free_small (n r s : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (x : Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hK : ∀ g, g < r → Nat.ble (s + 1) (sz (S g) n) = true →
      ev (t g) (cntS (S g) x n) = ev (t g) (cntS (S g) x n + 2)) :
    gsum (fun b => ind (!x b)) n * gsum (fun b => ind (!x b)) n ≤ gsum (fun b => ind (!x b)) n + r * (s * s) := by
  have p := pair_countP n r (fun g b => S g b && !Nat.ble (s + 1) (sz (S g) n)) (fun b => !x b)
    (fun b c hb hc hbc fb fc => free_cover n r s S t x hC hK b c hb hc hbc fb fc)
  refine Nat.le_trans p (Nat.add_le_add_left (Nat.le_trans (gsum_le _ (fun _ => s * s) r (fun g _ => ?_))
    (Nat.le_of_eq (gsum_const _ r))) _)
  show gsum (fun b => ind ((S g b && !Nat.ble (s + 1) (sz (S g) n)) && !x b)) n
      * gsum (fun b => ind ((S g b && !Nat.ble (s + 1) (sz (S g) n)) && !x b)) n ≤ s * s
  have bd : gsum (fun b => ind ((S g b && !Nat.ble (s + 1) (sz (S g) n)) && !x b)) n ≤ s := by
    cases e : Nat.ble (s + 1) (sz (S g) n)
    · have l : sz (S g) n ≤ s := Nat.le_of_lt_succ (LibAccPairSum.ble_false _ _ e)
      refine Nat.le_trans (gsum_le _ (fun b => ind (S g b)) n (fun b _ => ?_)) (Nat.le_trans (Nat.le_of_eq (sz_gsum (S g) n)) l)
      show ind ((S g b && true) && !x b) ≤ ind (S g b)
      cases S g b <;> cases x b <;> decide
    · refine Nat.le_trans (gsum_le _ (fun _ => 0) n (fun b _ => ?_)) (Nat.le_trans (Nat.le_of_eq (gsum_const 0 n)) (Nat.le_trans (Nat.le_of_eq (Nat.mul_zero n)) (Nat.zero_le s)))
      show ind ((S g b && false) && !x b) ≤ 0
      cases S g b <;> exact Nat.le_refl 0
  exact Nat.mul_le_mul bd bd

end LibAccPairFree

#print axioms LibAccPairFree.one_le_pairP
#print axioms LibAccPairFree.pair_countP
#print axioms LibAccPairFree.cnt_off_pair
#print axioms LibAccPairFree.ind_and_le
#print axioms LibAccPairFree.free_cover
#print axioms LibAccPairFree.free_small
