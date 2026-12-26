/-
  lib/acc/AccFacetCount.lean — T46 shared library, P vs NP cell 5' (round 541). Facet count for XOR-of-MOD_3
  circuits with 0/1 weights computing the second count bit: for an XOR of r gates ev(t_g)(count of inputs in S_g)
  on n = d + m inputs that equals b2(count) everywhere, and d >= 3, the gates whose support contains all of
  0..d-1 have top coefficients (AccDelta3 iterates of the tables, rotated by the fixed outer count) XOR-ing to
  false (facet_count).
    cntS, cntT, cntS_split, cntS_all, cntT_dep, cntS_ign, allT, allT_t, allT_f, xsF_congr, facet_count
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubXorTop
namespace LibAccFacetCount
set_option autoImplicit false
open LibAccDelta3 (T3 it)
open LibAccSubXor (ev upd subX cntB subX_congr bself bne)
open LibAccSubXor2 (rotN subX_zero gate_sup)
open LibAccSubXorTop (xsF subX_xs b2f subX_b2)

def cntS (P : Nat → Bool) (y : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => cntS P y k + cond (P k && y k) 1 0

def cntT (P : Nat → Bool) (y : Nat → Bool) (d : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => cntT P y d m + cond (P (d + m) && y (d + m)) 1 0

theorem cntS_split (P : Nat → Bool) (y : Nat → Bool) (d : Nat) : ∀ m, cntS P y (d + m) = cntS P y d + cntT P y d m
  | 0 => rfl
  | m + 1 => by
    show cntS P y (d + m) + cond (P (d + m) && y (d + m)) 1 0 = cntS P y d + (cntT P y d m + cond (P (d + m) && y (d + m)) 1 0)
    rw [cntS_split P y d m, Nat.add_assoc]

theorem cntS_all (P : Nat → Bool) (y : Nat → Bool) : ∀ d, (∀ i, i < d → P i = true) → cntS P y d = cntB y d
  | 0, _ => rfl
  | d + 1, h => by
    show cntS P y d + cond (P d && y d) 1 0 = cntB y d + cond (y d) 1 0
    rw [cntS_all P y d (fun i hi => h i (Nat.lt_succ_of_lt hi)), h d (Nat.lt_succ_self d)]
    rfl

theorem cntT_dep (P : Nat → Bool) (x y : Nat → Bool) (d : Nat) (h : ∀ j, d ≤ j → y j = x j) :
    ∀ m, cntT P y d m = cntT P x d m
  | 0 => rfl
  | m + 1 => by
    show cntT P y d m + cond (P (d + m) && y (d + m)) 1 0 = cntT P x d m + cond (P (d + m) && x (d + m)) 1 0
    rw [cntT_dep P x y d h m, h (d + m) (Nat.le_add_right d m)]

theorem cntS_ign (P : Nat → Bool) (i : Nat) (hP : P i = false) (y y' : Nat → Bool) (h : ∀ j, j ≠ i → y j = y' j) :
    ∀ n, cntS P y n = cntS P y' n
  | 0 => rfl
  | n + 1 => by
    show cntS P y n + cond (P n && y n) 1 0 = cntS P y' n + cond (P n && y' n) 1 0
    rw [cntS_ign P i hP y y' h n]
    cases Nat.decEq n i with
    | isTrue e => rw [e, hP]; rfl
    | isFalse ne => rw [h n ne]

def allT (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | d + 1 => allT P d && P d

theorem allT_t (P : Nat → Bool) : ∀ d, allT P d = true → ∀ i, i < d → P i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | d + 1, h, i, hi => by
    have h' : (allT P d && P d) = true := h
    cases a : allT P d
    · rw [a] at h'; exact Bool.noConfusion h'
    · rw [a, Bool.true_and] at h'
      match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | .inl e => rw [e]; exact h'
      | .inr l => exact allT_t P d a i l

theorem allT_f (P : Nat → Bool) : ∀ d, allT P d = false → ∃ i, i < d ∧ P i = false
  | 0, h => Bool.noConfusion h
  | d + 1, h => by
    have h' : (allT P d && P d) = false := h
    cases a : allT P d
    · obtain ⟨i, hi, hp⟩ := allT_f P d a
      exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    · rw [a, Bool.true_and] at h'
      exact ⟨d, Nat.lt_succ_self d, h'⟩

theorem xsF_congr (A B : Nat → (Nat → Bool) → Bool) (x : Nat → Bool) :
    ∀ r, (∀ g, g < r → A g x = B g x) → xsF A r x = xsF B r x
  | 0, _ => rfl
  | r + 1, h => by
    show xor (xsF A r x) (A r x) = xor (xsF B r x) (B r x)
    rw [xsF_congr A B x r (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r)]

/-- **Facet count.** -/
theorem facet_count (k m r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y (k + 3 + m))) r y = b2f (cntB y (k + 3 + m)))
    (x : Nat → Bool) :
    xsF (fun g _ => cond (allT (S g) (k + 3)) (it (k + 3) (rotN (cntT (S g) x (k + 3) m) (t g))).a false) r x = false := by
  have L : subX (k + 3) (xsF (fun g y => ev (t g) (cntS (S g) y (k + 3 + m))) r) x
      = subX (k + 3) (fun y => b2f (cntB y (k + 3 + m))) x :=
    subX_congr (k + 3) _ _ x (fun y _ => hC y)
  rw [subX_xs] at L
  have R : subX (k + 3) (fun y => b2f (cntB y (k + 3 + m))) x = false := by
    refine Eq.trans (subX_congr (k + 3) _ (fun y => b2f (cntT (fun _ => true) x (k + 3) m + cntB y (k + 3))) x
      (fun y hy => ?_)) (subX_b2 _ k x)
    rw [← cntS_all (fun _ => true) y (k + 3 + m) (fun _ _ => rfl), cntS_split,
      cntS_all (fun _ => true) y (k + 3) (fun _ _ => rfl), cntT_dep (fun _ => true) x y (k + 3) hy, Nat.add_comm]
  rw [R] at L
  refine Eq.trans (xsF_congr _ _ x r (fun g _ => ?_)) L
  cases a : allT (S g) (k + 3)
  · obtain ⟨i, hi, hp⟩ := allT_f (S g) (k + 3) a
    exact (subX_zero _ i (fun y y' h => by rw [cntS_ign (S g) i hp y y' h]) (k + 3) hi x).symm
  · have hall := allT_t (S g) (k + 3) a
    show (it (k + 3) (rotN (cntT (S g) x (k + 3) m) (t g))).a = _
    rw [← gate_sup (t g) (k + 3) x (fun y => cntT (S g) y (k + 3) m) (fun y hy => cntT_dep (S g) x y (k + 3) hy m)]
    exact subX_congr (k + 3) _ _ x (fun y _ => by
      show ev (t g) (cntT (S g) y (k + 3) m + cntB y (k + 3)) = ev (t g) (cntS (S g) y (k + 3 + m))
      rw [cntS_split, cntS_all (S g) y (k + 3) hall, Nat.add_comm])

end LibAccFacetCount

#print axioms LibAccFacetCount.cntS_split
#print axioms LibAccFacetCount.cntS_all
#print axioms LibAccFacetCount.cntT_dep
#print axioms LibAccFacetCount.cntS_ign
#print axioms LibAccFacetCount.allT_t
#print axioms LibAccFacetCount.allT_f
#print axioms LibAccFacetCount.xsF_congr
#print axioms LibAccFacetCount.facet_count
