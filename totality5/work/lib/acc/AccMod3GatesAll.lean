/-
  lib/acc/AccMod3GatesAll.lean — T46 shared library, P vs NP cell 5' (round 547). The Omega(n^(2/3)) gate bound
  for XOR-of-MOD_3 circuits with 0/1 weights, now allowing constant gate tables and the negated target b2 xor c
  (gates_lower_all). Constant gates are replaced by gates with empty support and a non-constant table of the same
  value (fix), the constant c is absorbed into gate 0 by negating its table (neg); only gates with non-constant
  table and non-empty support need pairwise different supports.
    neg, ev_neg, fix, nc_fix, const_ab, ev_const, xsF_flip, max_le_w, gates_lower_w, gates_lower_all
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod3Gates
namespace LibAccMod3GatesAll
set_option autoImplicit false
open LibAccDelta3 (T3 nc dl it)
open LibAccSubXor (ev rot cntB bself bne)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS cntS_all xsF_congr)
open LibAccFacetList (memB nd allL allL_t beqT)
open LibAccFacetLemma (facet_lemma allL_of_mem nth mem_nth)
open LibAccPairCover3 (pair_cover)
open LibAccMod3Gates (supL mem_supL supL_mem nd_supL sz len_supL sz_gsum sz_strict am am_spec)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)

def neg (t : T3) : T3 := ⟨!t.a, !t.b, !t.c⟩

theorem ev_neg : ∀ (w : Nat) (t : T3), ev (neg t) w = !(ev t w)
  | 0, _ => rfl
  | w + 1, t => ev_neg w (rot t)

theorem nc_neg (t : T3) (h : nc t = true) : nc (neg t) = true := by
  revert h; cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

def fix (t : T3) : T3 := cond (nc t) t ⟨t.a, !t.a, t.a⟩

theorem nc_fix (t : T3) : nc (fix t) = true := by
  cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

theorem const_ab (t : T3) (h : nc t = false) : t.b = t.a := by
  revert h; cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

theorem nc_rot_f (t : T3) (h : nc t = false) : nc (rot t) = false := by
  revert h; cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

theorem ev_const : ∀ (w : Nat) (t : T3), nc t = false → ev t w = t.a
  | 0, _, _ => rfl
  | w + 1, t, h => by
    show ev (rot t) w = t.a
    rw [ev_const w (rot t) (nc_rot_f t h)]
    exact const_ab t h

theorem cnt_false (y : Nat → Bool) : ∀ n, cntS (fun _ => false) y n = 0
  | 0 => rfl
  | n + 1 => by
    show cntS (fun _ => false) y n + cond (false && y n) 1 0 = 0
    rw [cnt_false y n]; rfl

theorem cntS_eqOn' (P Q : Nat → Bool) (y : Nat → Bool) (h : ∀ j, P j = Q j) : ∀ n, cntS P y n = cntS Q y n
  | 0 => rfl
  | n + 1 => by
    show cntS P y n + cond (P n && y n) 1 0 = cntS Q y n + cond (Q n && y n) 1 0
    rw [cntS_eqOn' P Q y h n, h n]

theorem xsF_flip (F : Nat → (Nat → Bool) → Bool) (c : Bool) (y : Nat → Bool) : ∀ R,
    xsF (fun g y => xor (F g y) (Nat.beq g 0 && c)) (R + 1) y = xor (xsF F (R + 1) y) c
  | 0 => by
    show xor false (xor (F 0 y) (true && c)) = xor (xor false (F 0 y)) c
    cases F 0 y <;> cases c <;> rfl
  | R + 1 => by
    show xor (xsF (fun g y => xor (F g y) (Nat.beq g 0 && c)) (R + 1) y) (xor (F (R + 1) y) (false && c))
      = xor (xor (xsF F (R + 1) y) (F (R + 1) y)) c
    rw [xsF_flip F c y R]
    cases xsF F (R + 1) y <;> cases F (R + 1) y <;> cases c <;> rfl

theorem ex_mem (S : Nat → Bool) (M : List Nat) (n : Nat) (k : Nat) (hlen : M.length = k + 4)
    (hM : ∀ j, memB M j = true → S j = true ∧ j < n) : ∃ j, j < n ∧ S j = true := by
  have m := mem_nth M 0 (by rw [hlen]; exact Nat.zero_lt_succ _)
  exact ⟨nth M 0, (hM _ m).2, (hM _ m).1⟩

/-- **Largest support bound, weak distinctness.** -/
theorem max_le_w (n R : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) (R + 1) y = b2f (cntB y n))
    (hdist : ∀ g g', g < R + 1 → g' < R + 1 → g ≠ g' → (∃ j, j < n ∧ S g j = true) → (∃ j, j < n ∧ S g' j = true) →
      ∃ j, j < n ∧ S g j ≠ S g' j)
    (hnc : ∀ g, g < R + 1 → (∃ j, j < n ∧ S g j = true) → nc (t g) = true) :
    sz (S (am S n R)) n ≤ R + 4 := by
  obtain ⟨h1, h2⟩ := am_spec S n R
  let g0 := am S n R
  have hg0 : g0 < R + 1 := Nat.lt_succ_of_le h1
  let M := supL (S g0) n
  cases Nat.lt_or_ge (sz (S g0) n) 4 with
  | inl l => exact Nat.le_trans (Nat.le_of_lt l) (Nat.le_add_left 4 R)
  | inr ge =>
    obtain ⟨k, hk⟩ := Nat.le.dest ge
    have hlen : M.length = k + 4 := by
      show (supL (S g0) n).length = k + 4
      rw [len_supL, ← hk, Nat.add_comm]
    have hc0 : allL (S g0) M = true := allL_of_mem _ _ (fun j hj => (mem_supL _ j n hj).1)
    have ne0 : ∃ j, j < n ∧ S g0 j = true := ex_mem (S g0) M n k hlen (fun j hj => mem_supL _ j n hj)
    have huniq : ∀ g, g < R + 1 → g ≠ g0 → allL (S g) M = false := by
      intro g hg hne
      cases a : allL (S g) M
      · rfl
      · exfalso
        have sub : ∀ j, j < n → S g0 j = true → S g j = true := fun j hj hp =>
          allL_t _ M a j (supL_mem _ j hp n hj)
        have neg' : ∃ j, j < n ∧ S g j = true := by
          obtain ⟨j, hj, hp⟩ := ne0; exact ⟨j, hj, sub j hj hp⟩
        obtain ⟨j, hj, hd⟩ := hdist g g0 hg hg0 hne neg' ne0
        cases b : S g0 j
        · cases c : S g j
          · rw [b, c] at hd; exact hd rfl
          · have st := sz_strict (S g0) (S g) n sub j hj b c
            have le := h2 g (Nat.le_of_lt_succ hg)
            exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans st le)) (Nat.lt_irrefl _)
        · rw [b, sub j hj b] at hd; exact hd rfl
    have f := facet_lemma n (R + 1) k S t M g0 (nd_supL _ n) hlen (fun j hj => (mem_supL _ j n hj).2) hC hg0 hc0 huniq
      (hnc g0 hg0 ne0)
    show sz (S g0) n ≤ R + 4
    rw [← hk, Nat.add_comm]
    exact Nat.le_trans (Nat.le_of_succ_le_succ f) (Nat.le_add_right _ _)

theorem gates_lower_w (n R : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) (R + 1) y = b2f (cntB y n))
    (hdist : ∀ g g', g < R + 1 → g' < R + 1 → g ≠ g' → (∃ j, j < n ∧ S g j = true) → (∃ j, j < n ∧ S g' j = true) →
      ∃ j, j < n ∧ S g j ≠ S g' j)
    (hnc : ∀ g, g < R + 1 → (∃ j, j < n ∧ S g j = true) → nc (t g) = true) :
    n * n ≤ n + (R + 1) * ((R + 1 + 3) * (R + 1 + 3)) := by
  have pc := LibAccPairCount.pair_count n (R + 1) (fun g b => S g b) (fun b c hb hc hbc => by
    obtain ⟨g, hg, h1, h2⟩ := pair_cover n (R + 1) S t hC b c hb hc hbc
    exact ⟨g, hg, h1, h2⟩)
  refine Nat.le_trans pc (Nat.add_le_add_left ?_ n)
  have bd : ∀ g, g < R + 1 → sz (S g) n ≤ R + 1 + 3 := fun g hg =>
    Nat.le_trans ((am_spec S n R).2 g (Nat.le_of_lt_succ hg)) (max_le_w n R S t hC hdist hnc)
  refine Nat.le_trans (LibAccHashAvg.gsum_le _ (fun _ => (R + 1 + 3) * (R + 1 + 3)) (R + 1) (fun g hg => ?_))
    (Nat.le_of_eq (LibAccHashCnt.gsum_const _ (R + 1)))
  show gsum (fun b => ind (S g b)) n * gsum (fun b => ind (S g b)) n ≤ (R + 1 + 3) * (R + 1 + 3)
  rw [sz_gsum]
  exact Nat.mul_le_mul (bd g hg) (bd g hg)

/-- **Gate-count lower bound, constant tables and negated target allowed.** Gates with non-constant table and
  non-empty support must have pairwise different supports (gates with equal supports merge into one). -/
theorem gates_lower_all (n R : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (c : Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) (R + 1) y = xor c (b2f (cntB y n)))
    (hdist : ∀ g g', g < R + 1 → g' < R + 1 → g ≠ g' → nc (t g) = true → nc (t g') = true →
      (∃ j, j < n ∧ S g j = true) → (∃ j, j < n ∧ S g' j = true) → ∃ j, j < n ∧ S g j ≠ S g' j) :
    n * n ≤ n + (R + 1) * ((R + 1 + 3) * (R + 1 + 3)) := by
  let S' : Nat → Nat → Bool := fun g j => S g j && nc (t g)
  let t' : Nat → T3 := fun g => cond (Nat.beq g 0 && c) (neg (fix (t g))) (fix (t g))
  have gate : ∀ g (y : Nat → Bool), ev (t' g) (cntS (S' g) y n) = xor (ev (t g) (cntS (S g) y n)) (Nat.beq g 0 && c) := by
    intro g y
    have base : ev (fix (t g)) (cntS (S' g) y n) = ev (t g) (cntS (S g) y n) := by
      cases a : nc (t g)
      · have e0 : cntS (S' g) y n = 0 := by
          rw [cntS_eqOn' (S' g) (fun _ => false) y (fun j => by show (S g j && nc (t g)) = false; rw [a, Bool.and_false]) n]
          exact cnt_false y n
        rw [e0, ev_const _ (t g) a]
        show ev (cond (nc (t g)) (t g) ⟨(t g).a, !(t g).a, (t g).a⟩) 0 = (t g).a
        rw [a]; rfl
      · rw [cntS_eqOn' (S' g) (S g) y (fun j => by show (S g j && nc (t g)) = S g j; rw [a, Bool.and_true]) n]
        show ev (cond (nc (t g)) (t g) _) _ = _
        rw [a]; rfl
    show ev (cond (Nat.beq g 0 && c) (neg (fix (t g))) (fix (t g))) _ = _
    cases Nat.beq g 0 && c
    · show ev (fix (t g)) _ = xor _ false
      rw [base]; cases ev (t g) (cntS (S g) y n) <;> rfl
    · show ev (neg (fix (t g))) _ = _
      rw [ev_neg, base]; cases ev (t g) (cntS (S g) y n) <;> rfl
  have hC' : ∀ y : Nat → Bool, xsF (fun g y => ev (t' g) (cntS (S' g) y n)) (R + 1) y = b2f (cntB y n) := by
    intro y
    rw [xsF_congr _ (fun g y => xor (ev (t g) (cntS (S g) y n)) (Nat.beq g 0 && c)) y (R + 1) (fun g _ => gate g y),
      xsF_flip, hC]
    cases c <;> cases b2f (cntB y n) <;> rfl
  have ncS : ∀ g j, S' g j = true → nc (t g) = true := fun g j h => by
    have h' : (S g j && nc (t g)) = true := h
    cases a : nc (t g)
    · rw [a, Bool.and_false] at h'; exact Bool.noConfusion h'
    · rfl
  have SS : ∀ g j, S' g j = true → S g j = true := fun g j h => by
    have h' : (S g j && nc (t g)) = true := h
    cases a : S g j
    · rw [a] at h'; exact Bool.noConfusion h'
    · rfl
  have hnc' : ∀ g, g < R + 1 → (∃ j, j < n ∧ S' g j = true) → nc (t' g) = true := by
    intro g _ _
    show nc (cond (Nat.beq g 0 && c) (neg (fix (t g))) (fix (t g))) = true
    cases Nat.beq g 0 && c
    · exact nc_fix _
    · exact nc_neg _ (nc_fix _)
  have hdist' : ∀ g g', g < R + 1 → g' < R + 1 → g ≠ g' → (∃ j, j < n ∧ S' g j = true) → (∃ j, j < n ∧ S' g' j = true) →
      ∃ j, j < n ∧ S' g j ≠ S' g' j := by
    intro g g' hg hg' hne e1 e2
    obtain ⟨j1, l1, s1⟩ := e1
    obtain ⟨j2, l2, s2⟩ := e2
    have n1 := ncS g j1 s1
    have n2 := ncS g' j2 s2
    obtain ⟨j, hj, hd⟩ := hdist g g' hg hg' hne n1 n2 ⟨j1, l1, SS g j1 s1⟩ ⟨j2, l2, SS g' j2 s2⟩
    refine ⟨j, hj, fun q => hd ?_⟩
    have q' : (S g j && nc (t g)) = (S g' j && nc (t g')) := q
    rw [n1, n2, Bool.and_true, Bool.and_true] at q'
    exact q'
  exact gates_lower_w n R S' t' hC' hdist' hnc'

end LibAccMod3GatesAll

#print axioms LibAccMod3GatesAll.ev_neg
#print axioms LibAccMod3GatesAll.nc_neg
#print axioms LibAccMod3GatesAll.nc_fix
#print axioms LibAccMod3GatesAll.const_ab
#print axioms LibAccMod3GatesAll.nc_rot_f
#print axioms LibAccMod3GatesAll.ev_const
#print axioms LibAccMod3GatesAll.cnt_false
#print axioms LibAccMod3GatesAll.cntS_eqOn'
#print axioms LibAccMod3GatesAll.xsF_flip
#print axioms LibAccMod3GatesAll.ex_mem
#print axioms LibAccMod3GatesAll.max_le_w
#print axioms LibAccMod3GatesAll.gates_lower_w
#print axioms LibAccMod3GatesAll.gates_lower_all
