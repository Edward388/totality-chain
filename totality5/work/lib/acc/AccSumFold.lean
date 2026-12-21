/-
  lib/acc/AccSumFold.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, composite m, Beigel–Tarui order): the
  seeds are summed first and the fold is done once on the sum. For a layered circuit Gl (layers may use different
  primes) and a list of pairs (seed list σ, polynomial r), all seed lists fold with the same moduli msOf Gl Bd D N
  (fold_ms), and when the norms of the r's add up to at most N,
      Σ r(approximate circuit at σ) = nest (msOf Gl Bd D N) (Σ (fold at σ of r)(x))      (sum_fold),
  one nested reading of one sum, with no seed condition. The step is Fact 2.7 for a sum (sum_fact27).
    sumZ, sumN, sum_cong, sum_bound, sum_fact27    sums of congruences and of small values
    msOf, fold_ms                                  the moduli do not depend on the seeds
    sum_fold                                       the fold of the seed sum
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFoldA

namespace LibAccSumFold
open LibMod LibInt LibZp LibAccMultilin LibAccBMod LibAccEvalI LibAccGateI LibAccSubstI LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDepthSeed LibAccFold2 LibAccFoldI LibAccDepthBd LibAccDepth2 LibAccDegI LibAccNormI
  LibAccFoldStep LibAccFoldA LibAccTopMajC LibAccShortSize LibAccGoodMajor LibAccFqRounds LibAccModAmp

def sumZ {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: l => f x + sumZ f l

def sumN {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: l => f x + sumN f l

theorem sum_cong {α : Type} {M : Int} {f g : α → Int} (h : ∀ x, CongM M (f x) (g x)) :
    ∀ l : List α, CongM M (sumZ f l) (sumZ g l)
  | [] => cong_refl M 0
  | x :: l => cong_add (h x) (sum_cong h l)

theorem sum_bound {α : Type} {f : α → Int} {c : α → Nat}
    (h : ∀ x, ∃ a b : Nat, f x = Int.ofNat a - Int.ofNat b ∧ a + b ≤ c x) :
    ∀ l : List α, ∃ a b : Nat, sumZ f l = Int.ofNat a - Int.ofNat b ∧ a + b ≤ sumN c l
  | [] => ⟨0, 0, rfl, Nat.le_refl 0⟩
  | x :: l =>
    match h x, sum_bound h l with
    | ⟨a1, b1, h1, l1⟩, ⟨a2, b2, h2, l2⟩ => ⟨a1 + a2, b1 + b2, by
        show f x + sumZ f l = Int.ofNat a1 + Int.ofNat a2 - (Int.ofNat b1 + Int.ofNat b2)
        rw [h1, h2]; lib_int, by
        show a1 + a2 + (b1 + b2) ≤ c x + sumN c l
        rw [show a1 + a2 + (b1 + b2) = (a1 + b1) + (a2 + b2) by lib_nat]
        exact Nat.add_le_add l1 l2⟩

/-- **Fact 2.7 for a sum.** -/
theorem sum_fact27 {m : Nat} (hm : 0 < m) (j : Nat) {α : Type} (a : α → Nat → Int) (r : α → PolI)
    (h01 : ∀ x i, bmod m (a x i) = 0 ∨ bmod m (a x i) = 1) (l : List α)
    (hN : 2 * sumN (fun x => norm (r x)) l < sqNat m j) :
    bmod (sqNat m j) (sumZ (fun x => evalI (r x) (fun i => ampN j (a x i))) l) =
      sumZ (fun x => evalI (r x) (fun i => bmod m (a x i))) l := by
  have hM : 0 < sqNat m j := Nat.lt_of_le_of_lt (Nat.zero_le _) hN
  match sum_cong (fun x => evalI_cong (fun i => amp_cong hm j (a x i) (h01 x i)) (r x)) l with
  | ⟨t, ht⟩ =>
    rw [ht, bmod_add_mul hM]
    match sum_bound (fun x => evalI_bound (fun i => bmod m (a x i)) (h01 x) (r x)) l with
    | ⟨x, y, hxy, hle⟩ =>
      rw [hxy]
      exact bmod_small hM x y (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) hN)

/-- the moduli of the fold (top first); they do not depend on the seeds. -/
def msOf : GL → List (Nat × Nat) → Nat → Nat → List Nat
  | [], _, _, _ => []
  | (_, k, _, _) :: Gl, Bd, D, N =>
    sqNat (k + 1) (depth2 N) :: msOf Gl (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)

theorem fold_ms : ∀ (Gl : GL) (σ : List (List (List Nat))) (Bd : List (Nat × Nat)) (D N : Nat) (r : PolI),
    (foldB2 (layT Gl σ) Bd D N r).2 = msOf Gl Bd D N
  | [], _, _, _, _, _ => rfl
  | (gs, k, _, _) :: Gl, σ, Bd, D, N, r => by
    show sqNat (k + 1) (depth2 N) :: (foldB2 (layT Gl (tlS σ)) (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1))
      (N * aN (depth2 N) (hdB Bd).2 ^ D) (substI (fun i => ampI (depth2 N) (gQ k gs (hdS σ) i)) r)).2 = _
    rw [fold_ms Gl (tlS σ)]; rfl

theorem sumZ_map {α β : Type} (f : β → Int) (g : α → β) : ∀ l : List α, sumZ f (mapL g l) = sumZ (fun x => f (g x)) l
  | [] => rfl
  | x :: l => by show f (g x) + sumZ f (mapL g l) = _; rw [sumZ_map f g l]; rfl

theorem sumN_map {α β : Type} (f : β → Nat) (g : α → β) : ∀ l : List α, sumN f (mapL g l) = sumN (fun x => f (g x)) l
  | [] => rfl
  | x :: l => by show f (g x) + sumN f (mapL g l) = _; rw [sumN_map f g l]; rfl

theorem sumZ_congr {α : Type} {f g : α → Int} (h : ∀ x, f x = g x) : ∀ l : List α, sumZ f l = sumZ g l
  | [] => rfl
  | x :: l => by show f x + sumZ f l = g x + sumZ g l; rw [h x, sumZ_congr h l]

theorem sumN_le_mul {α : Type} {f g : α → Nat} (c : Nat) (h : ∀ x, f x ≤ g x * c) :
    ∀ l : List α, sumN f l ≤ sumN g l * c
  | [] => Nat.zero_le _
  | x :: l => by
    show f x + sumN f l ≤ (g x + sumN g l) * c
    refine Nat.le_trans (Nat.add_le_add (h x) (sumN_le_mul c h l)) (Nat.le_of_eq ?_)
    generalize g x = a; generalize sumN g l = b; lib_nat

theorem allP_map {α β : Type} (Q : β → Prop) (g : α → β) (P : α → Prop) (h : ∀ x, P x → Q (g x)) :
    ∀ l : List α, AllP P l → AllP Q (mapL g l)
  | [], _ => trivial
  | x :: l, ⟨h1, h2⟩ => ⟨h x h1, allP_map Q g P h l h2⟩

theorem sumN_le_mul_on {α : Type} {f g : α → Nat} (P : α → Prop) (c : Nat) (h : ∀ x, P x → f x ≤ g x * c) :
    ∀ l : List α, AllP P l → sumN f l ≤ sumN g l * c
  | [], _ => Nat.zero_le _
  | x :: l, ⟨h1, h2⟩ => by
    show f x + sumN f l ≤ (g x + sumN g l) * c
    refine Nat.le_trans (Nat.add_le_add (h x h1) (sumN_le_mul_on P c h l h2)) (Nat.le_of_eq ?_)
    generalize g x = a; generalize sumN g l = b; lib_nat

theorem allP_pt {α : Type} (P : α → Prop) : ∀ (l : List α), AllP P l → ∀ (f g : α → Int), (∀ x, P x → f x = g x) →
    sumZ f l = sumZ g l
  | [], _, _, _, _ => rfl
  | x :: l, ⟨h1, h2⟩, f, g, h => by
    show f x + sumZ f l = g x + sumZ g l; rw [h x h1, allP_pt P l h2 f g h]

/-- the step polynomial of one pair. -/
def stepP (N k : Nat) (gs : List LG) (p : List (List (List Nat)) × PolI) : List (List (List Nat)) × PolI :=
  (tlS p.1, substI (fun i => ampI (depth2 N) (gQ k gs (hdS p.1) i)) p.2)

/-- **The fold of the seed sum.** -/
theorem sum_fold (v : List Bool) : ∀ (Gl : GL) (Bd : List (Nat × Nat)) (D N : Nat)
    (ps : List (List (List (List Nat)) × PolI)), StatOK Gl →
    AllP (fun p => BdOK (layT Gl p.1) Bd ∧ degLe D p.2) ps → sumN (fun p => norm p.2) ps ≤ N →
    sumZ (fun p => evalI p.2 (ptL (valsTA v (layT Gl p.1)))) ps =
      nest (msOf Gl Bd D N) (sumZ (fun p => evalI (foldB2 (layT Gl p.1) Bd D N p.2).1 (ptL v)) ps)
  | [], _, _, _, _, _, _, _ => rfl
  | (gs, k, n, t) :: Gl, Bd, D, N, ps, ⟨⟨hk, hp, hg⟩, hS⟩, hA, hn => by
    have hm2 : 2 ≤ k + 1 := Nat.succ_le_succ hk
    have hm : 0 < k + 1 := Nat.zero_lt_succ k
    have ih := sum_fold v Gl (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)
      (mapL (stepP N k gs) ps) hS
      (allP_map _ (stepP N k gs) (fun p => BdOK (layT ((gs, k, n, t) :: Gl) p.1) Bd ∧ degLe D p.2)
        (fun p ⟨⟨⟨_, hQ⟩, hBT⟩, hd⟩ => ⟨hBT, degLe_foldI (depth2 N) (gQ k gs (hdS p.1)) (fun i => (hQ i).1) p.2 hd⟩) ps hA)
      (by
        rw [sumN_map]
        refine Nat.le_trans (sumN_le_mul_on (f := fun p => norm (stepP N k gs p).2) (g := fun p => norm p.2)
          (fun p => BdOK (layT ((gs, k, n, t) :: Gl) p.1) Bd ∧ degLe D p.2) (aN (depth2 N) (hdB Bd).2 ^ D)
          (fun p ⟨⟨⟨hB, hQ⟩, _⟩, hd⟩ => norm_foldI (depth2 N) (gQ k gs (hdS p.1)) hB (fun i => (hQ i).2) p.2 hd) ps hA)
          (Nat.mul_le_mul_right _ hn))
    have hN : 2 * sumN (fun p => norm p.2) ps < sqNat (k + 1) (depth2 N) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hn) (fold_depth2 hm2 N)
    have hval := fun p : List (List (List Nat)) × PolI =>
      gQ_valA hk hp gs (hdS p.1) (valsTA v (layT Gl (tlS p.1))) hg
    have h01 : ∀ (p : List (List (List Nat)) × PolI) i,
        bmod (k + 1) (evalI (gQ k gs (hdS p.1) i) (ptL (valsTA v (layT Gl (tlS p.1))))) = 0 ∨
        bmod (k + 1) (evalI (gQ k gs (hdS p.1) i) (ptL (valsTA v (layT Gl (tlS p.1))))) = 1 := fun p i => by
      rw [hval p i]; exact ptL_01 _ i
    have hf := sum_fact27 hm (depth2 N) (fun p i => evalI (gQ k gs (hdS p.1) i) (ptL (valsTA v (layT Gl (tlS p.1)))))
      (fun p => p.2) h01 ps hN
    show sumZ (fun p => evalI p.2 (ptL (evLayerA k (hdS p.1) (valsTA v (layT Gl (tlS p.1))) gs))) ps =
      bmod (sqNat (k + 1) (depth2 N)) (nest (msOf Gl (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D))
        (sumZ (fun p => evalI (foldB2 (layT Gl (stepP N k gs p).1) (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1))
          (N * aN (depth2 N) (hdB Bd).2 ^ D) (stepP N k gs p).2).1 (ptL v)) ps))
    rw [← sumZ_map (fun q => evalI (foldB2 (layT Gl q.1) (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1))
      (N * aN (depth2 N) (hdB Bd).2 ^ D) q.2).1 (ptL v)) (stepP N k gs) ps, ← ih, sumZ_map]
    have e1 : sumZ (fun p => evalI (stepP N k gs p).2 (ptL (valsTA v (layT Gl (stepP N k gs p).1)))) ps =
        sumZ (fun p => evalI p.2 (fun i => ampN (depth2 N)
          (evalI (gQ k gs (hdS p.1) i) (ptL (valsTA v (layT Gl (tlS p.1))))))) ps :=
      sumZ_congr (fun p => by
        show evalI (substI (fun i => ampI (depth2 N) (gQ k gs (hdS p.1) i)) p.2) (ptL (valsTA v (layT Gl (tlS p.1)))) = _
        rw [evalI_substI]; exact evalI_congr (fun i => evalI_ampI _ _ _) _) ps
    rw [e1, hf]
    exact sumZ_congr (fun p => (evalI_congr (hval p) p.2).symm) ps

end LibAccSumFold

#print axioms LibAccSumFold.sum_cong
#print axioms LibAccSumFold.sum_bound
#print axioms LibAccSumFold.sum_fact27
#print axioms LibAccSumFold.fold_ms
#print axioms LibAccSumFold.sumZ_map
#print axioms LibAccSumFold.sumN_map
#print axioms LibAccSumFold.sumZ_congr
#print axioms LibAccSumFold.sumN_le_mul
#print axioms LibAccSumFold.sumN_le_mul_on
#print axioms LibAccSumFold.allP_map
#print axioms LibAccSumFold.allP_pt
#print axioms LibAccSumFold.sum_fold
