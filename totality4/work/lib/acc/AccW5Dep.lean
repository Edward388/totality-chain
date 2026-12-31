/-
  lib/acc/AccW5Dep.lean — T46 shared library, P vs NP cell 5' (round 1589, route F8' step 2). Every reachability bit
  of W5-STCONN depends on every edge of every middle layer: for a, b, c, d < 5 and a layer k + 1 with k + 3 <= n, the
  graph that swaps a and c on layer k, has only the edge (c, d) on layer k + 1, swaps d and b on layer k + 2 and is the
  identity elsewhere has reachability a -> b equal to that edge (rch_full). So in a layered circuit for W5 the
  dependence cone of each of the 25 outputs contains all 25 (n - 2) middle inputs (dep_full), the input of the
  dependence counting of route F8'. Tools: xq (a graph given layer by layer), ed_xq, step_fun (a layer that is a map),
  step_edge (a layer with one edge), run_id (identity layers), sw (a transposition of 5 points).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Wire
namespace LibAccW5Dep
set_option autoImplicit false
open LibMod (md dv beq_self)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDepGen (Lay)
open LibAccW5Par (strip lastK okC md_kj dv_kj beq_ne)
open LibAccW5Reach (rch ed orN orN_pick orN_congr lt25)
open LibAccW5Split (bI lt_of_mul fv tf)
open LibAccW5SplitG (layG upG CompG)
open LibAccNatListCnt (beq_symm)
open LibAccW5Wire (beq_add_r)

/-- a graph given layer by layer: P j c d is the edge c -> d of layer j. -/
def xq (P : Nat → Nat → Nat → Bool) (s : Nat) : Bool := P (dv 25 s) (dv 5 (md 25 s)) (md 5 (md 25 s))

theorem ed_xq (P : Nat → Nat → Nat → Bool) (j c d : Nat) (hc : c < 5) (hd : d < 5) : ed (xq P) j c d = P j c d := by
  show xq P (25 * j + 5 * c + d) = _
  rw [Nat.add_assoc]
  unfold xq
  rw [dv_kj 25 j _ (lt25 c d hc hd), md_kj 25 j _ (lt25 c d hc hd), dv_kj 5 c d hd, md_kj 5 c d hd]

/-- a layer that is the map f moves a one-vertex state u to f u. -/
theorem step_fun (x : Nat → Bool) (m a u : Nat) (e : Bool) (f : Nat → Nat) (hu : u < 5)
    (hs : ∀ c, c < 5 → rch x m a c = (Nat.beq u c && e))
    (hl : ∀ c d, c < 5 → d < 5 → ed x m c d = Nat.beq (f c) d) :
    ∀ d, d < 5 → rch x (m + 1) a d = (Nat.beq (f u) d && e) := by
  intro d hd
  show orN (fun c => rch x m a c && ed x m c d) 5 = _
  rw [orN_congr _ (fun c => (Nat.beq (f c) d && e) && Nat.beq c u) 5 (fun c hc => by
    rw [hs c hc, hl c d hc hd, beq_symm u c]
    cases Nat.beq c u <;> cases Nat.beq (f c) d <;> cases e <;> rfl)]
  exact orN_pick (fun c => Nat.beq (f c) d && e) u 5 hu

/-- a layer with the single edge (u, v) of value e moves the state u to v, times e. -/
theorem step_edge (x : Nat → Bool) (m a u v : Nat) (e : Bool) (hu : u < 5)
    (hs : ∀ c, c < 5 → rch x m a c = Nat.beq u c)
    (hl : ∀ c d, c < 5 → d < 5 → ed x m c d = cond (Nat.beq (5 * c + d) (5 * u + v)) e false) :
    ∀ d, d < 5 → rch x (m + 1) a d = (Nat.beq v d && e) := by
  intro d hd
  show orN (fun c => rch x m a c && ed x m c d) 5 = _
  rw [orN_congr _ (fun c => cond (Nat.beq (5 * c + d) (5 * u + v)) e false && Nat.beq c u) 5 (fun c hc => by
    rw [hs c hc, hl c d hc hd, beq_symm u c]
    cases Nat.beq c u <;> cases cond (Nat.beq (5 * c + d) (5 * u + v)) e false <;> rfl)]
  rw [orN_pick (fun c => cond (Nat.beq (5 * c + d) (5 * u + v)) e false) u 5 hu]
  show cond (Nat.beq (5 * u + d) (5 * u + v)) e false = _
  rw [Nat.add_comm (5 * u) d, Nat.add_comm (5 * u) v, beq_add_r d v (5 * u), beq_symm d v]
  cases Nat.beq v d <;> cases e <;> rfl

/-- identity layers keep the state. -/
theorem run_id (x : Nat → Bool) (a u : Nat) (e : Bool) (hu : u < 5) (p : Nat)
    (hid : ∀ j c d, p ≤ j → c < 5 → d < 5 → ed x j c d = Nat.beq c d)
    (hs : ∀ c, c < 5 → rch x p a c = (Nat.beq u c && e)) :
    ∀ k c, c < 5 → rch x (p + k) a c = (Nat.beq u c && e)
  | 0, c, hc => hs c hc
  | k + 1, c, hc =>
    step_fun x (p + k) a u e (fun c => c) hu (run_id x a u e hu p hid hs k)
      (fun c d hc hd => hid (p + k) c d (Nat.le_add_right p k) hc hd) c hc

/-- the transposition of p and q. -/
def sw (p q u : Nat) : Nat := cond (Nat.beq u p) q (cond (Nat.beq u q) p u)

/-- the test graph: identity, swap (a c) on layer k, edge (c, d) on layer k + 1, swap (d b) on layer k + 2. -/
def tg (k a b c d : Nat) (e : Bool) (j u v : Nat) : Bool :=
  cond (Nat.beq j k) (Nat.beq (sw a c u) v)
    (cond (Nat.beq j (k + 1)) (cond (Nat.beq (5 * u + v) (5 * c + d)) e false)
      (cond (Nat.beq j (k + 2)) (Nat.beq (sw d b u) v) (Nat.beq u v)))

/-- **rch_full**: reachability a -> b over n >= k + 3 layers of the test graph equals the edge (c, d). -/
theorem rch_full (n k a b c d : Nat) (e : Bool) (hn : k + 3 ≤ n) (ha : a < 5) (hb : b < 5) (hc : c < 5) (hd : d < 5) :
    rch (xq (tg k a b c d e)) n a b = e := by
  have hk : ∀ c' d', c' < 5 → d' < 5 → ed (xq (tg k a b c d e)) k c' d' = Nat.beq (sw a c c') d' := fun c' d' h1 h2 => by
    rw [ed_xq _ k c' d' h1 h2]; unfold tg; rw [beq_self]; rfl
  have hk1 : ∀ c' d', c' < 5 → d' < 5 → ed (xq (tg k a b c d e)) (k + 1) c' d' = cond (Nat.beq (5 * c' + d') (5 * c + d)) e false :=
    fun c' d' h1 h2 => by
      rw [ed_xq _ (k + 1) c' d' h1 h2]; unfold tg
      rw [beq_ne (Nat.ne_of_gt (Nat.lt_succ_self k)), beq_self]; rfl
  have hk2 : ∀ c' d', c' < 5 → d' < 5 → ed (xq (tg k a b c d e)) (k + 2) c' d' = Nat.beq (sw d b c') d' :=
    fun c' d' h1 h2 => by
      rw [ed_xq _ (k + 2) c' d' h1 h2]; unfold tg
      rw [beq_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_succ (k + 1)))), beq_ne (Nat.ne_of_gt (Nat.lt_succ_self (k + 1))), beq_self]; rfl
  have hlow : ∀ j c' d', j < k → c' < 5 → d' < 5 → ed (xq (tg k a b c d e)) j c' d' = Nat.beq c' d' := fun j c' d' hj h1 h2 => by
    rw [ed_xq _ j c' d' h1 h2]; unfold tg
    rw [beq_ne (Nat.ne_of_lt hj), beq_ne (Nat.ne_of_lt (Nat.lt_trans hj (Nat.lt_succ_self k))),
      beq_ne (Nat.ne_of_lt (Nat.lt_trans hj (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_succ (k + 1)))))]; rfl
  have hhigh : ∀ j c' d', k + 3 ≤ j → c' < 5 → d' < 5 → ed (xq (tg k a b c d e)) j c' d' = Nat.beq c' d' := fun j c' d' hj h1 h2 => by
    rw [ed_xq _ j c' d' h1 h2]; unfold tg
    have h2' : k + 2 < j := hj
    have h1' : k + 1 < j := Nat.lt_trans (Nat.lt_succ_self (k + 1)) h2'
    have h0' : k < j := Nat.lt_trans (Nat.lt_succ_self k) h1'
    rw [beq_ne (Nat.ne_of_gt h0'), beq_ne (Nat.ne_of_gt h1'), beq_ne (Nat.ne_of_gt h2')]; rfl
  -- layers 0 .. k - 1: identity
  have s0 : ∀ m, m ≤ k → ∀ c', c' < 5 → rch (xq (tg k a b c d e)) m a c' = (Nat.beq a c' && true) := by
    intro m
    induction m with
    | zero => intro _ c' _; show Nat.beq a c' = (Nat.beq a c' && true); cases Nat.beq a c' <;> rfl
    | succ m ih =>
      intro hm c' hc'
      exact step_fun _ m a a true (fun u => u) ha (ih (Nat.le_of_lt hm)) (fun u v h1 h2 => hlow m u v hm h1 h2) c' hc'
  have s1 := step_fun _ k a a true (sw a c) ha (s0 k (Nat.le_refl k)) hk
  have e1 : sw a c a = c := by show cond (Nat.beq a a) c _ = c; rw [beq_self]; rfl
  rw [e1] at s1
  have s1' : ∀ c', c' < 5 → rch (xq (tg k a b c d e)) (k + 1) a c' = Nat.beq c c' := fun c' hc' => by
    rw [s1 c' hc']; cases Nat.beq c c' <;> rfl
  have s2 := step_edge _ (k + 1) a c d e hc s1' hk1
  have s3 := step_fun _ (k + 2) a d e (sw d b) hd s2 hk2
  have e3 : sw d b d = b := by show cond (Nat.beq d d) b _ = b; rw [beq_self]; rfl
  rw [e3] at s3
  match Nat.le.dest hn with
  | ⟨r, hr⟩ =>
    have s4 := run_id _ a b e hb (k + 3) (fun j u v hj h1 h2 => hhigh j u v hj h1 h2) s3 r b hb
    rw [hr, beq_self] at s4
    rw [s4]
    cases e <;> rfl

/-- the two test graphs (edge (c, d) on or off) differ only at the input 25 (k + 1) + 5 c + d. -/
theorem tg_diff (k a b c d : Nat) : ∀ s, xq (tg k a b c d true) s = xq (tg k a b c d false) s ∨ s = 25 * (k + 1) + (5 * c + d) := by
  intro s
  have sp := LibMod.spec 25 s
  have sp2 := LibMod.spec 5 (md 25 s)
  unfold xq tg
  generalize dv 5 (md 25 s) = u at sp2 ⊢
  generalize md 5 (md 25 s) = v at sp2 ⊢
  generalize md 25 s = g at sp sp2 ⊢
  generalize dv 25 s = j at sp ⊢
  cases h0 : Nat.beq j k with
  | true => exact Or.inl rfl
  | false =>
    cases h1 : Nat.beq j (k + 1) with
    | false => exact Or.inl rfl
    | true =>
      cases h2 : Nat.beq (5 * u + v) (5 * c + d) with
      | false => exact Or.inl rfl
      | true =>
        refine Or.inr ?_
        rw [sp, LibMod.beq_true h1, sp2, LibMod.beq_true h2]

/-- **dep_full**: in any layered circuit for W5 on n >= k + 3 layers, output (a, b) is 1 on one test graph and 0 on
    the other, and the two inputs differ only at the edge (c, d) of layer k + 1. -/
theorem dep_full (L : List Lay) (n k a b c d : Nat) (hn : k + 3 ≤ n) (ha : a < 5) (hb : b < 5) (hc : c < 5) (hd : d < 5)
    (hcomp : ∀ (x : Nat → Bool) (p q : Nat), p < 5 → q < 5 → upG L (fun t => bI (x t)) (5 * p + q) = bI (rch x n p q)) :
    upG L (fun s => bI (xq (tg k a b c d true) s)) (5 * a + b) = 1 ∧
    upG L (fun s => bI (xq (tg k a b c d false) s)) (5 * a + b) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [hcomp _ a b ha hb, rch_full n k a b c d true hn ha hb hc hd]; rfl
  · rw [hcomp _ a b ha hb, rch_full n k a b c d false hn ha hb hc hd]; rfl

end LibAccW5Dep
#print axioms LibAccW5Dep.ed_xq
#print axioms LibAccW5Dep.step_fun
#print axioms LibAccW5Dep.step_edge
#print axioms LibAccW5Dep.run_id
#print axioms LibAccW5Dep.rch_full
#print axioms LibAccW5Dep.tg_diff
#print axioms LibAccW5Dep.dep_full
