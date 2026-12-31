/-
  lib/acc/AccW5Sub.lean — T46 shared library, P vs NP cell 5' (round 1532, S5-d route P3b). Projections of width-5
  reachability. A projection sends every edge bit t of W5-STCONN to a constant cv t (when cst t) or to an input z (ix t)
  of a new input vector z of length N (xP). Negations are not needed: the new inputs may be given in both polarities
  (z (2 i) = y i, z (2 i + 1) = !y i), as in ip_proj of AccW5Ip. sub_comp: a CompG circuit for n + 2 layers gives, for
  every projection, a layered circuit on the N inputs z with the same depth, at most as many wires (sub_wl: merging
  inputs and dropping constants never adds a nonzero weight) and gates in G, computing reachability of xP z, provided
  G is closed under shifting the sum by a constant (sub_layer: the constants enter as the shift c i of gate i).
  accG_shift: the ACC gate class AccG M (M > 0) is closed under shifts.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5SplitG
namespace LibAccW5Sub
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDepGen (Lay)
open LibAccW5Par (nz wl strip lastK okC)
open LibAccW5Split (len wC bI)
open LibAccW5SplitG (layG upG upG_congr CompG gok AccG)
open LibAccW5Reach (rch)
open LibAccSig3NLogN (gsum_add)
open LibAccHashAvg (gsum_zero gsum_le)
open LibAccHashSum (gsum_swap gsum_pt)
open LibAccW65Sum (gs_mulr)

theorem nz_add (a b : Nat) : nz (a + b) ≤ nz a + nz b := by
  cases a with
  | zero => rw [Nat.zero_add]; exact Nat.le_add_left _ _
  | succ a =>
    cases b with
    | zero => exact Nat.le_add_right _ _
    | succ b => exact Nat.le_add_right _ _

theorem nz_gsum (f : Nat → Nat) : ∀ R, nz (gsum f R) ≤ gsum (fun t => nz (f t)) R
  | 0 => Nat.le_refl 0
  | R + 1 => Nat.le_trans (nz_add _ _) (Nat.add_le_add_right (nz_gsum f R) _)

/-- the projection of the edge bits: constant cv t when cst t, else the input z (ix t). -/
def xP (cst cv : Nat → Bool) (ix : Nat → Nat) (z : Nat → Bool) (t : Nat) : Bool := cond (cst t) (cv t) (z (ix t))

/-- the merged weights of gate i on the new inputs and the constant shift of gate i. -/
def wS (cst : Nat → Bool) (ix : Nat → Nat) (R : Nat) (w : Nat → Nat → Nat) (i j : Nat) : Nat :=
  gsum (fun t => cond (cst t) 0 (cond (Nat.beq (ix t) j) (w i t) 0)) R

def cS (cst cv : Nat → Bool) (R : Nat) (w : Nat → Nat → Nat) (i : Nat) : Nat :=
  gsum (fun t => cond (cst t) (w i t * bI (cv t)) 0) R

theorem pt_term (cst cv : Nat → Bool) (ix : Nat → Nat) (z : Nat → Bool) (N : Nat) (wt : Nat) (t : Nat)
    (hix : cst t = false → ix t < N) :
    cond (cst t) (wt * bI (cv t)) 0 + gsum (fun j => cond (cst t) 0 (cond (Nat.beq (ix t) j) wt 0) * bI (z j)) N
      = wt * bI (xP cst cv ix z t) := by
  unfold xP
  cases e : cst t
  · show 0 + gsum (fun j => cond (Nat.beq (ix t) j) wt 0 * bI (z j)) N = wt * bI (z (ix t))
    rw [Nat.zero_add, gsum_congr _ (fun j => cond (Nat.beq (ix t) j) (wt * bI (z j)) 0) N
      (fun j _ => by
        cases Nat.beq (ix t) j with
        | false => exact Nat.zero_mul _
        | true => rfl)]
    exact gsum_pt (fun j => wt * bI (z j)) (ix t) N (hix e)
  · show wt * bI (cv t) + gsum (fun j => 0 * bI (z j)) N = wt * bI (cv t)
    rw [gsum_congr _ (fun _ => 0) N (fun j _ => Nat.zero_mul _), gsum_zero]
    rfl

/-- the substituted first layer: sum over the new inputs plus the shift equals the old sum. -/
theorem sub_sum (cst cv : Nat → Bool) (ix : Nat → Nat) (z : Nat → Bool) (N R : Nat) (w : Nat → Nat → Nat) (i : Nat)
    (hix : ∀ t, t < R → cst t = false → ix t < N) :
    gsum (fun j => wS cst ix R w i j * bI (z j)) N + cS cst cv R w i
      = gsum (fun t => w i t * bI (xP cst cv ix z t)) R := by
  unfold wS cS
  rw [gsum_congr _ (fun j => gsum (fun t => cond (cst t) 0 (cond (Nat.beq (ix t) j) (w i t) 0) * bI (z j)) R) N
    (fun j _ => (gs_mulr _ _ R).symm), gsum_swap, Nat.add_comm, ← gsum_add]
  exact gsum_congr _ _ R (fun t ht => pt_term cst cv ix z N (w i t) t (hix t ht))

theorem nz_cond (b : Bool) (a : Nat) : nz (cond b a 0) = cond b (nz a) 0 := by cases b <;> rfl

/-- merging and dropping inputs never adds a nonzero weight. -/
theorem sub_wl (cst : Nat → Bool) (ix : Nat → Nat) (N R K : Nat) (w h : Nat → Nat → Nat) (h' : Nat → Nat → Nat)
    (hix : ∀ t, t < R → cst t = false → ix t < N) : wl K (N, wS cst ix R w, h') ≤ wl K (R, w, h) := by
  show gsum (fun i => gsum (fun j => nz (wS cst ix R w i j)) N) K ≤ gsum (fun i => gsum (fun t => nz (w i t)) R) K
  refine gsum_le _ _ K (fun i _ => ?_)
  refine Nat.le_trans (gsum_le _ (fun j => gsum (fun t => nz (cond (cst t) 0 (cond (Nat.beq (ix t) j) (w i t) 0))) R) N
    (fun j _ => nz_gsum _ R)) ?_
  rw [gsum_swap]
  refine gsum_le _ _ R (fun t ht => ?_)
  cases e : cst t
  · show gsum (fun j => nz (cond (Nat.beq (ix t) j) (w i t) 0)) N ≤ nz (w i t)
    rw [gsum_congr _ (fun j => cond (Nat.beq (ix t) j) (nz (w i t)) 0) N (fun j _ => nz_cond _ _),
      gsum_pt (fun _ => nz (w i t)) (ix t) N (hix t ht e)]
    exact Nat.le_refl _
  · show gsum (fun _ => 0) N ≤ nz (w i t)
    rw [gsum_zero]
    exact Nat.zero_le _

/-- the substituted first layer computes the old first layer on the projected input. -/
theorem sub_layer (cst cv : Nat → Bool) (ix : Nat → Nat) (z : Nat → Bool) (N R : Nat) (w h : Nat → Nat → Nat)
    (hix : ∀ t, t < R → cst t = false → ix t < N) (i : Nat) :
    layG N (wS cst ix R w) (fun i s => h i (s + cS cst cv R w i)) (fun j => bI (z j)) i
      = layG R w h (fun t => bI (xP cst cv ix z t)) i := by
  show h i (gsum (fun j => wS cst ix R w i j * bI (z j)) N + cS cst cv R w i)
    = h i (gsum (fun t => w i t * bI (xP cst cv ix z t)) R)
  rw [sub_sum cst cv ix z N R w i hix]

theorem beq_add0 (s c : Nat) : Nat.beq (s + c) 0 = (Nat.beq s 0 && Nat.beq c 0) := by
  cases s <;> cases c <;> rfl

/-- ACC gates stay ACC gates when the sum is shifted by a constant. -/
theorem accG_shift (M : Nat) (hM : 0 < M) (h : Nat → Nat) (c : Nat) (hh : AccG M h) : AccG M (fun s => h (s + c)) :=
  match hh with
  | ⟨g, hg⟩ => ⟨fun r b => g (md M (r + c)) (b && Nat.beq c 0), fun s => by
      show h (s + c) = g (md M (md M s + c)) (Nat.beq s 0 && Nat.beq c 0)
      rw [hg (s + c), LibMod.md_add_l hM, beq_add0]⟩

theorem not_one (n : Nat) (h : 25 * (n + 2) = 25) : False := by
  have h50 : 50 ≤ 25 * (n + 2) := Nat.le_add_left 50 (25 * n)
  rw [h] at h50
  exact absurd h50 (by decide)

/-- **sub_comp**: a CompG circuit for W5-STCONN on n + 2 layers gives, for every projection to N inputs, a circuit
    on those inputs with the same depth bound, at most as many wires and gates in G, computing the projected
    reachability bits. -/
theorem sub_comp (G : (Nat → Nat) → Prop) (hsh : ∀ h c, G h → G (fun s => h (s + c))) (n D W N : Nat) (hN : 0 < N)
    (hC : CompG G (n + 2) D W) (cst cv : Nat → Bool) (ix : Nat → Nat)
    (hix : ∀ t, t < 25 * (n + 2) → cst t = false → ix t < N) :
    ∃ L : List (Lay × Nat), okC N L ∧ lastK N L = 25 ∧ len L ≤ D ∧ wC L ≤ W ∧ gok G L ∧
      ∀ (z : Nat → Bool) (c d : Nat), c < 5 → d < 5 →
        upG (strip L) (fun j => bI (z j)) (5 * c + d) = bI (rch (xP cst cv ix z) (n + 2) c d) :=
  match hC with
  | ⟨[], _, h2, _, _, _, _⟩ => absurd h2 (fun e => not_one n e)
  | ⟨((R, w, h), K) :: L, h1, h2, h3, h4, h5, h6⟩ =>
    have hixR : ∀ t, t < R → cst t = false → ix t < N := fun t ht => hix t (Nat.lt_of_lt_of_le ht h1.2.1)
    ⟨((N, wS cst ix R w, fun i s => h i (s + cS cst cv R w i)), K) :: L, ⟨hN, Nat.le_refl N, h1.2.2⟩, h2, h3,
      Nat.le_trans (Nat.add_le_add_right (sub_wl cst ix N R K w h _ hixR) (wC L)) h4,
      ⟨fun i hi => hsh (h i) (cS cst cv R w i) (h5.1 i hi), h5.2⟩,
      fun z c d hc hd => by
        rw [← h6 (xP cst cv ix z) c d hc hd]
        exact upG_congr (strip L) _ _ (sub_layer cst cv ix z N R w h hixR) (5 * c + d)⟩

/-- the ACC case. -/
theorem sub_compAcc (M : Nat) (hM : 0 < M) (n D W N : Nat) (hN : 0 < N) (hC : CompG (AccG M) (n + 2) D W)
    (cst cv : Nat → Bool) (ix : Nat → Nat) (hix : ∀ t, t < 25 * (n + 2) → cst t = false → ix t < N) :
    ∃ L : List (Lay × Nat), okC N L ∧ lastK N L = 25 ∧ len L ≤ D ∧ wC L ≤ W ∧ gok (AccG M) L ∧
      ∀ (z : Nat → Bool) (c d : Nat), c < 5 → d < 5 →
        upG (strip L) (fun j => bI (z j)) (5 * c + d) = bI (rch (xP cst cv ix z) (n + 2) c d) :=
  sub_comp (AccG M) (fun h c hh => accG_shift M hM h c hh) n D W N hN hC cst cv ix hix

end LibAccW5Sub

#print axioms LibAccW5Sub.nz_add
#print axioms LibAccW5Sub.nz_gsum
#print axioms LibAccW5Sub.pt_term
#print axioms LibAccW5Sub.sub_sum
#print axioms LibAccW5Sub.nz_cond
#print axioms LibAccW5Sub.sub_wl
#print axioms LibAccW5Sub.sub_layer
#print axioms LibAccW5Sub.beq_add0
#print axioms LibAccW5Sub.accG_shift
#print axioms LibAccW5Sub.not_one
#print axioms LibAccW5Sub.sub_comp
#print axioms LibAccW5Sub.sub_compAcc
