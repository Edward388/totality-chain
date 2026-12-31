/-
  lib/acc/AccW5Wire.lean — T46 shared library, P vs NP cell 5' (round 1588, route F8' step 1). Every edge bit of
  W5-STCONN is read: for an n-layer width-5 graph and any edge (a, b) of layer l, the graph xe that is the identity
  on every other layer and has only the edge (a, b) on layer l has rch xe n a b = the value of that edge (rch_xe).
  So in a layered circuit of the exact-sum model computing the 25 reachability bits (CompG G n D W, any gate class G)
  every input t < 25 n has a nonzero first-layer weight (col_nz), and the circuit has at least 25 n wires once
  n >= 2 (wire_lin). This is the base count of route F8' (wire counting for W5); for n = 1 the empty circuit works.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5SplitG
import lib.acc.AccHashAvg
import lib.acc.AccNatListCnt
import lib.acc.AccDep3Wire
namespace LibAccW5Wire
set_option autoImplicit false
open LibMod (md dv)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDepGen (Lay)
open LibAccW5Par (strip lastK okC md_kj dv_kj beq_ne nz wl)
open LibAccW5Reach (rch ed orN orN_pick orN_congr lt25)
open LibAccW5Split (len wC bI lt_of_mul fv tf)
open LibAccW5SplitG (layG upG upG_congr upBG CompG)
open LibAccHashSum (gsum_swap)
open LibAccHashCnt (gsum_const)
open LibAccHashAvg (gsum_le)
open LibAccNatListCnt (beq_symm)
open LibAccDep3Wire (gsum_eq0)
open LibMod (beq_self)

/-- the identity graph except layer l, which has only the edge with code g = 5 a + b, of value e. -/
def xe (l g : Nat) (e : Bool) (s : Nat) : Bool :=
  cond (Nat.beq (dv 25 s) l) (cond (Nat.beq (md 25 s) g) e false) (Nat.beq (dv 5 (md 25 s)) (md 5 (md 25 s)))

theorem beq_add_r (c b : Nat) : ∀ k : Nat, Nat.beq (c + k) (b + k) = Nat.beq c b
  | 0 => rfl
  | k + 1 => beq_add_r c b k

theorem ed_xe (l g : Nat) (e : Bool) (j c d : Nat) (hc : c < 5) (hd : d < 5) :
    ed (xe l g e) j c d = cond (Nat.beq j l) (cond (Nat.beq (5 * c + d) g) e false) (Nat.beq c d) := by
  show xe l g e (25 * j + 5 * c + d) = _
  rw [Nat.add_assoc]
  unfold xe
  rw [dv_kj 25 j _ (lt25 c d hc hd), md_kj 25 j _ (lt25 c d hc hd), dv_kj 5 c d hd, md_kj 5 c d hd]

/-- below layer l the graph is the identity. -/
theorem rch_low (l g : Nat) (e : Bool) (a : Nat) : ∀ m, m ≤ l → ∀ c, c < 5 → rch (xe l g e) m a c = Nat.beq a c
  | 0, _, _, _ => rfl
  | m + 1, hm, c, hc => by
    show orN (fun c' => rch (xe l g e) m a c' && ed (xe l g e) m c' c) 5 = Nat.beq a c
    have hne : Nat.beq m l = false := beq_ne (Nat.ne_of_lt hm)
    rw [orN_congr _ (fun c' => Nat.beq a c' && Nat.beq c' c) 5 (fun c' hc' => by
      rw [rch_low l g e a m (Nat.le_of_lt hm) c' hc', ed_xe l g e m c' c hc' hc, hne]; rfl)]
    exact orN_pick (fun c' => Nat.beq a c') c 5 hc

/-- just above layer l only the edge (a, b) survives. -/
theorem rch_on (l a b : Nat) (e : Bool) (ha : a < 5) (c : Nat) (hc : c < 5) :
    rch (xe l (5 * a + b) e) (l + 1) a c = cond (Nat.beq c b) e false := by
  show orN (fun c' => rch (xe l (5 * a + b) e) l a c' && ed (xe l (5 * a + b) e) l c' c) 5 = _
  rw [orN_congr _ (fun c' => cond (Nat.beq (5 * c' + c) (5 * a + b)) e false && Nat.beq c' a) 5 (fun c' hc' => by
    rw [rch_low l _ e a l (Nat.le_refl l) c' hc', ed_xe l _ e l c' c hc' hc, beq_self l, beq_symm a c']
    show (Nat.beq c' a && cond (Nat.beq (5 * c' + c) (5 * a + b)) e false) = _
    cases Nat.beq c' a <;> cases cond (Nat.beq (5 * c' + c) (5 * a + b)) e false <;> rfl)]
  rw [orN_pick (fun c' => cond (Nat.beq (5 * c' + c) (5 * a + b)) e false) a 5 ha]
  show cond (Nat.beq (5 * a + c) (5 * a + b)) e false = _
  rw [Nat.add_comm (5 * a) c, Nat.add_comm (5 * a) b, beq_add_r c b (5 * a)]

/-- above layer l the graph is the identity again. -/
theorem rch_high (l a b : Nat) (e : Bool) (ha : a < 5) : ∀ k c, c < 5 →
    rch (xe l (5 * a + b) e) (l + 1 + k) a c = cond (Nat.beq c b) e false
  | 0, c, hc => rch_on l a b e ha c hc
  | k + 1, c, hc => by
    show orN (fun c' => rch (xe l (5 * a + b) e) (l + 1 + k) a c' && ed (xe l (5 * a + b) e) (l + 1 + k) c' c) 5 = _
    have hne : Nat.beq (l + 1 + k) l = false :=
      beq_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self l) (Nat.le_add_right (l + 1) k)))
    rw [orN_congr _ (fun c' => cond (Nat.beq c' b) e false && Nat.beq c' c) 5 (fun c' hc' => by
      rw [rch_high l a b e ha k c' hc', ed_xe l _ e (l + 1 + k) c' c hc' hc, hne]; rfl)]
    exact orN_pick (fun c' => cond (Nat.beq c' b) e false) c 5 hc

/-- **rch_xe**: reachability from a to b over n > l layers reads exactly the edge (a, b) of layer l. -/
theorem rch_xe (n l a b : Nat) (e : Bool) (hl : l < n) (ha : a < 5) (hb : b < 5) :
    rch (xe l (5 * a + b) e) n a b = e := by
  match Nat.le.dest hl with
  | ⟨k, hk⟩ =>
    rw [← hk, rch_high l a b e ha k b hb, beq_self b]
    rfl

theorem xe_diff (l g t : Nat) (ht : t = 25 * l + g) : ∀ s, xe l g true s = xe l g false s ∨ s = t := by
  intro s
  unfold xe
  cases h1 : Nat.beq (dv 25 s) l with
  | false => exact Or.inl rfl
  | true =>
    cases h2 : Nat.beq (md 25 s) g with
    | false => exact Or.inl rfl
    | true =>
      have sp := LibMod.spec 25 s
      rw [LibMod.beq_true h1, LibMod.beq_true h2] at sp
      exact Or.inr (sp.trans ht.symm)

theorem nz_zero (a : Nat) (h : nz a = 0) : a = 0 := by
  cases a with
  | zero => rfl
  | succ k => exact Nat.noConfusion h

/-- a first layer with no weight on input t cannot tell inputs that differ only at t. -/
theorem lay_agree (R K : Nat) (w h : Nat → Nat → Nat) (v v' : Nat → Nat) (t : Nat)
    (hd : ∀ s, v s = v' s ∨ s = t) (hz : R ≤ t ∨ ∀ i, i < K → w i t = 0) :
    ∀ i, i < K → layG R w h v i = layG R w h v' i := by
  intro i hi
  show h i (gsum (fun s => w i s * v s) R) = h i (gsum (fun s => w i s * v' s) R)
  rw [gsum_congr (fun s => w i s * v s) (fun s => w i s * v' s) R (fun s hs => by
    cases hd s with
    | inl e => rw [e]
    | inr e =>
      cases hz with
      | inl hR =>
        rw [e] at hs
        exact absurd hs (Nat.not_lt_of_le hR)
      | inr hw => rw [e, hw i hi, Nat.zero_mul, Nat.zero_mul])]

/-- **col_nz**: every input t < 25 n is read by the first layer with a nonzero weight. -/
theorem col_nz (n R K : Nat) (w h : Nat → Nat → Nat) (L : List (Lay × Nat))
    (hok : okC K L) (hl : lastK K L = 25)
    (hcomp : ∀ (x : Nat → Bool) (c d : Nat), c < 5 → d < 5 →
      upG (strip L) (layG R w h (fun t => bI (x t))) (5 * c + d) = bI (rch x n c d))
    (t : Nat) (htn : t < 25 * n) : t < R ∧ 1 ≤ gsum (fun i => nz (w i t)) K := by
  have ht := LibMod.spec 25 t
  have hg := LibMod.md_lt tf t
  have hln := lt_of_mul 25 (dv 25 t) t (md 25 t) n ht htn
  have hg2 := LibMod.spec 5 (md 25 t)
  have hb := LibMod.md_lt fv (md 25 t)
  have ha := lt_of_mul 5 (dv 5 (md 25 t)) (md 25 t) (md 5 (md 25 t)) 5 hg2 hg
  generalize dv 25 t = l at ht hln
  generalize md 25 t = g at ht hg hg2 hb ha
  generalize dv 5 g = a at hg2 ha
  generalize md 5 g = b at hg2 hb
  have bad : (R ≤ t ∨ ∀ i, i < K → w i t = 0) → False := by
    intro hz
    have hd : ∀ s, bI (xe l g true s) = bI (xe l g false s) ∨ s = t := fun s =>
      match xe_diff l g t ht s with
      | Or.inl e => Or.inl (by rw [e])
      | Or.inr e => Or.inr e
    have ag := lay_agree R K w h _ _ t hd hz
    have hout := upBG L K _ _ hok ag (5 * a + b) (by rw [hl]; exact lt25 a b ha hb)
    have h1 := hcomp (xe l g true) a b ha hb
    have h0 := hcomp (xe l g false) a b ha hb
    rw [hg2, rch_xe n l a b true hln ha hb] at h1
    rw [hg2, rch_xe n l a b false hln ha hb] at h0
    rw [hg2] at hout
    have e10 : bI true = bI false := h1.symm.trans (hout.trans h0)
    exact Nat.noConfusion e10
  refine ⟨?_, ?_⟩
  · cases Nat.lt_or_ge t R with
    | inl h' => exact h'
    | inr h' => exact (bad (Or.inl h')).elim
  · cases hq : gsum (fun i => nz (w i t)) K with
    | zero => exact (bad (Or.inr (fun i hi => nz_zero _ (gsum_eq0 _ K hq i hi)))).elim
    | succ m => exact Nat.succ_le_succ (Nat.zero_le m)

/-- **wire_lin**: a layered circuit computing W5-STCONN on n >= 2 layers has at least 25 n wires. -/
theorem wire_lin (G : (Nat → Nat) → Prop) (n D W : Nat) (hn : 2 ≤ n) (hC : CompG G n D W) : 25 * n ≤ W :=
  match hC with
  | ⟨[], _, hl, _, _, _, _⟩ => by
    have h50 : 25 * 2 ≤ 25 * n := Nat.mul_le_mul_left 25 hn
    have e : 25 * n = 25 := hl
    rw [e] at h50
    exact absurd h50 (by decide)
  | ⟨((R, w, h), K) :: L, hok, hl, _, hW, _, hcomp⟩ => by
    have cz := col_nz n R K w h L hok.2.2 hl hcomp
    have hR1 : R ≤ 25 * n := hok.2.1
    have hR2 : 25 * n ≤ R := by
      cases Nat.lt_or_ge R (25 * n) with
      | inl hlt => exact absurd (cz R hlt).1 (Nat.lt_irrefl R)
      | inr hge => exact hge
    have hReq : R = 25 * n := Nat.le_antisymm hR1 hR2
    have hwl : 25 * n ≤ wl K (R, w, h) := by
      show 25 * n ≤ gsum (fun i => gsum (fun t => nz (w i t)) R) K
      rw [gsum_swap (fun i t => nz (w i t)) R K]
      have hs := gsum_le (fun _ => 1) (fun t => gsum (fun i => nz (w i t)) K) R (fun t ht => (cz t (by rw [← hReq]; exact ht)).2)
      rw [gsum_const 1 R, Nat.mul_one, hReq] at hs
      rw [hReq]
      exact hs
    exact Nat.le_trans hwl (Nat.le_trans (Nat.le_add_right _ _) hW)

end LibAccW5Wire
#print axioms LibAccW5Wire.beq_add_r
#print axioms LibAccW5Wire.ed_xe
#print axioms LibAccW5Wire.rch_low
#print axioms LibAccW5Wire.rch_on
#print axioms LibAccW5Wire.rch_high
#print axioms LibAccW5Wire.rch_xe
#print axioms LibAccW5Wire.xe_diff
#print axioms LibAccW5Wire.nz_zero
#print axioms LibAccW5Wire.lay_agree
#print axioms LibAccW5Wire.col_nz
#print axioms LibAccW5Wire.wire_lin
