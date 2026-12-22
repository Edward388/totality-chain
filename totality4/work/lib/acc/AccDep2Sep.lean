import lib.acc.AccSignDag
import lib.acc.AccFormTab
import lib.acc.AccBlocks
/-
  lib/acc/AccDep2Sep.lean — T46 shared library, P vs NP cell 5' (round 368, wall W60: separation for depth 2).
  The structural half of the wire bound of Chattopadhyay–Goyal–Pudlak–Therien (FOCS 2006, Thm 3, read in the
  original) at depth 2, in this library's form. A layer of r gates, gate i reading the form a_i mod 6 and emitting
  h_i (value), under a top MOD_6 gate with any output map T. If every gate outside a set S reads (mod 6) at most one
  input J_i, the circuit output is determined by cntS S r + 1 forms mod 6 (the merged single-input form Wf and the S
  gates), so by AccSignDag.lin_gen it cannot compute MOD_5 on k ≥ 4 L inputs with 6^L 6^(cntS+1) < 7^L (dep2_sep).
    gsum_congr, cnt_mono, cnt_lt, sel_spec, md6_cond, sw_pre, sw_post, sw_one, sw_pt, tot_eq, dep2_inv, dep2_sep
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep2Sep
open LibMod
open LibAccMod2Affine (sw beq_ne)

def gsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => gsum f r + f r

theorem gsum_congr (f g : Nat → Nat) : ∀ r, (∀ i, i < r → f i = g i) → gsum f r = gsum g r
  | 0, _ => rfl
  | r + 1, h => by
    show gsum f r + f r = gsum g r + g r
    rw [gsum_congr f g r (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self r))), h r (Nat.lt_succ_self r)]

def cntS (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | r + 1 => cntS S r + cond (S r) 1 0

def selF (S : Nat → Bool) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | r + 1 => fun m => cond (S r && Nat.beq (cntS S r) m) r (selF S r m)

theorem cnt_mono (S : Nat → Bool) (i : Nat) : ∀ d, cntS S i ≤ cntS S (i + d)
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (cnt_mono S i d) (Nat.le_add_right (cntS S (i + d)) _)

theorem cnt_lt (S : Nat → Bool) (i r : Nat) (hs : S i = true) (hi : i < r) : cntS S i < cntS S r := by
  match Nat.le.dest hi with
  | ⟨d, hd⟩ =>
    have e : cntS S (i + 1) = cntS S i + 1 := by
      show cntS S i + cond (S i) 1 0 = cntS S i + 1
      rw [hs]; rfl
    have m := cnt_mono S (i + 1) d
    rw [hd, e] at m
    exact m

theorem sel_spec (S : Nat → Bool) (i : Nat) (hs : S i = true) : ∀ r, i < r → selF S r (cntS S i) = i
  | 0, h => absurd h (Nat.not_lt_zero i)
  | r + 1, h => by
    show cond (S r && Nat.beq (cntS S r) (cntS S i)) r (selF S r (cntS S i)) = i
    match Nat.lt_or_ge i r with
    | .inl l =>
      rw [beq_ne (Nat.ne_of_gt (cnt_lt S i r hs l))]
      have ih := sel_spec S i hs r l
      cases S r
      · exact ih
      · exact ih
    | .inr g =>
      have e : i = r := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      subst e
      rw [hs, beq_self]
      rfl

theorem md6_cond (b : Bool) (v : Nat) (h : md 6 v = 0) : md 6 (cond b v 0) = 0 := by
  cases b
  · rfl
  · exact h

theorem sw_pre (a : Nat → Nat) (x : Nat → Bool) (J k : Nat) (hz : ∀ t, t < k → t ≠ J → md 6 (a t) = 0) :
    ∀ m, m ≤ J → m ≤ k → md 6 (sw a x m) = 0
  | 0, _, _ => rfl
  | m + 1, h1, h2 => by
    show md 6 (sw a x m + cond (x m) (a m) 0) = 0
    rw [md_add (by decide : 0 < 6), sw_pre a x J k hz m (Nat.le_of_succ_le h1) (Nat.le_of_succ_le h2),
      md6_cond _ _ (hz m h2 (Nat.ne_of_lt h1))]
    rfl

theorem sw_post (a : Nat → Nat) (x : Nat → Bool) (J k : Nat) (hz : ∀ t, t < k → t ≠ J → md 6 (a t) = 0) :
    ∀ d, J + 1 + d ≤ k → md 6 (sw a x (J + 1 + d)) = md 6 (cond (x J) (a J) 0)
  | 0, h => by
    show md 6 (sw a x J + cond (x J) (a J) 0) = _
    rw [md_add (by decide : 0 < 6), sw_pre a x J k hz J (Nat.le_refl J) (Nat.le_of_succ_le h), Nat.zero_add,
      md_md (by decide : 0 < 6)]
  | d + 1, h => by
    have h' : J + 1 + d < k := h
    show md 6 (sw a x (J + 1 + d) + cond (x (J + 1 + d)) (a (J + 1 + d)) 0) = _
    rw [md_add (by decide : 0 < 6), sw_post a x J k hz d (Nat.le_of_lt h'),
      md6_cond _ _ (hz _ h' (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self J) (Nat.le_add_right (J + 1) d)))),
      Nat.add_zero, md_md (by decide : 0 < 6)]

/-- a form reading one input mod 6. -/
theorem sw_one (a : Nat → Nat) (x : Nat → Bool) (J k : Nat) (hJ : J < k)
    (hz : ∀ t, t < k → t ≠ J → md 6 (a t) = 0) : md 6 (sw a x k) = md 6 (cond (x J) (a J) 0) := by
  match Nat.le.dest hJ with
  | ⟨d, hd⟩ => rw [← hd]; exact sw_post a x J k hz d (Nat.le_of_eq hd)

theorem sw_pt (v : Nat → Nat) (x : Nat → Bool) (J : Nat) : ∀ k, J < k →
    sw (fun t => cond (Nat.beq J t) (v t) 0) x k = cond (x J) (v J) 0
  | 0, h => absurd h (Nat.not_lt_zero J)
  | k + 1, h => by
    show sw (fun t => cond (Nat.beq J t) (v t) 0) x k + cond (x k) (cond (Nat.beq J k) (v k) 0) 0 = _
    match Nat.lt_or_ge J k with
    | .inl l =>
      rw [sw_pt v x J k l, beq_ne (Nat.ne_of_lt l)]
      cases x k
      · rfl
      · rfl
    | .inr g =>
      have e : J = k := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      subst e
      have z : ∀ m, m ≤ J → sw (fun t => cond (Nat.beq J t) (v t) 0) x m = 0 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          show sw (fun t => cond (Nat.beq J t) (v t) 0) x m + cond (x m) (cond (Nat.beq J m) (v m) 0) 0 = 0
          rw [ih (Nat.le_of_succ_le hm), beq_ne (Nat.ne_of_gt hm)]
          cases x m
          · rfl
          · rfl
      rw [z J (Nat.le_refl J), beq_self, Nat.zero_add]
      cases x J
      · rfl
      · rfl

def gval (k : Nat) (a h : Nat → Nat → Nat) (x : Nat → Bool) (i : Nat) : Nat := h i (md 6 (sw (a i) x k))

def Cc (S : Nat → Bool) (h : Nat → Nat → Nat) (r : Nat) : Nat := gsum (fun i => cond (S i) 0 (h i 0)) r

def Wf (S : Nat → Bool) (a h : Nat → Nat → Nat) (J : Nat → Nat) (r : Nat) : Nat → Nat :=
  fun t => gsum (fun i => cond (S i) 0 (cond (Nat.beq (J i) t) (h i (md 6 (a i t)) + 5 * h i 0) 0)) r

def Ss (S : Nat → Bool) (k : Nat) (a h : Nat → Nat → Nat) (x : Nat → Bool) (r : Nat) : Nat :=
  gsum (fun i => cond (S i) (gval k a h x i) 0) r

/-- gates outside S read one input J_i mod 6. -/
def Sep (S : Nat → Bool) (k : Nat) (a : Nat → Nat → Nat) (J : Nat → Nat) (r : Nat) : Prop :=
  ∀ i, i < r → S i = false → J i < k ∧ ∀ t, t < k → t ≠ J i → md 6 (a i t) = 0

theorem tot_eq (S : Nat → Bool) (k : Nat) (a h : Nat → Nat → Nat) (J : Nat → Nat) (x : Nat → Bool) :
    ∀ r, Sep S k a J r →
      md 6 (gsum (gval k a h x) r) = md 6 (Cc S h r + sw (Wf S a h J r) x k + Ss S k a h x r)
  | 0, _ => by
    show md 6 0 = md 6 (0 + sw (fun _ => 0) x k + 0)
    rw [LibAccBlocks.sw_zero x k]
  | r + 1, hsep => by
    have ih := tot_eq S k a h J x r (fun i hi => hsep i (Nat.lt_trans hi (Nat.lt_succ_self r)))
    have hw : sw (Wf S a h J (r + 1)) x k = sw (Wf S a h J r) x k
        + sw (fun t => cond (S r) 0 (cond (Nat.beq (J r) t) (h r (md 6 (a r t)) + 5 * h r 0) 0)) x k :=
      LibAccFormTab.sw_lin _ _ x k
    show md 6 (gsum (gval k a h x) r + gval k a h x r)
      = md 6 (Cc S h r + cond (S r) 0 (h r 0) + sw (Wf S a h J (r + 1)) x k
        + (Ss S k a h x r + cond (S r) (gval k a h x r) 0))
    rw [hw, md_add_l (by decide : 0 < 6) _ (gval k a h x r) |>.symm, ih, md_add_l (by decide : 0 < 6)]
    cases hS : S r
    · match hsep r (Nat.lt_succ_self r) hS with
      | ⟨hJ, hz⟩ =>
        show md 6 (Cc S h r + sw (Wf S a h J r) x k + Ss S k a h x r + gval k a h x r)
          = md 6 (Cc S h r + h r 0 + (sw (Wf S a h J r) x k
            + sw (fun t => cond (Nat.beq (J r) t) (h r (md 6 (a r t)) + 5 * h r 0) 0) x k) + (Ss S k a h x r + 0))
        rw [sw_pt (fun t => h r (md 6 (a r t)) + 5 * h r 0) x (J r) k hJ]
        have g : gval k a h x r = h r (md 6 (cond (x (J r)) (a r (J r)) 0)) := by
          show h r (md 6 (sw (a r) x k)) = _
          rw [sw_one (a r) x (J r) k hJ hz]
        rw [g]
        generalize Cc S h r = C
        generalize sw (Wf S a h J r) x k = W
        generalize Ss S k a h x r = Z
        cases x (J r)
        · show md 6 (C + W + Z + h r (md 6 0)) = md 6 (C + h r 0 + (W + 0) + (Z + 0))
          rw [show md 6 0 = 0 from rfl, show C + h r 0 + (W + 0) + (Z + 0) = C + W + Z + h r 0 by lib_nat]
        · show md 6 (C + W + Z + h r (md 6 (a r (J r))))
            = md 6 (C + h r 0 + (W + (h r (md 6 (a r (J r))) + 5 * h r 0)) + (Z + 0))
          rw [show C + h r 0 + (W + (h r (md 6 (a r (J r))) + 5 * h r 0)) + (Z + 0)
              = (C + W + Z + h r (md 6 (a r (J r)))) + 6 * h r 0 by lib_nat, md_add_mul (by decide : 0 < 6)]
    · show md 6 (Cc S h r + sw (Wf S a h J r) x k + Ss S k a h x r + gval k a h x r)
        = md 6 (Cc S h r + 0 + (sw (Wf S a h J r) x k + sw (fun _ => 0) x k) + (Ss S k a h x r + gval k a h x r))
      rw [LibAccBlocks.sw_zero x k]
      generalize Cc S h r = C
      generalize sw (Wf S a h J r) x k = W
      generalize Ss S k a h x r = Z
      generalize gval k a h x r = G
      rw [show C + 0 + (W + 0) + (Z + G) = C + W + Z + G by lib_nat]

/-- the forms: the merged single-input form, then the S gates in order. -/
def Fm (S : Nat → Bool) (a h : Nat → Nat → Nat) (J : Nat → Nat) (r : Nat) : Nat → Nat → Nat
  | 0 => Wf S a h J r
  | m + 1 => a (selF S r m)

theorem dep2_inv (S : Nat → Bool) (k : Nat) (a h : Nat → Nat → Nat) (J : Nat → Nat) (r : Nat) (hsep : Sep S k a J r)
    (x y : Nat → Bool) (hf : ∀ i, i < cntS S r + 1 → md 6 (sw (Fm S a h J r i) x k) = md 6 (sw (Fm S a h J r i) y k)) :
    md 6 (gsum (gval k a h x) r) = md 6 (gsum (gval k a h y) r) := by
  rw [tot_eq S k a h J x r hsep, tot_eq S k a h J y r hsep]
  have hs : Ss S k a h x r = Ss S k a h y r := by
    apply gsum_congr
    intro i hi
    cases hS : S i
    · rfl
    · show gval k a h x i = gval k a h y i
      have e := hf (cntS S i + 1) (Nat.succ_lt_succ (cnt_lt S i r hS hi))
      have e' : Fm S a h J r (cntS S i + 1) = a i := by
        show a (selF S r (cntS S i)) = a i
        rw [sel_spec S i hS r hi]
      rw [e'] at e
      show h i (md 6 (sw (a i) x k)) = h i (md 6 (sw (a i) y k))
      rw [e]
  have hW := hf 0 (Nat.succ_pos _)
  rw [hs, show Cc S h r + sw (Wf S a h J r) x k + Ss S k a h y r = (Cc S h r + Ss S k a h y r) + sw (Wf S a h J r) x k
      by lib_nat, show Cc S h r + sw (Wf S a h J r) y k + Ss S k a h y r
        = (Cc S h r + Ss S k a h y r) + sw (Wf S a h J r) y k by lib_nat,
    ← md_add_r (by decide : 0 < 6) _ (sw (Wf S a h J r) x k), ← md_add_r (by decide : 0 < 6) _ (sw (Wf S a h J r) y k)]
  have hW' : md 6 (sw (Wf S a h J r) x k) = md 6 (sw (Wf S a h J r) y k) := hW
  rw [hW']

/-- **Depth-2 separation bound.** A layer of r MOD_6 gates under a top MOD_6 gate (any output map T) whose gates
  outside S each read one input mod 6 does not compute MOD_5 on k ≥ 4 L inputs when 6^L 6^(cntS S r + 1) < 7^L. -/
theorem dep2_sep (S : Nat → Bool) (k : Nat) (a h : Nat → Nat → Nat) (J : Nat → Nat) (r : Nat) (T : Nat → Bool) (L : Nat)
    (hsep : Sep S k a J r) (hL : 6 ^ L * 6 ^ (cntS S r + 1) < 7 ^ L) (hn : L * 4 ≤ k)
    (hc : ∀ x, T (md 6 (gsum (gval k a h x) r)) = Nat.beq (md 5 (sw (fun _ => 1) x k)) 0) : False :=
  LibAccSignDag.lin_gen (cntS S r + 1) (Fm S a h J r) L k hL hn (fun x => T (md 6 (gsum (gval k a h x) r))) hc
    (fun x y hf => by
      show T (md 6 (gsum (gval k a h x) r)) = T (md 6 (gsum (gval k a h y) r))
      rw [dep2_inv S k a h J r hsep x y hf])

end LibAccDep2Sep

#print axioms LibAccDep2Sep.gsum_congr
#print axioms LibAccDep2Sep.cnt_mono
#print axioms LibAccDep2Sep.cnt_lt
#print axioms LibAccDep2Sep.sel_spec
#print axioms LibAccDep2Sep.md6_cond
#print axioms LibAccDep2Sep.sw_pre
#print axioms LibAccDep2Sep.sw_post
#print axioms LibAccDep2Sep.sw_one
#print axioms LibAccDep2Sep.sw_pt
#print axioms LibAccDep2Sep.tot_eq
#print axioms LibAccDep2Sep.dep2_inv
#print axioms LibAccDep2Sep.dep2_sep
