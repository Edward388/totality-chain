/-
  ym/NearDir — T45, CL1-b3 (Band0, region of BandP, step 47m-15ab): ym/TwMass, ym/TwShell and ym/TwBox for numbers which close up only nearly.
  In ym/TwShell.Dir the numbers s_k = 2 sin((2π k + θ)/(4h)) satisfy s_(2h) = − s_0 and s_0 ≤ s_(2h−1).  Rational numbers with s_(k+2) = p s_(k+1) − s_k do not close
  up exactly; the proofs use only
    s_(2h) + s_(2h−1) ≥ 0,
  which holds for every close enough approximation.  Drn is Dir with this one condition in the place of the two.
    right, mass   the masses of the two modes i and 2h − i
    ratio         **the ratio of the determinants of ym/TwBox under the condition Drn**
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwBox

namespace NearDir

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass
open SU2Char (cN cN_add)
open TwGroup (pw pw_nn mul2)
open TwMass (chord conc)
open BoxModes (mem_tri exi)
open TwShell (sh shc en2 ms ms_nn lb hh mem_en2 sb sb_eq up pick)
open TwBox

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

structure Drn (h : Nat) (s : Nat → R) : Prop where
  rc : ∃ p, O.le p (tw K) ∧ ∀ k, s (k + 2) = K.add (K.mul p (s (k + 1))) (K.neg (s k))
  sn : ∀ k, k < h + h → O.le K.zero (s k)
  sm : ∀ c, c + 1 = h → O.le K.zero (K.add (s (h + h)) (s (h + c)))
  top : O.le K.one (s h)

section
variable (p : R) (s : Nat → R) (hs : ∀ k, s (k + 2) = K.add (K.mul p (s (k + 1))) (K.neg (s k))) (hp : O.le p (tw K)) (h : Nat)
  (sn : ∀ k, k < h + h → O.le K.zero (s k)) (h1 : O.le K.zero K.one)

include hs hp sn h1 in
/-- **the second half** -/
theorem right (a b : Nat) (e : a + (b + 1) = h) (sm : O.le K.zero (K.add (s (h + h)) (s (h + (a + b))))) :
    O.le (K.mul (K.add K.one (K.add (cN K b) (cN K b))) (s h)) (K.mul (K.add K.one (K.add (K.add (cN K a) (cN K b)) (K.add (cN K a) (cN K b)))) (s (h + a))) := by
  have cc : ∀ n, n ≤ h → ∀ k, k + 2 ≤ n → O.le (K.add (s (h + k)) (s (h + (k + 2)))) (K.add (s (h + (k + 1))) (s (h + (k + 1)))) := fun n hn k hk =>
    conc K O p s hs hp h sn (h + k) (Nat.add_le_add_left (Nat.le_trans hk hn) h)
  have c1 := to_sub K O _ _ (chord K O (fun k => s (h + k)) h (cc h (Nat.le_refl h)) h1 a (b + 1) e)
  have c2 := to_sub K O _ _ (chord K O (fun k => s (h + k)) (a + b) (cc (a + b) (by
    rw [← e]
    exact Nat.le_succ (a + b))) h1 a b rfl)
  have c3 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 a) sm
  have c1' : O.le K.zero (K.add (K.mul (K.add (cN K a) (K.add K.one (cN K b))) (s (h + a))) (K.neg (K.add (K.mul (K.add K.one (cN K b)) (s h)) (K.mul (cN K a) (s (h + h)))))) := c1
  have c2' : O.le K.zero (K.add (K.mul (K.add (cN K a) (cN K b)) (s (h + a))) (K.neg (K.add (K.mul (cN K b) (s h)) (K.mul (cN K a) (s (h + (a + b))))))) := c2
  refine of_cert K O _ _ _ (nn_add K O _ _ c1' (nn_add K O _ _ c2' c3)) ?_
  generalize s (h + (a + b)) = x1
  generalize s (h + a) = x2
  generalize s h = x3
  generalize s (h + h) = x4
  generalize cN K a = x
  generalize cN K b = y
  lib_ring

include hs hp sn h1 in
/-- **the masses of the two modes with the number i = b + 1** -/
theorem mass (top : O.le K.one (s h)) (a b : Nat) (e : a + (b + 1) = h) (sm : O.le K.zero (K.add (s (h + h)) (s (h + (a + b))))) :
    O.le (K.mul (fo K) (K.mul (cN K (b + 1)) (cN K (b + 1)))) (K.mul (K.mul (cN K (h + h + (h + h))) (cN K (h + h + (h + h)))) (K.mul (s (b + 1)) (s (b + 1)))) ∧
    O.le (K.mul (fo K) (K.mul (cN K (b + 1)) (cN K (b + 1)))) (K.mul (K.mul (cN K (h + h + (h + h))) (cN K (h + h + (h + h)))) (K.mul (s (h + a)) (s (h + a)))) := by
  have h0 : 0 < h := by
    rw [← e]
    exact Nat.succ_pos (a + b)
  have b0 := SU2CharExp.cN_nn K O h1 (b + 1)
  have hn := SU2CharExp.cN_nn K O h1 h
  have t0 := O.le_trans _ _ _ h1 top
  have eh : cN K h = K.add (cN K a) (cN K (b + 1)) := by
    rw [← e]
    exact cN_add K a (b + 1)
  have e4 : cN K (h + h + (h + h)) = K.add (K.add (cN K h) (cN K h)) (K.add (cN K h) (cN K h)) := by
    rw [cN_add, cN_add]
  have l := TwMass.left K O p s hs hp h sn h1 h0 (b + 1) a ((Nat.add_comm (b + 1) a).trans e)
  have r := right K O p s hs hp h sn h1 a b e sm
  have pa : O.le K.zero (s (h + a)) := sn (h + a) (Nat.add_lt_add_left (by
    rw [← e]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos b)) h)
  have pb := SU2CharExp.cN_nn K O h1 b
  -- 2 h s ≥ i s_h
  have r' : O.le (K.mul (cN K (b + 1)) (s h)) (K.mul (K.add (cN K h) (cN K h)) (s (h + a))) := by
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ r) (nn_add K O _ _ (O.mul_nonneg _ _ pb t0) pa)) ?_
    rw [eh]
    show K.add (K.mul (K.add (K.add (cN K a) (K.add K.one (cN K b))) (K.add (cN K a) (K.add K.one (cN K b)))) (s (h + a))) (K.neg (K.mul (K.add K.one (cN K b)) (s h))) = _
    generalize s (h + a) = x2
    generalize s h = x3
    generalize cN K a = x
    generalize cN K b = y
    lib_ring
  have q2 := to_sub K O _ _ (TwMass.sq_up K O _ _ _ _ b0 top r')
  have q1 := to_sub K O _ _ (TwMass.sq_up K O _ _ _ _ b0 top l)
  have z1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hn hn) (TwistGap.sq0 K O (s (b + 1)))
  rw [e4]
  constructor
  · have z2 := nn_add K O _ _ z1 z1
    have z4 := nn_add K O _ _ z2 z2
    have q3 := nn_add K O _ _ q1 q1
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ q3 q3) (nn_add K O _ _ z4 (nn_add K O _ _ z4 z4))) ?_
    unfold fo tw
    generalize cN K (b + 1) = y
    generalize cN K h = x
    generalize s (b + 1) = z
    lib_ring
  · have q3 := nn_add K O _ _ q2 q2
    refine of_cert K O _ _ _ (nn_add K O _ _ q3 q3) ?_
    unfold fo tw
    generalize cN K (b + 1) = y
    generalize cN K h = x
    generalize s (h + a) = z
    lib_ring
end

theorem one_d (h1 : O.le K.zero K.one) (h : Nat) (s : Nat → R) (D : Drn K O h s) (j : Nat) (hj : j < h) (a : Nat) (ha : a ∈ en2 h (j + 1)) :
    O.le (lb K j) (K.mul (hh K h) (K.mul (s a) (s a))) := by
  obtain ⟨p, hp, hs⟩ := D.rc
  obtain ⟨i, hi⟩ := exi (j + 1) h hj
  have e : i + (j + 1) = h := (Nat.add_comm i (j + 1)).trans hi
  have M := mass K O p s hs hp h D.sn h1 D.top i j e (D.sm (i + j) e)
  cases mem_en2 h (j + 1) a ha with
  | inl x =>
    rw [x]
    exact M.1
  | inr x =>
    have y : sb (h + h) (j + 1) = h + i := by
      have z : h + h = h + i + (j + 1) := by
        rw [Nat.add_assoc, e]
      rw [z]
      exact sb_eq (h + i) (j + 1)
    rw [x, y]
    exact M.2

section
variable (A B C : Nat → R)

theorem low (h1 : O.le K.zero K.one) (h : Nat) (DA : Drn K O h A) (DB : Drn K O h B) (DC : Drn K O h C) (j : Nat) (hj : j < h) (m : R)
    (hm : m ∈ sh (en2 h) (ms K A B C) j) : BoxModes.Lg K O (h + h + (h + h)) j m := by
  have N := SU2CharExp.cN_nn K O h1 (h + h + (h + h))
  have n0 : O.le K.zero (hh K h) := O.mul_nonneg _ _ N N
  have sq := TwistGap.sq0 K O
  have P : ∀ a b c, (a ∈ en2 h (j + 1) ∨ b ∈ en2 h (j + 1) ∨ c ∈ en2 h (j + 1)) → BoxModes.Lg K O (h + h + (h + h)) j (ms K A B C a b c) := fun a b c e =>
    ⟨ms_nn K O A B C a b c, pick K O (lb K j) (hh K h) _ _ _ n0 (sq _) (sq _) (sq _) (by
      cases e with
      | inl e => exact Or.inl (one_d K O h1 h A DA j hj a e)
      | inr e =>
        cases e with
        | inl e => exact Or.inr (Or.inl (one_d K O h1 h B DB j hj b e))
        | inr e => exact Or.inr (Or.inr (one_d K O h1 h C DC j hj c e)))⟩
  have X := mem_tri (ms K A B C) (BoxModes.Lg K O (h + h + (h + h)) j) (en2 h (j + 1)) (up (en2 h) (j + 1)) (up (en2 h) (j + 1)) (fun a ha b _ c _ => P a b c (Or.inl ha))
  have Y := mem_tri (ms K A B C) (BoxModes.Lg K O (h + h + (h + h)) j) (up (en2 h) j) (en2 h (j + 1)) (up (en2 h) (j + 1)) (fun a _ b hb c _ => P a b c (Or.inr (Or.inl hb)))
  have Z := mem_tri (ms K A B C) (BoxModes.Lg K O (h + h + (h + h)) j) (up (en2 h) j) (up (en2 h) j) (en2 h (j + 1)) (fun a _ b _ c hc => P a b c (Or.inr (Or.inr hc)))
  exact Or.elim (TorusComb.mem_ap m _ _ hm) (X m) (fun x => Or.elim (TorusComb.mem_ap m _ _ x) (Y m) (Z m))

theorem GG_low (H : Nat) (h1 : O.le K.zero K.one) (DA : Drn K O H A) (DB : Drn K O H B) (DC : Drn K O H C) : ∀ n m, m ∈ GG K A B C H n →
    O.le K.zero m ∧ O.le (K.mul (fo K) (K.mul (cN K n) (cN K n))) (K.mul (K.mul (cN K (H + H + (H + H))) (cN K (H + H + (H + H)))) m)
  | 0, _, hm => nomatch hm
  | j + 1, m, hm => by
    have hm' : m ∈ shc (en2 H) (ms K A B C) H j := hm
    unfold shc at hm'
    revert hm'
    cases Nat.decLt j H with
    | isTrue hj => exact fun hm => low K O A B C h1 H DA DB DC j hj m hm
    | isFalse _ => exact fun hm => nomatch hm
end

/-- **the determinants with and without a phase round a short chain** -/
theorem ratio (h1 : O.le K.zero K.one) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (q : R)
    (hq : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q = K.one) (q0 : O.le K.zero q) (p g T : Nat) (hT : 4 * g + 4 * g ≤ T)
    (A B C : Nat → R) (DA : Drn K O ((p + 1) * g) A) (DB : Drn K O ((p + 1) * g) B) (DC : Drn K O ((p + 1) * g) C)
    (τ : R → R) (t0 : ∀ m, O.le K.zero (τ m)) (t4 : ∀ m, O.le (τ m) (fo K)) :
    O.le (pr K (fun m => dt K m (T + T)) (flat (sh (en2 ((p + 1) * g)) (ms K A B C)) ((p + 1) * g)))
      (pr K (fun m => K.add (dt K m (T + T)) (τ m)) (flat (sh (en2 ((p + 1) * g)) (ms K A B C)) ((p + 1) * g))) ∧
    O.le (K.mul (pw K (cN K 3) ((p + 1) * (4 * ((p + 1) * (p + 1))))) (pr K (fun m => K.add (dt K m (T + T)) (τ m)) (flat (sh (en2 ((p + 1) * g)) (ms K A B C)) ((p + 1) * g))))
      (K.mul (K.mul (pw K (cN K 16) ((p + 1) * (4 * ((p + 1) * (p + 1))))) (pw K (K.add K.one (K.mul (cN K (p + 1)) (cN K (p + 1)))) ((p + 1) * (26 * ((p + 1) * (p + 1))))))
        (pr K (fun m => dt K m (T + T)) (flat (sh (en2 ((p + 1) * g)) (ms K A B C)) ((p + 1) * g)))) := by
  have eH : (p + 1) * g + (p + 1) * g + ((p + 1) * g + (p + 1) * g) = (p + 1) * (4 * g) := by lib_nat
  have Gl := GG_len K A B C ((p + 1) * g)
  have Gm := NearDir.GG_low K O A B C ((p + 1) * g) h1 DA DB DC
  rw [eH] at Gm
  rw [shells K A B C ((p + 1) * g) _ p, shells K A B C ((p + 1) * g) _ p, TwBox.block, TwBox.block]
  obtain ⟨x0, x1, x2⟩ := TwSplit.groups K O T τ (4 * g) (p + 1) (GG K A B C ((p + 1) * g)) Gl Gm h1 r hr r0 q hq q0 hT t0 t4 (Nat.succ_pos p) ((p + 1) * g)
  have ρ0 := SU2CharExp.cN_nn K O h1 (p + 1)
  have c0 := O.mul_nonneg _ _ ρ0 ρ0
  have lo : ∀ n m, m ∈ GG K A B C ((p + 1) * g) n → O.le K.zero (dt K m (T + T)) ∧ O.le (fo K) (K.mul (K.mul (cN K (p + 1)) (cN K (p + 1))) (dt K m (T + T))) := fun n m hm => by
    cases n with
    | zero => exact nomatch hm
    | succ n =>
      obtain ⟨a, b⟩ := TwSplit.low_c K O T (4 * g) (p + 1) (GG K A B C ((p + 1) * g)) Gm h1 hT (n + 1) (Nat.succ_pos n) m hm
      exact ⟨dt_nn K O h1 m a (T + T), b⟩
  have ml := lw_mem (GG K A B C ((p + 1) * g)) _ lo (p + 1)
  obtain ⟨y0, y1, y2⟩ := TwGroup.few K O h1 (fun m => dt K m (T + T)) τ _ c0 t0 t4 (lw (GG K A B C ((p + 1) * g)) (p + 1)) ml
  have y3 := TwistDet.pr_le K O h1 (fun m => dt K m (T + T)) (fun m => K.add (dt K m (T + T)) (τ m)) (lw (GG K A B C ((p + 1) * g)) (p + 1)) (fun m hm =>
    ⟨(ml m hm).1, of_cert K O _ _ _ (t0 m) (by
      generalize dt K m (T + T) = x
      generalize τ m = y
      lib_ring)⟩)
  obtain ⟨i, hi⟩ := BoxModes.exi _ _ (lw_len (GG K A B C ((p + 1) * g)) Gl (p + 1) (p + 1) (Nat.le_refl _))
  have w := pw_mo K O h1 (K.add K.one (K.mul (cN K (p + 1)) (cN K (p + 1)))) (one_ad K O _ c0) (lw (GG K A B C ((p + 1) * g)) (p + 1)).length i
  rw [hi] at w
  have y4 := O.le_trans _ _ _ y2 (mul_r K O _ _ _ w y0)
  rw [lw_pn] at y0 y1 y3 y4
  rw [lw_pn] at y3 y4
  have p3 := pw_nn K O h1 (cN K 3) (SU2CharExp.cN_nn K O h1 3) ((p + 1) * (4 * ((p + 1) * (p + 1))))
  refine ⟨mul2 K O _ _ _ _ y0 x0 y3 x1, ?_⟩
  have m := mul2 K O _ _ _ _ y1 (O.mul_nonneg _ _ p3 (O.le_trans _ _ _ x0 x1)) y4 x2
  exact of_cert K O _ _ _ (to_sub K O _ _ m) (al5 K _ _ _ _ _ _ _)

end NearDir
#print axioms NearDir.right
#print axioms NearDir.mass
#print axioms NearDir.one_d
#print axioms NearDir.low
#print axioms NearDir.GG_low
#print axioms NearDir.ratio
