/-
  lib/acc/AccTB6.lean — T46 shared library, P vs NP cell 5' (round 1011, W66small ladder TB6).
  **Tardos-Barrington Theorem 6 for m = 6, coarse sizes** (Comput. Complexity 7 (1998), original checked). Gates g i on
  the inputs z < (s+1) m read only the positions with S i, at most s in each of the s+1 blocks of size m, and touch at
  most s blocks (touch). If the number of gates that are on (cnt), mod 6, differs from its value at the origin at every
  nonzero input, then m <= 2^(s+1) (2s) (tb6). The F_3 ladder (AccTBLadder.ladder) fixes the count mod 3 on the points
  ptB ε; the count mod 2 then weakly represents OR on s+1 bits with degree <= s (sumK, interpD_deg with touch, ptB_dep),
  contradicting AccWeakOr.weak_or_f2. Tools: cnt, ksum_mk, anyM, touch_of, ptB_at, ptB_zero, sumK_ev.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTBLadder
import lib.acc.AccMix2
namespace LibAccTB6
set_option autoImplicit false
open DetChain
open LibMod (ZN znR md)
open LibAccSqZero (Sq sqR)
open LibAccCube1 (sq1R ev)
open LibAccTopDeg (degLe)

open LibAccWeakOr (allF allF_congr weak_or_f2)
open LibAccInterp (cntS ksum)
open LibAccInterpD (interpD interpD_ev interpD_deg)
open LibAccTBStep (K3)
open LibAccTBLadder (inBlk ptB inBlk_lo inBlk_hi inBlk_of off_lt sub_add_of ptB_out ptB_congr allF_wit ladder)

variable {R : Type}

/-- Number of gates i < r that are on. -/
def cnt (c : Nat → Bool) : Nat → Nat
  | 0 => 0
  | r + 1 => cnt c r + cond (c r) 1 0

theorem cnt_congr (c c' : Nat → Bool) (h : ∀ i, c i = c' i) : ∀ r, cnt c r = cnt c' r
  | 0 => rfl
  | r + 1 => by show cnt c r + cond (c r) 1 0 = cnt c' r + cond (c' r) 1 0; rw [cnt_congr c c' h r, h r]

theorem ksum_mk (k : Nat) (g : Nat → (Nat → Bool) → Bool) (x : Nat → Bool) : ∀ r,
    ksum (znR k) (fun i x => LibMod.mk k (cond (g i x) 1 0)) x r = LibMod.mk k (cnt (fun i => g i x) r)
  | 0 => rfl
  | r + 1 => by
    show (znR k).add (ksum (znR k) (fun i x => LibMod.mk k (cond (g i x) 1 0)) x r) (LibMod.mk k (cond (g r x) 1 0))
      = LibMod.mk k (cnt (fun i => g i x) r + cond (g r x) 1 0)
    rw [ksum_mk k g x r]
    apply LibMod.ext k
    show md (k + 1) (md (k + 1) (cnt (fun i => g i x) r) + md (k + 1) (cond (g r x) 1 0))
      = md (k + 1) (cnt (fun i => g i x) r + cond (g r x) 1 0)
    exact (LibMod.md_add (LibMod.pos k) _ _).symm

/-- Bounded or: some l < m with f l. -/
def anyM (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | m + 1 => anyM f m || f m

theorem anyM_of (f : Nat → Bool) : ∀ m l, l < m → f l = true → anyM f m = true
  | 0, l, h, _ => absurd h (Nat.not_lt_zero l)
  | m + 1, l, h, hf => by
    show (anyM f m || f m) = true
    match Nat.lt_or_ge l m with
    | .inl hl => rw [anyM_of f m l hl hf]; rfl
    | .inr hg =>
      rw [← Nat.le_antisymm (Nat.le_of_lt_succ h) hg, hf, Bool.or_true]

/-- Gate with input set S reads some position of block j. -/
def touch (S : Nat → Bool) (m j : Nat) : Bool := anyM (fun l => S (j * m + l)) m

theorem touch_of (S : Nat → Bool) (m j z : Nat) (hz : S z = true) (hb : inBlk m j z = true) : touch S m j = true :=
  anyM_of _ m (z - j * m) (off_lt m j z hb) (by rw [sub_add_of _ _ (inBlk_lo m j z hb)]; exact hz)

/-- ptB on the inputs of a gate depends only on the signs of the blocks that the gate touches. -/
theorem ptB_dep (m : Nat) (qs : Nat → Nat → Bool) (S : Nat → Bool) (ε ε' : Nat → Bool) : ∀ k,
    (∀ j, j < k → touch S m j = true → ε j = ε' j) → ∀ z, S z = true → ptB m qs ε k z = ptB m qs ε' k z
  | 0, _, _, _ => rfl
  | k + 1, h, z, hz => by
    show cond (inBlk m k z) (ε k && qs k (z - k * m)) (ptB m qs ε k z)
      = cond (inBlk m k z) (ε' k && qs k (z - k * m)) (ptB m qs ε' k z)
    cases hb : inBlk m k z
    · exact ptB_dep m qs S ε ε' k (fun j hj ht => h j (Nat.lt_succ_of_lt hj) ht) z hz
    · rw [h k (Nat.lt_succ_self k) (touch_of S m k z hz hb)]; rfl

theorem ptB_at (m : Nat) (qs : Nat → Nat → Bool) (ε : Nat → Bool) : ∀ k j l, j < k → l < m →
    ptB m qs ε k (j * m + l) = (ε j && qs j l)
  | 0, j, _, h, _ => absurd h (Nat.not_lt_zero j)
  | k + 1, j, l, hj, hl => by
    show cond (inBlk m k (j * m + l)) (ε k && qs k (j * m + l - k * m)) (ptB m qs ε k (j * m + l)) = (ε j && qs j l)
    match Nat.lt_or_ge j k with
    | .inl hjk =>
      have hb : inBlk m k (j * m + l) = false := by
        cases e : inBlk m k (j * m + l)
        · rfl
        · have h1 := inBlk_lo m k (j * m + l) e
          have h2 : j * m + l < (j + 1) * m := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hl _
          have h3 : (j + 1) * m ≤ k * m := Nat.mul_le_mul_right m hjk
          exact absurd (Nat.lt_of_lt_of_le h2 (Nat.le_trans h3 h1)) (Nat.lt_irrefl _)
      rw [hb]; exact ptB_at m qs ε k j l hjk hl
    | .inr hg =>
      have e : j = k := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
      subst e
      rw [inBlk_of m j (j * m + l) (Nat.le_add_right _ _) (Nat.add_lt_add_left hl _), LibAccW65Sum.add_sub_l]; rfl

theorem ptB_zero (m : Nat) (qs : Nat → Nat → Bool) : ∀ k z, ptB m qs (fun _ => false) k z = false
  | 0, _ => rfl
  | k + 1, z => by
    show cond (inBlk m k z) (false && qs k (z - k * m)) (ptB m qs (fun _ => false) k z) = false
    rw [ptB_zero m qs k z]; cases inBlk m k z <;> rfl

/-- Sum of cube elements over any ring. -/
def sumK (K : CRing R) (n : Nat) (G : Nat → Sq R n) : Nat → Sq R n
  | 0 => (sqR K n).zero
  | r + 1 => (sqR K n).add (sumK K n G r) (G r)

theorem sumK_deg (K : CRing R) (n s : Nat) (G : Nat → Sq R n) (h : ∀ i, degLe K n (G i) s) : ∀ r, degLe K n (sumK K n G r) s
  | 0 => LibAccTopDeg.degLe_zero K n s
  | r + 1 => LibAccTopDeg.degLe_add K n _ _ s (sumK_deg K n s G h r) (h r)

theorem sumK_ev (K : CRing R) (n : Nat) (G : Nat → Sq R n) (q : Nat → Bool) : ∀ r,
    ev K n (sumK K n G r) q = ksum K (fun i q => ev K n (G i) q) q r
  | 0 => by rw [sumK, ← LibAccTopDeg.zero_eq, LibAccCube1.ev_zero]; rfl
  | r + 1 => by
    show ev K n ((sqR K n).add (sumK K n G r) (G r)) q = K.add (ksum K (fun i q => ev K n (G i) q) q r) (ev K n (G r) q)
    rw [← LibAccTopDeg.add_eq, LibAccCube1.ev_add, sumK_ev K n G q r]

theorem ksum_congrK (K : CRing R) (F G : Nat → (Nat → Bool) → R) (x y : Nat → Bool) : ∀ r, (∀ i, i < r → F i x = G i y) →
    ksum K F x r = ksum K G y r
  | 0, _ => rfl
  | r + 1, h => by
    show K.add (ksum K F x r) (F r x) = K.add (ksum K G y r) (G r y)
    rw [ksum_congrK K F G x y r (fun i hi => h i (Nat.lt_succ_of_lt hi)), h r (Nat.lt_succ_self r)]

/-- **Tardos-Barrington Theorem 6 for m = 6 (coarse sizes).** Let r gates g i on the inputs z < (s+1) m each read only
    the positions with S i, at most s of them in each of the s+1 blocks of size m and touching at most s blocks.
    If the number of gates that are on, mod 6, differs from its value at the origin at every nonzero input, then
    m <= 2^(s+1) (2s). Proof: the F_3 ladder (AccTBLadder.ladder) makes the count mod 3 constant on the 2^(s+1)
    points ptB ε; there the count mod 2 must separate every nonzero ε, a weak representation of OR on s+1 bits by an
    F_2 polynomial of degree <= s, which AccWeakOr.weak_or_f2 forbids. -/
theorem tb6 (r m s : Nat) (g : Nat → (Nat → Bool) → Bool) (S : Nat → Nat → Bool)
    (hg : ∀ i x y, (∀ z, S i z = true → x z = y z) → g i x = g i y)
    (hS : ∀ i j, j < s + 1 → cntS (fun l => S i (j * m + l)) m ≤ s)
    (hT : ∀ i, cntS (fun j => touch (S i) m j) (s + 1) ≤ s)
    (hSep : ∀ x, (∃ z, z < (s + 1) * m ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r) ≠ md 6 (cnt (fun i => g i (fun _ => false)) r)) :
    m ≤ 2 ^ (s + 1) * (s + s) := by
  match Nat.lt_or_ge (2 ^ (s + 1) * (s + s)) m with
  | .inr h => exact h
  | .inl hm =>
    exfalso
    let F : Nat → (Nat → Bool) → ZN 2 := fun i x => LibMod.mk 2 (cond (g i x) 1 0)
    have hF : ∀ i x y, (∀ z, S i z = true → x z = y z) → F i x = F i y := fun i x y h => by
      show LibMod.mk 2 (cond (g i x) 1 0) = LibMod.mk 2 (cond (g i y) 1 0); rw [hg i x y h]
    obtain ⟨qs, hne, hV⟩ := ladder r m s (s + 1) F S hF hS hm (s + 1) (Nat.le_refl _)
    let pt : (Nat → Bool) → Nat → Bool := fun ε => ptB m qs ε (s + 1)
    have m3 : ∀ ε, md 3 (cnt (fun i => g i (pt ε)) r) = md 3 (cnt (fun i => g i (fun _ => false)) r) := fun ε => by
      have h := hV ε
      have a := ksum_mk 2 g (pt ε) r
      have b := ksum_mk 2 g (fun _ => false) r
      have c : LibMod.mk 2 (cnt (fun i => g i (pt ε)) r) = LibMod.mk 2 (cnt (fun i => g i (fun _ => false)) r) :=
        a.symm.trans (Eq.trans h b)
      exact congrArg (fun v : ZN 2 => v.val) c
    let f : Nat → (Nat → Bool) → ZN 1 := fun i ε => LibMod.mk 1 (cond (g i (pt ε)) 1 0)
    let Q : Sq (ZN 1) (s + 1) := sumK (znR 1) (s + 1) (fun i => interpD (znR 1) (s + 1) (f i)) r
    have fdep : ∀ i p q, (∀ j, j < s + 1 → p j = q j) → f i p = f i q := fun i p q h => by
      show LibMod.mk 1 (cond (g i (pt p)) 1 0) = LibMod.mk 1 (cond (g i (pt q)) 1 0)
      rw [hg i (pt p) (pt q) (fun z _ => ptB_congr m qs qs p q (s + 1) h (fun _ _ _ => rfl) z)]
    have hQd : degLe (znR 1) (s + 1) Q s :=
      sumK_deg (znR 1) (s + 1) s _ (fun i => interpD_deg (znR 1) (fun j => touch (S i) m j) (s + 1) s (f i) (hT i)
        (fun p q h => by
          show LibMod.mk 1 (cond (g i (pt p)) 1 0) = LibMod.mk 1 (cond (g i (pt q)) 1 0)
          rw [hg i (pt p) (pt q) (fun z hz => ptB_dep m qs (S i) p q (s + 1) h z hz)])) r
    have evQ : ∀ p, ev (znR 1) (s + 1) Q p = LibMod.mk 1 (cnt (fun i => g i (pt p)) r) := fun p => by
      rw [sumK_ev]
      have kc := ksum_congrK (znR 1) (fun i q => ev (znR 1) (s + 1) (interpD (znR 1) (s + 1) (f i)) q) f p p r
        (fun i _ => interpD_ev (znR 1) (s + 1) (f i) (fdep i) p)
      rw [kc]
      exact ksum_mk 1 (fun i ε => g i (pt ε)) p r
    have z0 : cnt (fun i => g i (pt (fun _ => false))) r = cnt (fun i => g i (fun _ => false)) r :=
      cnt_congr _ _ (fun i => hg i _ _ (fun z _ => ptB_zero m qs (s + 1) z)) r
    have hw : ∀ p, allF p (s + 1) = false → ev (znR 1) (s + 1) Q p ≠ ev (znR 1) (s + 1) Q (fun _ => false) := fun p hp heq => by
      obtain ⟨j, hj, pj⟩ := allF_wit p (s + 1) hp
      obtain ⟨l, hl, ql⟩ := allF_wit (qs j) m (hne j hj)
      have hz : j * m + l < (s + 1) * m :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hj)
      have hx : pt p (j * m + l) = true := by
        show ptB m qs p (s + 1) (j * m + l) = true
        rw [ptB_at m qs p (s + 1) j l hj hl, pj, ql]; rfl
      have d6 := hSep (pt p) ⟨_, hz, hx⟩
      rw [evQ, evQ, z0] at heq
      have d2 : md 2 (cnt (fun i => g i (pt p)) r) = md 2 (cnt (fun i => g i (fun _ => false)) r) :=
        congrArg (fun v : ZN 1 => v.val) heq
      match LibAccMix2.split23 _ _ d6 with
      | .inl h2 => exact h2 d2
      | .inr h3 => exact h3 (m3 p)
    exact Nat.not_succ_le_self s (weak_or_f2 (s + 1) s Q hQd hw)

end LibAccTB6

#print axioms LibAccTB6.cnt
#print axioms LibAccTB6.cnt_congr
#print axioms LibAccTB6.ksum_mk
#print axioms LibAccTB6.anyM
#print axioms LibAccTB6.anyM_of
#print axioms LibAccTB6.touch
#print axioms LibAccTB6.touch_of
#print axioms LibAccTB6.ptB_dep
#print axioms LibAccTB6.ptB_at
#print axioms LibAccTB6.ptB_zero
#print axioms LibAccTB6.sumK
#print axioms LibAccTB6.sumK_deg
#print axioms LibAccTB6.sumK_ev
#print axioms LibAccTB6.ksum_congrK
#print axioms LibAccTB6.tb6
