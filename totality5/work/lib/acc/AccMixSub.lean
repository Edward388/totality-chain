import lib.acc.AccAORep
import lib.acc.AccAOCount
import lib.acc.AccRHardB
import lib.acc.AccScaleSum
/-
  lib/acc/AccMixSub.lean — T46 shared library, P vs NP cell 5' (round 385, wall W60: mixed MOD_6 / AND / OR layer).
  Layer gates LG (AccAOKill): MOD_6 gates h(sum a_j x_j mod 6) and AND/OR gates of literals; top gate MOD_6 with any
  output map. For an input set X: kill AND/OR gates with two X-positions (KA), fix everything else outside the free
  set P to the list values. On the free cube every gate is either a bad MOD_6 gate (a form; set S) or a function of a
  single free input (single_rep2: explicit witness tJ, no choice), so mix_core reduces to gen_sep_g and RHardB.
  mix_sub: if C (|bad MOD_6| + 2) + |bad AND/OR| ≤ |X| then no such circuit computes an RHardB target.
    dspec, single_rep2, tJ_lt, free_X, agr_mix, mix_core, mix_sub
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccMixSub
open LibMod
open LibAccMod2Affine (sw)
open LibAccSignFix (memK cK)
open LibAccDep2Sep (gsum cntS selF cnt_lt)
open LibAccDep2Sub (lnz lnz_lt lnz_spec)
open LibAccDep2Hard (Hard6)
open LibAccDep2Gen (mixF sw_mix)
open LibAccHashAvg (cX)
open LibAccScaleSum (bad)
open LibAccDep2Wire (cnt_two)
open LibAccACLin (Agr memK_app)
open LibAccAOKill (LG aoV occ badL zl KA memK_zl ao_const aoV_congr)
open LibAccAOCount (isBadAO cnt_congr free_ge ka_split)
open LibAccAORep (gen_sep_g md6_congr dep_free)
open LibAccRHardB (RHardB)

/-- value of a layer gate. -/
def lv (n : Nat) (g : LG) (x : Nat → Bool) : Nat :=
  match g with
  | .md a h => h (md 6 (sw a x n))
  | .ao b lits u v => cond (aoV b x lits) u v

/-- support of a gate: nonzero weights mod 6, or literal positions. -/
def supp (g : LG) : Nat → Bool :=
  match g with
  | .md a _ => fun j => !(Nat.beq (md 6 (a j)) 0)
  | .ao _ lits _ _ => fun j => occ lits j

def isBadMD (X : Nat → Bool) (n : Nat) (g : LG) : Bool :=
  match g with
  | .md a _ => bad (fun j => !(Nat.beq (md 6 (a j)) 0)) X n
  | .ao _ _ _ _ => false

def Ag (P : Nat → Bool) (n : Nat) (g : LG) : Nat → Nat :=
  match g with
  | .md a _ => fun t => a (selF P n t)
  | .ao _ _ _ _ => fun _ => 0

def hSg (P base : Nat → Bool) (n : Nat) (g : LG) : Nat → Nat :=
  match g with
  | .md a h => fun z => h (md 6 (sw (fun j => cond (P j) 0 (a j)) base n + z))
  | .ao _ _ _ _ => fun _ => 0

def Dg (X : Nat → Bool) (n : Nat) (g : LG) : Nat → Bool :=
  match g with
  | .md a _ => fun j => !(Nat.beq (md 6 (a j)) 0)
  | .ao _ lits _ _ => cond (badL X n lits) (fun _ => false) (fun j => occ lits j)

def tJ (P D : Nat → Bool) (n : Nat) : Nat :=
  cond (P (lnz P (fun j => cond (D j) 1 0) n)) (cntS P (lnz P (fun j => cond (D j) 1 0) n)) 0

theorem dspec (P D : Nat → Bool) (n : Nat)
    (hu : ∀ j j', j < n → j' < n → P j = true → P j' = true → D j = true → D j' = true → j = j') :
    ∀ j, j < n → P j = true → j ≠ lnz P (fun j => cond (D j) 1 0) n → D j = false := by
  intro j hj hp hne
  have spec := lnz_spec P (fun j => cond (D j) 1 0) n (fun u w hu1 hw1 pu pw nu nw => by
    have du : D u = true := by
      cases q : D u
      · have nu' : Nat.beq (md 6 (cond (D u) 1 0)) 0 = false := nu
        rw [q] at nu'; exact absurd nu' (fun w => Bool.noConfusion w)
      · rfl
    have dw : D w = true := by
      cases q : D w
      · have nw' : Nat.beq (md 6 (cond (D w) 1 0)) 0 = false := nw
        rw [q] at nw'; exact absurd nw' (fun w => Bool.noConfusion w)
      · rfl
    exact hu u w hu1 hw1 pu pw du dw) j hj hp hne
  cases q : D j
  · rfl
  · have z : md 6 (cond (D j) 1 0) = 0 := spec
    rw [q] at z
    exact absurd z (by decide)

/-- **Single-input representation with an explicit witness.** -/
theorem single_rep2 (P base D : Nat → Bool) (n : Nat) (V : (Nat → Bool) → Nat)
    (hu : ∀ j j', j < n → j' < n → P j = true → P j' = true → D j = true → D j' = true → j = j')
    (hV : ∀ y y', (∀ j, j < n → D j = true → mixF P base y j = mixF P base y' j) → V (mixF P base y) = V (mixF P base y'))
    (y : Nat → Bool) :
    V (mixF P base y) = cond (y (tJ P D n)) (V (mixF P base (fun _ => true))) (V (mixF P base (fun _ => false))) := by
  cases hq : P (lnz P (fun j => cond (D j) 1 0) n)
  · have const : ∀ y', V (mixF P base y') = V (mixF P base (fun _ => false)) := by
      intro y'
      apply hV
      intro j hj hd
      show cond (P j) (y' (cntS P j)) (base j) = cond (P j) false (base j)
      cases hp : P j
      · rfl
      · exfalso
        match Nat.decEq j (lnz P (fun j => cond (D j) 1 0) n) with
        | isTrue ej => rw [ej, hq] at hp; exact Bool.noConfusion hp
        | isFalse ne => rw [dspec P D n hu j hj hp ne] at hd; exact Bool.noConfusion hd
    rw [const y, const (fun _ => true)]
    cases y (tJ P D n) <;> rfl
  · have e : tJ P D n = cntS P (lnz P (fun j => cond (D j) 1 0) n) := by
      show cond (P (lnz P (fun j => cond (D j) 1 0) n)) _ 0 = _
      rw [hq]; rfl
    rw [e]
    cases hy : y (cntS P (lnz P (fun j => cond (D j) 1 0) n))
    · exact hV _ _ (dep_free P base D n hu y (fun _ => false) hy)
    · exact hV _ _ (dep_free P base D n hu y (fun _ => true) hy)

theorem tJ_lt (P D : Nat → Bool) (n : Nat) (kpos : 0 < cntS P n) : tJ P D n < cntS P n := by
  have npos : 0 < n := by
    cases n with
    | zero => exact absurd kpos (Nat.lt_irrefl 0)
    | succ m => exact Nat.succ_pos m
  show cond (P (lnz P (fun j => cond (D j) 1 0) n)) (cntS P (lnz P (fun j => cond (D j) 1 0) n)) 0 < cntS P n
  cases hq : P (lnz P (fun j => cond (D j) 1 0) n)
  · exact kpos
  · exact cnt_lt P _ n hq (lnz_lt P _ n npos)

theorem agr_mix (K : List (Prod Nat Bool)) (P : Nat → Bool) (hP : ∀ j, memK K j = true → P j = false)
    (y : Nat → Bool) : Agr K (mixF P (fun j => cK K j) y) := by
  intro j hm
  show cond (P j) (y (cntS P j)) (cK K j) = cK K j
  rw [hP j hm]; rfl

theorem two_bad (N X : Nat → Bool) (n : Nat) (hb : bad N X n = false) (j j' : Nat) (hj : j < n) (hj' : j' < n)
    (xj : X j = true) (xj' : X j' = true) (nj : N j = true) (nj' : N j' = true) : j = j' := by
  have lt2 := LibAccDep2Wire.ble_false _ hb
  have qj : (N j && X j) = true := by rw [nj, xj]; rfl
  have qj' : (N j' && X j') = true := by rw [nj', xj']; rfl
  match Nat.lt_or_ge j j' with
  | .inl l => exact absurd (cnt_two _ n j j' l hj' qj qj') (Nat.not_le_of_gt lt2)
  | .inr g1 =>
    match Nat.lt_or_ge j' j with
    | .inl l => exact absurd (cnt_two _ n j' j l hj qj' qj) (Nat.not_le_of_gt lt2)
    | .inr g2 => exact Nat.le_antisymm g2 g1

/-- **Core step on a given free set and base point.** -/
theorem mix_core (n r : Nat) (G : Nat → LG) (T : Nat → Bool) (f : (Nat → Bool) → Bool) (C : Nat)
    (hR : RHardB f n C) (hc : ∀ x, T (md 6 (gsum (fun i => lv n (G i) x) r)) = f x) (X P base : Nat → Bool)
    (hPn : ∀ j, P j = true → j < n) (hPX : ∀ j, P j = true → X j = true)
    (hAgr : ∀ y, Agr (KA X n G r) (mixF P base y))
    (hfree : C * (cntS (fun i => isBadMD X n (G i)) r + 2) ≤ cntS P n) (Cp : 0 < C) : False := by
  have kpos : 0 < cntS P n := Nat.lt_of_lt_of_le (Nat.mul_pos Cp (Nat.succ_pos _)) hfree
  apply gen_sep_g (cntS P n) r (fun i => isBadMD X n (G i)) (fun i => Ag P n (G i)) (fun i => hSg P base n (G i))
    (fun i => tJ P (Dg X n (G i)) n) (fun i => lv n (G i) (mixF P base (fun _ => true)))
    (fun i => lv n (G i) (mixF P base (fun _ => false))) (fun i y => lv n (G i) (mixF P base y)) T
    (fun y => f (mixF P base y)) _ (fun i _ _ => tJ_lt P _ n kpos) (hR P base _ hfree) (fun y => hc (mixF P base y))
  intro i hi y
  cases hg : G i with
  | md a h =>
    cases hs : bad (fun j => !(Nat.beq (md 6 (a j)) 0)) X n
    · show lv n (.md a h) (mixF P base y) = cond (bad (fun j => !(Nat.beq (md 6 (a j)) 0)) X n) _
        (cond (y (tJ P (fun j => !(Nat.beq (md 6 (a j)) 0)) n)) (lv n (.md a h) (mixF P base (fun _ => true)))
          (lv n (.md a h) (mixF P base (fun _ => false))))
      rw [hs]
      apply single_rep2 P base _ n (fun x => lv n (.md a h) x) _ _ y
      · intro j j' hj hj' pj pj' dj dj'
        exact two_bad _ X n hs j j' hj hj' (hPX j pj) (hPX j' pj') dj dj'
      · intro y1 y2 hag
        show h (md 6 (sw a (mixF P base y1) n)) = h (md 6 (sw a (mixF P base y2) n))
        rw [md6_congr a _ _ n (fun j hj hne => by
          cases q : Nat.beq (md 6 (a j)) 0
          · exact absurd (hag j hj (by show (!Nat.beq (md 6 (a j)) 0) = true; rw [q]; rfl)) hne
          · exact Nat.eq_of_beq_eq_true q)]
    · show h (md 6 (sw a (mixF P base y) n)) = cond (bad (fun j => !(Nat.beq (md 6 (a j)) 0)) X n)
        (h (md 6 (sw (fun j => cond (P j) 0 (a j)) base n + md 6 (sw (fun t => a (selF P n t)) y (cntS P n))))) _
      rw [hs, sw_mix, md_add_r (by decide : 0 < 6)]
      rfl
  | ao b lits uu vv =>
    show lv n (.ao b lits uu vv) (mixF P base y) = cond false _
      (cond (y (tJ P (Dg X n (.ao b lits uu vv)) n)) (lv n (.ao b lits uu vv) (mixF P base (fun _ => true)))
        (lv n (.ao b lits uu vv) (mixF P base (fun _ => false))))
    apply single_rep2 P base _ n (fun x => lv n (.ao b lits uu vv) x) _ _ y
    · intro j j' hj hj' pj pj' dj dj'
      cases hb : badL X n lits
      · have dj2 : occ lits j = true := by
          have w : cond (badL X n lits) (fun _ => false) (fun j => occ lits j) j = true := dj
          rw [hb] at w; exact w
        have dj2' : occ lits j' = true := by
          have w : cond (badL X n lits) (fun _ => false) (fun j => occ lits j) j' = true := dj'
          rw [hb] at w; exact w
        exact two_bad (fun j => occ lits j) X n hb j j' hj hj' (hPX j pj) (hPX j' pj') dj2 dj2'
      · have w : cond (badL X n lits) (fun _ => false) (fun j => occ lits j) j = true := dj
        rw [hb] at w; exact absurd w (fun z => Bool.noConfusion z)
    · intro y1 y2 hag
      show cond (aoV b (mixF P base y1) lits) uu vv = cond (aoV b (mixF P base y2) lits) uu vv
      cases hb : badL X n lits
      · rw [aoV_congr b _ _ lits (fun j hj => by
          match Nat.lt_or_ge j n with
          | .inl l =>
            exact hag j l (by
              show cond (badL X n lits) (fun _ => false) (fun j => occ lits j) j = true
              rw [hb]; exact hj)
          | .inr g =>
            have pf : P j = false := by
              cases q : P j
              · rfl
              · exact absurd (hPn j q) (Nat.not_lt_of_ge g)
            show cond (P j) _ (base j) = cond (P j) _ (base j)
            rw [pf]; rfl)]
      · rw [ao_const X n G r i hi b lits uu vv hg hb _ _ (hAgr y1) (hAgr y2)]

/-- **Per-set step.** If C (|bad MOD_6| + 2) + |bad AND/OR| ≤ |X|, no mixed depth-2 circuit computes an RHardB target. -/
theorem mix_sub (n r : Nat) (G : Nat → LG) (T : Nat → Bool) (f : (Nat → Bool) → Bool) (C : Nat) (Cp : 0 < C)
    (hR : RHardB f n C) (hc : ∀ x, T (md 6 (gsum (fun i => lv n (G i) x) r)) = f x) (X : Nat → Bool)
    (hbig : C * (cntS (fun i => isBadMD X n (G i)) r + 2) + cntS (fun t => isBadAO X n (G t)) r ≤ cX X n) : False := by
  let K := KA X n G r
  let P : Nat → Bool := fun j => Nat.blt j n && !memK K j
  have hPn : ∀ j, P j = true → j < n := by
    intro j hp
    cases q : Nat.blt j n
    · have w : (Nat.blt j n && !memK K j) = true := hp
      rw [q] at w; exact absurd w (fun z => Bool.noConfusion z)
    · exact Nat.le_of_ble_eq_true q
  have hmem : ∀ j, P j = true → memK K j = false := by
    intro j hp
    cases q : memK K j
    · rfl
    · have w : (Nat.blt j n && !memK K j) = true := hp
      rw [q] at w
      cases q2 : Nat.blt j n <;> rw [q2] at w <;> exact absurd w (fun z => Bool.noConfusion z)
  have hPX : ∀ j, P j = true → X j = true := by
    intro j hp
    have jn := hPn j hp
    have mk := hmem j hp
    match ka_split X n G r with
    | ⟨M, hM, _⟩ =>
      have mz : memK (zl X n) j = false := by
        cases q : memK (zl X n) j
        · rfl
        · have w := memK_app M j (zl X n) q
          have w2 : memK K j = true := by show memK (KA X n G r) j = true; rw [hM]; exact w
          rw [mk] at w2; exact absurd w2 (fun z => Bool.noConfusion z)
      rw [memK_zl, LibAccSignQ.blt_lt jn] at mz
      cases q : X j
      · rw [q] at mz; exact absurd mz (fun z => Bool.noConfusion z)
      · rfl
  have hP0 : ∀ j, memK K j = true → P j = false := by
    intro j hm
    show (Nat.blt j n && !memK K j) = false
    rw [hm]; cases Nat.blt j n <;> rfl
  have hfree : C * (cntS (fun i => isBadMD X n (G i)) r + 2) ≤ cntS P n := by
    have fg := free_ge X n G r
    have ce : cntS P n = cntS (fun j => !memK (KA X n G r) j) n :=
      cnt_congr _ _ n (fun j hj => by show (Nat.blt j n && !memK K j) = _; rw [LibAccSignQ.blt_lt hj]; rfl)
    rw [ce]
    match Nat.lt_or_ge (cntS (fun j => !memK (KA X n G r) j) n) (C * (cntS (fun i => isBadMD X n (G i)) r + 2)) with
    | .inl l =>
      exact absurd (Nat.le_trans hbig fg) (Nat.not_le_of_gt (Nat.add_lt_add_right l _))
    | .inr g => exact g
  exact mix_core n r G T f C hR hc X P (fun j => cK K j) hPn hPX (fun y => agr_mix K P hP0 y) hfree Cp

end LibAccMixSub

#print axioms LibAccMixSub.dspec
#print axioms LibAccMixSub.single_rep2
#print axioms LibAccMixSub.tJ_lt
#print axioms LibAccMixSub.agr_mix
#print axioms LibAccMixSub.two_bad
#print axioms LibAccMixSub.mix_core
#print axioms LibAccMixSub.mix_sub
