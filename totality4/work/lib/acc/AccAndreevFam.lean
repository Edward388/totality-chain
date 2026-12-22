/-
  lib/acc/AccAndreevFam.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 173 (Shrink, Sh3 amplification):
  Andreev's block family. For an outer function f on a list of block bits, a block map blk, a list J of block names, a
  repeat-free variable list R and polarities p, gf f blk J R p x = f [p_j xor par(R ∩ block j) | j ∈ J]. Fixing a
  variable of R gives the same family on R minus that variable with one polarity changed (gf_st). If X lower-bounds
  every formula (or constant) computing a member with exactly one live variable per block, then X lower-bounds every
  member with at least one live variable per block (lb_alive): extra variables are fixed one at a time, which never adds
  leaves. All without funext: block bits are compared as lists (bitsL_congr).
    bitsL_congr, xr_assoc, mem_blkL, mem_blkL_of, nd_blkL, blkL_er_same, blkL_er_other, blk_bit, gf_st, rsR_lv, ev_rsR,
    findBig_none, findBig_some, len_blkL_er, len_er_le, mem_of_blkL, lb_alive
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubbotIter

namespace LibAccAndreevFam
open LibAccBitSearch LibAccSubbot LibAccSubbotNf LibAccSubbotPar

def bitsL (q : Nat → Bool) : List Nat → List Bool
  | [] => []
  | j :: J => q j :: bitsL q J

def blkL (blk : Nat → Nat) (j : Nat) : List Nat → List Nat
  | [] => []
  | v :: T => match Nat.beq (blk v) j with
    | true => v :: blkL blk j T
    | false => blkL blk j T

def gf (f : List Bool → Bool) (blk : Nat → Nat) (J R : List Nat) (p : Nat → Bool) (x : Nat → Bool) : Bool :=
  f (bitsL (fun j => xr (p j) (par x (blkL blk j R))) J)

/-- new polarities after fixing x_i = c. -/
def pst (blk : Nat → Nat) (p : Nat → Bool) (i : Nat) (c : Bool) (j : Nat) : Bool :=
  match Nat.beq (blk i) j with
  | true => xr (p j) c
  | false => p j

def rsR (i : Nat) (c : Bool) : Sum Bool BF → Sum Bool BF
  | .inl v => .inl v
  | .inr G => rs i c G

theorem bitsL_congr (q q' : Nat → Bool) (h : ∀ j, q j = q' j) : ∀ J : List Nat, bitsL q J = bitsL q' J
  | [] => rfl
  | j :: J => by
    show q j :: bitsL q J = q' j :: bitsL q' J
    rw [h j, bitsL_congr q q' h J]

theorem xr_assoc (p c b : Bool) : xr p (xr c b) = xr (xr p c) b := by
  cases p <;> cases c <;> cases b <;> rfl

theorem mem_blkL (blk : Nat → Nat) (j i : Nat) : ∀ R : List Nat, memB i (blkL blk j R) = true →
    memB i R = true ∧ Nat.beq (blk i) j = true
  | [], h => Bool.noConfusion h
  | v :: T, h => by
    revert h
    show memB i (match Nat.beq (blk v) j with | true => v :: blkL blk j T | false => blkL blk j T) = true →
      (Nat.beq i v || memB i T) = true ∧ Nat.beq (blk i) j = true
    match hv : Nat.beq (blk v) j with
    | true =>
      show (Nat.beq i v || memB i (blkL blk j T)) = true → _
      match hiv : Nat.beq i v with
      | true =>
        intro _
        rw [LibMod.beq_true hiv]
        exact ⟨rfl, hv⟩
      | false =>
        intro h
        have r := mem_blkL blk j i T h
        exact ⟨by show (false || memB i T) = true; exact r.1, r.2⟩
    | false =>
      intro h
      have r := mem_blkL blk j i T h
      refine ⟨?_, r.2⟩
      show (Nat.beq i v || memB i T) = true
      rw [r.1]
      exact Bool.or_true _

theorem mem_blkL_of (blk : Nat → Nat) (j i : Nat) (hb : Nat.beq (blk i) j = true) : ∀ R : List Nat,
    memB i R = true → memB i (blkL blk j R) = true
  | [], h => h
  | v :: T, h => by
    show memB i (match Nat.beq (blk v) j with | true => v :: blkL blk j T | false => blkL blk j T) = true
    match hiv : Nat.beq i v with
    | true =>
      have e : i = v := LibMod.beq_true hiv
      subst e
      rw [hb]
      show (Nat.beq i i || memB i (blkL blk j T)) = true
      rw [LibAccModFlip.beq_self]
      rfl
    | false =>
      have hT : memB i T = true := by
        revert h
        show (Nat.beq i v || memB i T) = true → memB i T = true
        rw [hiv]
        exact fun h => h
      match Nat.beq (blk v) j with
      | true =>
        show (Nat.beq i v || memB i (blkL blk j T)) = true
        rw [mem_blkL_of blk j i hb T hT]
        exact Bool.or_true _
      | false => exact mem_blkL_of blk j i hb T hT

theorem nd_blkL (blk : Nat → Nat) (j : Nat) : ∀ R : List Nat, nd R → nd (blkL blk j R)
  | [], _ => trivial
  | v :: T, ⟨hv, hT⟩ => by
    show nd (match Nat.beq (blk v) j with | true => v :: blkL blk j T | false => blkL blk j T)
    match Nat.beq (blk v) j with
    | true =>
      refine ⟨?_, nd_blkL blk j T hT⟩
      match hm : memB v (blkL blk j T) with
      | false => rfl
      | true => rw [(mem_blkL blk j v T hm).1] at hv; exact Bool.noConfusion hv
    | false => exact nd_blkL blk j T hT

theorem blkL_er_same (blk : Nat → Nat) (i j : Nat) (hb : Nat.beq (blk i) j = true) : ∀ R : List Nat,
    blkL blk j (er i R) = er i (blkL blk j R)
  | [] => rfl
  | v :: T => by
    match hvi : Nat.beq v i with
    | true =>
      have e : v = i := LibMod.beq_true hvi
      subst e
      have e1 : er v (v :: T) = T := by
        show (match Nat.beq v v with | true => T | false => v :: er v T) = T
        rw [LibAccModFlip.beq_self]
      have e2 : blkL blk j (v :: T) = v :: blkL blk j T := by
        show (match Nat.beq (blk v) j with | true => v :: blkL blk j T | false => blkL blk j T) = _
        rw [hb]
      rw [e1, e2]
      show blkL blk j T = (match Nat.beq v v with | true => blkL blk j T | false => v :: er v (blkL blk j T))
      rw [LibAccModFlip.beq_self]
    | false =>
      have e1 : er i (v :: T) = v :: er i T := by
        show (match Nat.beq v i with | true => T | false => v :: er i T) = _
        rw [hvi]
      rw [e1]
      show (match Nat.beq (blk v) j with | true => v :: blkL blk j (er i T) | false => blkL blk j (er i T)) =
        er i (match Nat.beq (blk v) j with | true => v :: blkL blk j T | false => blkL blk j T)
      match Nat.beq (blk v) j with
      | true =>
        show v :: blkL blk j (er i T) = (match Nat.beq v i with | true => blkL blk j T | false => v :: er i (blkL blk j T))
        rw [hvi, blkL_er_same blk i j hb T]
      | false => exact blkL_er_same blk i j hb T

theorem blkL_er_other (blk : Nat → Nat) (i j : Nat) (hb : Nat.beq (blk i) j = false) : ∀ R : List Nat,
    blkL blk j (er i R) = blkL blk j R
  | [] => rfl
  | v :: T => by
    match hvi : Nat.beq v i with
    | true =>
      have e : v = i := LibMod.beq_true hvi
      subst e
      have e1 : er v (v :: T) = T := by
        show (match Nat.beq v v with | true => T | false => v :: er v T) = T
        rw [LibAccModFlip.beq_self]
      rw [e1]
      show blkL blk j T = (match Nat.beq (blk v) j with | true => v :: blkL blk j T | false => blkL blk j T)
      rw [hb]
    | false =>
      have e1 : er i (v :: T) = v :: er i T := by
        show (match Nat.beq v i with | true => T | false => v :: er i T) = _
        rw [hvi]
      rw [e1]
      show (match Nat.beq (blk v) j with | true => v :: blkL blk j (er i T) | false => blkL blk j (er i T)) =
        (match Nat.beq (blk v) j with | true => v :: blkL blk j T | false => blkL blk j T)
      rw [blkL_er_other blk i j hb T]

theorem blk_bit (blk : Nat → Nat) (p : Nat → Bool) (x : Nat → Bool) (i : Nat) (c : Bool) (R : List Nat) (hR : nd R)
    (hi : memB i R = true) (j : Nat) :
    xr (p j) (par (st x i c) (blkL blk j R)) = xr (pst blk p i c j) (par x (blkL blk j (er i R))) := by
  match hb : Nat.beq (blk i) j with
  | true =>
    have e : pst blk p i c j = xr (p j) c := by
      show (match Nat.beq (blk i) j with | true => xr (p j) c | false => p j) = _
      rw [hb]
    rw [e, par_st x i c _ (nd_blkL blk j R hR) (mem_blkL_of blk j i hb R hi), blkL_er_same blk i j hb R, xr_assoc]
  | false =>
    have e : pst blk p i c j = p j := by
      show (match Nat.beq (blk i) j with | true => xr (p j) c | false => p j) = _
      rw [hb]
    have hm : memB i (blkL blk j R) = false := by
      match hm : memB i (blkL blk j R) with
      | false => rfl
      | true => rw [(mem_blkL blk j i R hm).2] at hb; exact Bool.noConfusion hb
    rw [e, par_out x i c _ hm, blkL_er_other blk i j hb R]

/-- **The family is closed under fixing a variable.** -/
theorem gf_st (f : List Bool → Bool) (blk : Nat → Nat) (J R : List Nat) (p : Nat → Bool) (x : Nat → Bool) (i : Nat)
    (c : Bool) (hR : nd R) (hi : memB i R = true) :
    gf f blk J R p (st x i c) = gf f blk J (er i R) (pst blk p i c) x :=
  congrArg f (bitsL_congr _ _ (blk_bit blk p x i c R hR hi) J)

theorem rsR_lv (i : Nat) (c : Bool) : ∀ r : Sum Bool BF, lvR (rsR i c r) ≤ lvR r
  | .inl _ => Nat.le_refl 0
  | .inr G => Nat.le_trans (Nat.le_add_right _ _) (LibAccSubbotNf.lvR_rs i c G)

theorem ev_rsR (i : Nat) (c : Bool) (x : Nat → Bool) : ∀ r : Sum Bool BF, evR x (rsR i c r) = evR (st x i c) r
  | .inl _ => rfl
  | .inr G => ev_rs i c x G

def findBig (blk : Nat → Nat) (R : List Nat) : List Nat → Option Nat
  | [] => none
  | j :: J => match blkL blk j R with
    | _ :: _ :: _ => some j
    | [] => findBig blk R J
    | [_] => findBig blk R J

theorem findBig_none (blk : Nat → Nat) (R : List Nat) : ∀ J : List Nat, findBig blk R J = none →
    ∀ j, memB j J = true → (blkL blk j R).length ≤ 1
  | [], _, _, hj => Bool.noConfusion hj
  | k :: J, h, j, hj => by
    revert h
    show (match blkL blk k R with | _ :: _ :: _ => some k | [] => findBig blk R J | [_] => findBig blk R J) = none → _
    match hk : blkL blk k R with
    | _ :: _ :: _ => exact fun h => (some_ne_none k h).elim
    | [] =>
      intro h
      match hjk : Nat.beq j k with
      | true => rw [LibMod.beq_true hjk, hk]; exact Nat.zero_le 1
      | false =>
        apply findBig_none blk R J h j
        revert hj
        show (Nat.beq j k || memB j J) = true → memB j J = true
        rw [hjk]
        exact fun h => h
    | [_] =>
      intro h
      match hjk : Nat.beq j k with
      | true => rw [LibMod.beq_true hjk, hk]; exact Nat.le_refl 1
      | false =>
        apply findBig_none blk R J h j
        revert hj
        show (Nat.beq j k || memB j J) = true → memB j J = true
        rw [hjk]
        exact fun h => h

theorem findBig_some (blk : Nat → Nat) (R : List Nat) (j : Nat) : ∀ J : List Nat, findBig blk R J = some j →
    ∃ v w T, blkL blk j R = v :: w :: T
  | [], h => (none_ne_some j h).elim
  | k :: J, h => by
    revert h
    show (match blkL blk k R with | _ :: _ :: _ => some k | [] => findBig blk R J | [_] => findBig blk R J) = some j → _
    match hk : blkL blk k R with
    | v :: w :: T =>
      intro h
      have e : k = j := Option.some.inj h
      subst e
      exact ⟨v, w, T, hk⟩
    | [] => exact fun h => findBig_some blk R j J h
    | [_] => exact fun h => findBig_some blk R j J h

theorem len_blkL_er (blk : Nat → Nat) (i j : Nat) (R : List Nat) (hi : memB i R = true) :
    (blkL blk j R).length ≤ (blkL blk j (er i R)).length + 1 := by
  match hb : Nat.beq (blk i) j with
  | true =>
    rw [blkL_er_same blk i j hb R, len_er i _ (mem_blkL_of blk j i hb R hi)]
    exact Nat.le_refl _
  | false =>
    rw [blkL_er_other blk i j hb R]
    exact Nat.le_succ _

theorem len_er_le (i : Nat) (R : List Nat) (hi : memB i R = true) : (er i R).length + 1 ≤ R.length :=
  Nat.le_of_eq (len_er i R hi)

theorem mem_of_blkL (blk : Nat → Nat) (j v : Nat) (R : List Nat) (h : memB v (blkL blk j R) = true) : memB v R = true :=
  (mem_blkL blk j v R h).1

/-- **Lower bound with all blocks alive.** -/
theorem lb_alive (f : List Bool → Bool) (blk : Nat → Nat) (J : List Nat) (X : Nat)
    (H : ∀ (R : List Nat) (p : Nat → Bool) (r : Sum Bool BF), nd R → (∀ j, memB j J = true → (blkL blk j R).length = 1) →
      (∀ x, evR x r = gf f blk J R p x) → X ≤ lvR r) :
    ∀ (n : Nat) (R : List Nat) (p : Nat → Bool) (r : Sum Bool BF), R.length ≤ n → nd R →
      (∀ j, memB j J = true → 1 ≤ (blkL blk j R).length) → (∀ x, evR x r = gf f blk J R p x) → X ≤ lvR r
  | 0, R, p, r, hn, hR, hal, hr => by
    match R, hn with
    | [], _ => exact H [] p r hR (fun j hj => absurd (hal j hj) (fun h => Nat.noConfusion (Nat.eq_zero_of_le_zero h))) hr
  | n + 1, R, p, r, hn, hR, hal, hr => by
    match hf : findBig blk R J with
    | none =>
      exact H R p r hR (fun j hj => Nat.le_antisymm (findBig_none blk R J hf j hj) (hal j hj)) hr
    | some j =>
      match findBig_some blk R j J hf with
      | ⟨v, w, T, hv⟩ =>
        have hvm : memB v (blkL blk j R) = true := by
          rw [hv]
          show (Nat.beq v v || memB v (w :: T)) = true
          rw [LibAccModFlip.beq_self]
          rfl
        have hvR := mem_of_blkL blk j v R hvm
        have hbv := (mem_blkL blk j v R hvm).2
        have hal' : ∀ j', memB j' J = true → 1 ≤ (blkL blk j' (er v R)).length := fun j' hj' => by
          match hjj : Nat.beq (blk v) j' with
          | true =>
            have e : j = j' := (LibMod.beq_true hbv).symm.trans (LibMod.beq_true hjj)
            subst e
            rw [blkL_er_same blk v j hjj R, hv]
            show 1 ≤ (match Nat.beq v v with | true => w :: T | false => v :: er v (w :: T)).length
            rw [LibAccModFlip.beq_self]
            exact Nat.succ_le_succ (Nat.zero_le _)
          | false =>
            rw [blkL_er_other blk v j' hjj R]
            exact hal j' hj'
        have hlen : (er v R).length ≤ n := Nat.le_of_succ_le_succ (Nat.le_trans (len_er_le v R hvR) hn)
        have hr' : ∀ x, evR x (rsR v false r) = gf f blk J (er v R) (pst blk p v false) x := fun x => by
          rw [ev_rsR, hr, gf_st f blk J R p x v false hR hvR]
        exact Nat.le_trans (lb_alive f blk J X H n (er v R) (pst blk p v false) (rsR v false r) hlen (nd_er v R hR) hal' hr')
          (rsR_lv v false r)

end LibAccAndreevFam

#print axioms LibAccAndreevFam.bitsL_congr
#print axioms LibAccAndreevFam.xr_assoc
#print axioms LibAccAndreevFam.mem_blkL
#print axioms LibAccAndreevFam.mem_blkL_of
#print axioms LibAccAndreevFam.nd_blkL
#print axioms LibAccAndreevFam.blkL_er_same
#print axioms LibAccAndreevFam.blkL_er_other
#print axioms LibAccAndreevFam.blk_bit
#print axioms LibAccAndreevFam.gf_st
#print axioms LibAccAndreevFam.rsR_lv
#print axioms LibAccAndreevFam.ev_rsR
#print axioms LibAccAndreevFam.findBig_none
#print axioms LibAccAndreevFam.findBig_some
#print axioms LibAccAndreevFam.len_blkL_er
#print axioms LibAccAndreevFam.len_er_le
#print axioms LibAccAndreevFam.mem_of_blkL
#print axioms LibAccAndreevFam.lb_alive
