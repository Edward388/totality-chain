import lib.acc.AccACLin
import lib.acc.AccHashAvg
/-
  lib/acc/AccAOKill.lean — T46 shared library, P vs NP cell 5' (round 381, wall W60: AND/OR gates in a depth-2 layer).
  Layer gates LG: MOD_6 gates (weights a, output h) or AND (b = true) / OR gates of literals with output values u/v.
  For an input set X: positions outside X (below n) are fixed to 0 (zl), then a greedy pass over the gates fixes, for
  each AND/OR gate with at least two X-positions (badL), its first still free literal to the killing value (KA,
  reusing AccACLin.pickL). On inputs agreeing with the final list every such gate is constant (ao_const); every other
  AND/OR gate depends only on its single X-position (ao_single, via andL_congr / orL_congr).
    memK_zl, cK_zl, ka_ext, agr_ka, ao_const, andL_congr, orL_congr, aoV_congr, ao_single
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccAOKill
open LibMod
open LibAccSignFix (memK cK)
open LibAccACLin (andL orL pickL optApp Agr memK_app cK_app agr_app pick_and pick_or pick_none memK_last cK_last pick_free)
open LibAccHashAvg (cX)

inductive LG where
  | md (a h : Nat → Nat) : LG
  | ao (b : Bool) (lits : List (Prod Nat Bool)) (u v : Nat) : LG

def aoV (b : Bool) (x : Nat → Bool) (lits : List (Prod Nat Bool)) : Bool := cond b (andL x lits) (orL x lits)

def occ : List (Prod Nat Bool) → Nat → Bool
  | [], _ => false
  | q :: l, j => Nat.beq q.1 j || occ l j

/-- at least two X-positions among the literals. -/
def badL (X : Nat → Bool) (n : Nat) (lits : List (Prod Nat Bool)) : Bool := Nat.ble 2 (cX (fun j => occ lits j && X j) n)

/-- positions below n outside X, fixed to 0. -/
def zl (X : Nat → Bool) : Nat → List (Prod Nat Bool)
  | 0 => []
  | j + 1 => cond (X j) (zl X j) (zl X j ++ [(j, false)])

def stepA (X : Nat → Bool) (n : Nat) (K : List (Prod Nat Bool)) : LG → List (Prod Nat Bool)
  | .md _ _ => K
  | .ao b lits _ _ => cond (badL X n lits) (optApp K (pickL K b lits)) K

def KA (X : Nat → Bool) (n : Nat) (G : Nat → LG) : Nat → List (Prod Nat Bool)
  | 0 => zl X n
  | i + 1 => stepA X n (KA X n G i) (G i)

theorem memK_nil (j : Nat) : memK [] j = false := rfl

theorem memK_single (q : Prod Nat Bool) (j : Nat) (h : Nat.beq q.1 j = false) : memK [q] j = false := by
  show (Nat.beq q.1 j || false) = false
  rw [h]; rfl

theorem memK_app_r (j : Nat) : ∀ (K M : List (Prod Nat Bool)), memK K j = false → memK (K ++ M) j = memK M j
  | [], _, _ => rfl
  | q :: K, M, h => by
    have hq : Nat.beq q.1 j = false := by
      cases e : Nat.beq q.1 j
      · rfl
      · have h' : (Nat.beq q.1 j || memK K j) = false := h
        rw [e] at h'; exact absurd h' (fun w => Bool.noConfusion w)
    have hk : memK K j = false := by
      have h' : (Nat.beq q.1 j || memK K j) = false := h
      rw [hq] at h'; exact h'
    show (Nat.beq q.1 j || memK (K ++ M) j) = memK M j
    rw [hq, memK_app_r j K M hk]; rfl

theorem cK_app_r (j : Nat) : ∀ (K M : List (Prod Nat Bool)), memK K j = false → cK (K ++ M) j = cK M j
  | [], _, _ => rfl
  | q :: K, M, h => by
    have hq : Nat.beq q.1 j = false := by
      cases e : Nat.beq q.1 j
      · rfl
      · have h' : (Nat.beq q.1 j || memK K j) = false := h
        rw [e] at h'; exact absurd h' (fun w => Bool.noConfusion w)
    have hk : memK K j = false := by
      have h' : (Nat.beq q.1 j || memK K j) = false := h
      rw [hq] at h'; exact h'
    show cond (Nat.beq q.1 j) q.2 (cK (K ++ M) j) = cK M j
    rw [hq, cK_app_r j K M hk]; rfl

/-- **Outside X below n means fixed (to 0).** -/
theorem memK_zl (X : Nat → Bool) (j : Nat) : ∀ n, memK (zl X n) j = (Nat.blt j n && !X j)
  | 0 => by show false = (Nat.blt j 0 && !X j); cases X j <;> rfl
  | n + 1 => by
    show memK (cond (X n) (zl X n) (zl X n ++ [(n, false)])) j = (Nat.blt j (n + 1) && !X j)
    have ih := memK_zl X j n
    match Nat.lt_or_ge j n with
    | .inl l =>
      have b1 : Nat.blt j n = true := LibAccSignQ.blt_lt l
      have b2 : Nat.blt j (n + 1) = true := LibAccSignQ.blt_lt (Nat.lt_trans l (Nat.lt_succ_self n))
      rw [b1] at ih; rw [b2]
      cases hx : X n
      · show memK (zl X n ++ [(n, false)]) j = _
        cases hm : memK (zl X n) j
        · rw [memK_app_r j _ _ hm, memK_single (n, false) j (LibAccMod2Affine.beq_ne (Nat.ne_of_gt l))]
          rw [hm] at ih; exact ih
        · rw [memK_app _ j _ hm]; rw [hm] at ih; exact ih
      · exact ih
    | .inr g =>
      have hm : memK (zl X n) j = false := by
        rw [ih]
        cases q : Nat.blt j n
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true q) (Nat.not_le_of_gt (Nat.lt_succ_of_le g))
      match Nat.lt_or_ge j (n + 1) with
      | .inl l2 =>
        have e : j = n := Nat.le_antisymm (Nat.le_of_lt_succ l2) g
        subst e
        rw [LibAccSignQ.blt_lt l2]
        cases hx : X j
        · show memK (zl X j ++ [(j, false)]) j = (true && !false)
          rw [memK_app_r j _ _ hm]
          exact memK_last (j, false) []
        · show memK (zl X j) j = (true && !true)
          exact hm
      | .inr g2 =>
        have b2 : Nat.blt j (n + 1) = false := by
          cases q : Nat.blt j (n + 1)
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true q) (Nat.not_le_of_gt (Nat.lt_succ_of_le g2))
        rw [b2]
        cases hx : X n
        · show memK (zl X n ++ [(n, false)]) j = false
          rw [memK_app_r j _ _ hm]
          exact memK_single (n, false) j (LibAccMod2Affine.beq_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) g2)))
        · exact hm

theorem cK_zl (X : Nat → Bool) (j : Nat) : ∀ n, cK (zl X n) j = false
  | 0 => rfl
  | n + 1 => by
    show cK (cond (X n) (zl X n) (zl X n ++ [(n, false)])) j = false
    cases X n
    · show cK (zl X n ++ [(n, false)]) j = false
      cases hm : memK (zl X n) j
      · rw [cK_app_r j _ _ hm]
        show cond (Nat.beq n j) false false = false
        cases Nat.beq n j <;> rfl
      · rw [cK_app _ j _ hm]; exact cK_zl X j n
    · exact cK_zl X j n

theorem app_assoc {B : Type} : ∀ (a b c : List B), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => by show x :: ((a ++ b) ++ c) = x :: (a ++ (b ++ c)); rw [app_assoc a b c]

/-- the greedy list only grows. -/
theorem ka_ext (X : Nat → Bool) (n : Nat) (G : Nat → LG) (i : Nat) : ∀ d, ∃ M, KA X n G (i + d) = KA X n G i ++ M
  | 0 => ⟨[], (LibAccACLin.app_nil _).symm⟩
  | d + 1 => by
    match ka_ext X n G i d with
    | ⟨M, hM⟩ =>
      show ∃ M', stepA X n (KA X n G (i + d)) (G (i + d)) = KA X n G i ++ M'
      rw [hM]
      cases G (i + d) with
      | md a h => exact ⟨M, rfl⟩
      | ao b lits u v =>
        show ∃ M', cond (badL X n lits) (optApp (KA X n G i ++ M) (pickL (KA X n G i ++ M) b lits)) (KA X n G i ++ M) = _
        cases badL X n lits
        · exact ⟨M, rfl⟩
        · cases pickL (KA X n G i ++ M) b lits with
          | none => exact ⟨M, rfl⟩
          | some q => exact ⟨M ++ [q], by show (KA X n G i ++ M) ++ [q] = _; rw [app_assoc]⟩

theorem agr_ka (X : Nat → Bool) (n : Nat) (G : Nat → LG) (r : Nat) (x : Nat → Bool) (h : Agr (KA X n G r) x) :
    ∀ i, i ≤ r → Agr (KA X n G i) x := by
  intro i hi
  match Nat.le.dest hi with
  | ⟨d, hd⟩ =>
    match ka_ext X n G i d with
    | ⟨M, hM⟩ => rw [hd] at hM; rw [hM] at h; exact agr_app _ M x h

/-- **A bad AND/OR gate is constant on inputs agreeing with the final list.** -/
theorem ao_const (X : Nat → Bool) (n : Nat) (G : Nat → LG) (r i : Nat) (hi : i < r) (b : Bool)
    (lits : List (Prod Nat Bool)) (u v : Nat) (hG : G i = .ao b lits u v) (hb : badL X n lits = true)
    (x y : Nat → Bool) (hx : Agr (KA X n G r) x) (hy : Agr (KA X n G r) y) : aoV b x lits = aoV b y lits := by
  have hx1 := agr_ka X n G r x hx (i + 1) hi
  have hy1 := agr_ka X n G r y hy (i + 1) hi
  have hx0 := agr_ka X n G r x hx i (Nat.le_of_lt hi)
  have hy0 := agr_ka X n G r y hy i (Nat.le_of_lt hi)
  have e : KA X n G (i + 1) = optApp (KA X n G i) (pickL (KA X n G i) b lits) := by
    show stepA X n (KA X n G i) (G i) = _
    rw [hG]
    show cond (badL X n lits) _ _ = _
    rw [hb]; rfl
  cases hp : pickL (KA X n G i) b lits with
  | none =>
    match pick_none (KA X n G i) b x y hx0 hy0 lits hp with
    | ⟨e1, e2⟩ => show cond b _ _ = cond b _ _; rw [e1, e2]
  | some q =>
    rw [e, hp] at hx1 hy1
    have hm := pick_free (KA X n G i) b q lits hp
    have qx : x q.1 = q.2 := by rw [hx1 q.1 (memK_last q _)]; exact cK_last q _ hm
    have qy : y q.1 = q.2 := by rw [hy1 q.1 (memK_last q _)]; exact cK_last q _ hm
    cases b
    · show orL x lits = orL y lits
      rw [pick_or _ q x qx lits hp, pick_or _ q y qy lits hp]
    · show andL x lits = andL y lits
      rw [pick_and _ q x qx lits hp, pick_and _ q y qy lits hp]

theorem andL_congr (x y : Nat → Bool) : ∀ l : List (Prod Nat Bool), (∀ j, occ l j = true → x j = y j) → andL x l = andL y l
  | [], _ => rfl
  | q :: l, h => by
    show ((!xor (x q.1) q.2) && andL x l) = ((!xor (y q.1) q.2) && andL y l)
    have h1 : x q.1 = y q.1 := h q.1 (by show (Nat.beq q.1 q.1 || occ l q.1) = true; rw [beq_self]; rfl)
    rw [h1, andL_congr x y l (fun j hj => h j (by show (Nat.beq q.1 j || occ l j) = true; rw [hj]; cases Nat.beq q.1 j <;> rfl))]

theorem orL_congr (x y : Nat → Bool) : ∀ l : List (Prod Nat Bool), (∀ j, occ l j = true → x j = y j) → orL x l = orL y l
  | [], _ => rfl
  | q :: l, h => by
    show ((!xor (x q.1) q.2) || orL x l) = ((!xor (y q.1) q.2) || orL y l)
    have h1 : x q.1 = y q.1 := h q.1 (by show (Nat.beq q.1 q.1 || occ l q.1) = true; rw [beq_self]; rfl)
    rw [h1, orL_congr x y l (fun j hj => h j (by show (Nat.beq q.1 j || occ l j) = true; rw [hj]; cases Nat.beq q.1 j <;> rfl))]

theorem aoV_congr (b : Bool) (x y : Nat → Bool) (l : List (Prod Nat Bool)) (h : ∀ j, occ l j = true → x j = y j) :
    aoV b x l = aoV b y l := by
  show cond b _ _ = cond b _ _
  rw [andL_congr x y l h, orL_congr x y l h]

/-- **A non-bad AND/OR gate depends only on its X-position:** on inputs agreeing with the final list (so fixed
  outside X below n) that agree at every X-position of the gate, the gate values agree. -/
theorem ao_single (X : Nat → Bool) (n : Nat) (G : Nat → LG) (r : Nat) (b : Bool) (lits : List (Prod Nat Bool))
    (hpos : ∀ j, occ lits j = true → j < n)
    (x y : Nat → Bool) (hx : Agr (KA X n G r) x) (hy : Agr (KA X n G r) y)
    (hX : ∀ j, j < n → occ lits j = true → X j = true → x j = y j)
    (hz : ∀ j, j < n → X j = false → memK (KA X n G r) j = true) : aoV b x lits = aoV b y lits := by
  apply aoV_congr
  intro j hj
  have jn := hpos j hj
  cases hX' : X j
  · have m := hz j jn hX'
    rw [hx j m, hy j m]
  · exact hX j jn hj hX'

end LibAccAOKill

#print axioms LibAccAOKill.memK_nil
#print axioms LibAccAOKill.memK_single
#print axioms LibAccAOKill.memK_app_r
#print axioms LibAccAOKill.cK_app_r
#print axioms LibAccAOKill.memK_zl
#print axioms LibAccAOKill.cK_zl
#print axioms LibAccAOKill.app_assoc
#print axioms LibAccAOKill.ka_ext
#print axioms LibAccAOKill.agr_ka
#print axioms LibAccAOKill.ao_const
#print axioms LibAccAOKill.andL_congr
#print axioms LibAccAOKill.orL_congr
#print axioms LibAccAOKill.aoV_congr
#print axioms LibAccAOKill.ao_single
