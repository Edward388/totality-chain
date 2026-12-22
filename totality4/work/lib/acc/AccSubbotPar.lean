/-
  lib/acc/AccSubbotPar.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 167 (Shrink, sub-step Sh3):
  parity facts for the Subbotovskaya lower bound. par x S is the parity of the variables in the list S (nd S: no
  repeats). Fixing a variable outside S does not change par (par_out); fixing x_i with i in S leaves
  c xor par of S without i (par_st); flipping one variable flips par (par_flip), so par with a polarity bit is never
  constant (par_nc). For formulas: if every leaf variable lies in S then the x_i-leaf counts over S add up to the
  number of leaves (lv_sum), otherwise outVar names a variable outside S that has a leaf (outVar_some); some i in S
  carries at least the average number of leaves (find_max).
    beq_comm, orFF, xr_mid, xr_not, par_congr, par_out, er_mem, par_st, len_er, mem_er, nd_er, par_flip, par_nc, sumL_add,
    sum0, sum_lit, some_ne_none, none_ne_some, lv_sum, outVar_some, find_max
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubbotNf

namespace LibAccSubbotPar
open LibAccBitSearch LibAccSubbot LibAccSubbotNf

def memB (j : Nat) : List Nat → Bool
  | [] => false
  | k :: T => Nat.beq j k || memB j T

def nd : List Nat → Prop
  | [] => True
  | k :: T => memB k T = false ∧ nd T

def xr : Bool → Bool → Bool
  | true, b => !b
  | false, b => b

def par (x : Nat → Bool) : List Nat → Bool
  | [] => false
  | k :: T => xr (x k) (par x T)

def er (i : Nat) : List Nat → List Nat
  | [] => []
  | k :: T => match Nat.beq k i with
    | true => T
    | false => k :: er i T

def sumL (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | k :: T => f k + sumL f T

def outVar (S : List Nat) : BF → Option Nat
  | .lit j _ => match memB j S with
    | true => none
    | false => some j
  | .and f g => match outVar S f with
    | some j => some j
    | none => outVar S g
  | .or f g => match outVar S f with
    | some j => some j
    | none => outVar S g

theorem beq_comm (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  match h : Nat.beq a b, h' : Nat.beq b a with
  | true, true => rfl
  | false, false => rfl
  | true, false =>
    rw [LibMod.beq_true h, LibAccModFlip.beq_self] at h'
    exact Bool.noConfusion h'
  | false, true =>
    rw [LibMod.beq_true h', LibAccModFlip.beq_self] at h
    exact Bool.noConfusion h

theorem orFF : ∀ {a b : Bool}, (a || b) = false → a = false ∧ b = false
  | false, false, _ => ⟨rfl, rfl⟩
  | false, true, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h
  | true, true, h => Bool.noConfusion h

theorem xr_mid (a c b : Bool) : xr a (xr c b) = xr c (xr a b) := by
  cases a <;> cases c <;> cases b <;> rfl

theorem xr_not (a b : Bool) : xr (!a) b = !(xr a b) := by
  cases a <;> cases b <;> rfl

theorem par_congr (x y : Nat → Bool) (h : ∀ j, x j = y j) : ∀ S : List Nat, par x S = par y S
  | [] => rfl
  | k :: T => by
    show xr (x k) (par x T) = xr (y k) (par y T)
    rw [h k, par_congr x y h T]

theorem par_out (x : Nat → Bool) (j : Nat) (c : Bool) : ∀ S : List Nat, memB j S = false → par (st x j c) S = par x S
  | [], _ => rfl
  | k :: T, h => by
    have hh := orFF h
    have e : st x j c k = x k := by
      show (match Nat.beq k j with | true => c | false => x k) = x k
      rw [beq_comm k j, hh.1]
    show xr (st x j c k) (par (st x j c) T) = xr (x k) (par x T)
    rw [e, par_out x j c T hh.2]

theorem er_mem (i : Nat) (T : List Nat) (k : Nat) (hk : Nat.beq k i = false) (h : memB i (k :: T) = true) :
    memB i T = true := by
  have e : Nat.beq i k = false := by rw [beq_comm]; exact hk
  revert h
  show (Nat.beq i k || memB i T) = true → memB i T = true
  rw [e]
  exact fun h => h

theorem par_st (x : Nat → Bool) (i : Nat) (c : Bool) : ∀ S : List Nat, nd S → memB i S = true →
    par (st x i c) S = xr c (par x (er i S))
  | [], _, h => Bool.noConfusion h
  | k :: T, ⟨hk, hT⟩, h => by
    match hb : Nat.beq k i with
    | true =>
      have e : k = i := LibMod.beq_true hb
      subst e
      have e2 : er k (k :: T) = T := by
        show (match Nat.beq k k with | true => T | false => k :: er k T) = T
        rw [LibAccModFlip.beq_self]
      rw [e2]
      show xr (st x k c k) (par (st x k c) T) = xr c (par x T)
      rw [st_self, par_out x k c T hk]
    | false =>
      have e2 : er i (k :: T) = k :: er i T := by
        show (match Nat.beq k i with | true => T | false => k :: er i T) = k :: er i T
        rw [hb]
      have e3 : st x i c k = x k := by
        show (match Nat.beq k i with | true => c | false => x k) = x k
        rw [hb]
      rw [e2]
      show xr (st x i c k) (par (st x i c) T) = xr c (xr (x k) (par x (er i T)))
      rw [e3, par_st x i c T hT (er_mem i T k hb h), xr_mid]

theorem len_er (i : Nat) : ∀ S : List Nat, memB i S = true → (er i S).length + 1 = S.length
  | [], h => Bool.noConfusion h
  | k :: T, h => by
    match hb : Nat.beq k i with
    | true =>
      show (match Nat.beq k i with | true => T | false => k :: er i T).length + 1 = T.length + 1
      rw [hb]
    | false =>
      show (match Nat.beq k i with | true => T | false => k :: er i T).length + 1 = T.length + 1
      rw [hb]
      show (er i T).length + 1 + 1 = T.length + 1
      rw [len_er i T (er_mem i T k hb h)]

theorem mem_er (i j : Nat) : ∀ S : List Nat, memB j (er i S) = true → memB j S = true
  | [], h => h
  | k :: T, h => by
    revert h
    show memB j (match Nat.beq k i with | true => T | false => k :: er i T) = true → (Nat.beq j k || memB j T) = true
    match Nat.beq k i with
    | true => exact fun h => by rw [h]; exact Bool.or_true _
    | false =>
      show (Nat.beq j k || memB j (er i T)) = true → (Nat.beq j k || memB j T) = true
      match Nat.beq j k with
      | true => exact fun _ => rfl
      | false => exact fun h => mem_er i j T h

theorem nd_er (i : Nat) : ∀ S : List Nat, nd S → nd (er i S)
  | [], _ => trivial
  | k :: T, ⟨hk, hT⟩ => by
    show nd (match Nat.beq k i with | true => T | false => k :: er i T)
    match Nat.beq k i with
    | true => exact hT
    | false =>
      refine ⟨?_, nd_er i T hT⟩
      match hm : memB k (er i T) with
      | false => rfl
      | true =>
        rw [mem_er i k T hm] at hk
        exact Bool.noConfusion hk

theorem par_flip (x : Nat → Bool) (j : Nat) (S : List Nat) (hS : nd S) (hj : memB j S = true) :
    par (st x j (!x j)) S = !par x S := by
  have e : par x S = par (st x j (x j)) S := par_congr _ _ (fun k => (st_agree x j (x j) rfl k).symm) S
  rw [e, par_st x j _ S hS hj, par_st x j _ S hS hj, xr_not]

theorem par_nc (k : Nat) (T : List Nat) (hS : nd (k :: T)) (p v : Bool) :
    ¬ (∀ x, v = xr p (par x (k :: T))) := fun h => by
  have hk : memB k (k :: T) = true := by
    show (Nat.beq k k || memB k T) = true
    rw [LibAccModFlip.beq_self]
    rfl
  have h0 := h (fun _ => false)
  have h1 := h (st (fun _ => false) k (!false))
  rw [par_flip (fun _ => false) k (k :: T) hS hk] at h1
  revert h0 h1
  generalize par (fun _ => false) (k :: T) = a
  cases p <;> cases a <;> cases v <;> exact fun h0 h1 => Bool.noConfusion (h0.symm.trans h1)

theorem sumL_add (f g : Nat → Nat) : ∀ S : List Nat, sumL (fun i => f i + g i) S = sumL f S + sumL g S
  | [] => rfl
  | k :: T => by
    show f k + g k + sumL (fun i => f i + g i) T = f k + sumL f T + (g k + sumL g T)
    rw [sumL_add f g T]
    generalize f k = a
    generalize g k = b
    generalize sumL f T = c
    generalize sumL g T = d
    lib_nat

theorem sum0 (j : Nat) (b : Bool) : ∀ S : List Nat, memB j S = false → sumL (fun i => li i (.lit j b)) S = 0
  | [], _ => rfl
  | k :: T, h => by
    have hh := orFF h
    show (match Nat.beq j k with | true => 1 | false => 0) + sumL (fun i => li i (.lit j b)) T = 0
    rw [hh.1, sum0 j b T hh.2]

theorem sum_lit (j : Nat) (b : Bool) : ∀ S : List Nat, nd S → memB j S = true → sumL (fun i => li i (.lit j b)) S = 1
  | [], _, h => Bool.noConfusion h
  | k :: T, ⟨hk, hT⟩, h => by
    show (match Nat.beq j k with | true => 1 | false => 0) + sumL (fun i => li i (.lit j b)) T = 1
    match hb : Nat.beq j k with
    | true =>
      have e : j = k := LibMod.beq_true hb
      subst e
      rw [sum0 j b T hk]
    | false =>
      have h2 : memB j T = true := by
        revert h
        show (Nat.beq j k || memB j T) = true → memB j T = true
        rw [hb]
        exact fun h => h
      show 0 + sumL (fun i => li i (.lit j b)) T = 1
      rw [sum_lit j b T hT h2]

theorem some_ne_none (a : Nat) (h : some a = none) : False := nomatch h

theorem none_ne_some (a : Nat) (h : none = some a) : False := nomatch h

theorem lv_sum (S : List Nat) (hS : nd S) : ∀ F : BF, outVar S F = none → sumL (fun i => li i F) S = lv F
  | .lit j b, h => by
    revert h
    show (match memB j S with | true => none | false => some j) = none → _
    match hm : memB j S with
    | true => exact fun _ => sum_lit j b S hS hm
    | false => exact fun h => (some_ne_none j h).elim
  | .and f g, h => by
    revert h
    show (match outVar S f with | some j => some j | none => outVar S g) = none →
      sumL (fun i => li i f + li i g) S = lv f + lv g
    match hf : outVar S f with
    | some j => exact fun h => (some_ne_none j h).elim
    | none =>
      intro hg
      rw [sumL_add, lv_sum S hS f hf, lv_sum S hS g hg]
  | .or f g, h => by
    revert h
    show (match outVar S f with | some j => some j | none => outVar S g) = none →
      sumL (fun i => li i f + li i g) S = lv f + lv g
    match hf : outVar S f with
    | some j => exact fun h => (some_ne_none j h).elim
    | none =>
      intro hg
      rw [sumL_add, lv_sum S hS f hf, lv_sum S hS g hg]

theorem outVar_some (S : List Nat) (j : Nat) : ∀ F : BF, outVar S F = some j → memB j S = false ∧ 1 ≤ li j F
  | .lit k b, h => by
    revert h
    show (match memB k S with | true => none | false => some k) = some j → _
    match hm : memB k S with
    | true => exact fun h => (none_ne_some j h).elim
    | false =>
      intro h
      have e : k = j := Option.some.inj h
      subst e
      exact ⟨hm, Nat.le_of_eq (li_lit k b).symm⟩
  | .and f g, h => by
    revert h
    show (match outVar S f with | some j => some j | none => outVar S g) = some j → memB j S = false ∧ 1 ≤ li j f + li j g
    match hf : outVar S f with
    | some j' =>
      intro h
      have e : j' = j := Option.some.inj h
      subst e
      have r := outVar_some S j' f hf
      exact ⟨r.1, Nat.le_trans r.2 (Nat.le_add_right _ _)⟩
    | none =>
      intro hg
      have r := outVar_some S j g hg
      exact ⟨r.1, Nat.le_trans r.2 (Nat.le_add_left _ _)⟩
  | .or f g, h => by
    revert h
    show (match outVar S f with | some j => some j | none => outVar S g) = some j → memB j S = false ∧ 1 ≤ li j f + li j g
    match hf : outVar S f with
    | some j' =>
      intro h
      have e : j' = j := Option.some.inj h
      subst e
      have r := outVar_some S j' f hf
      exact ⟨r.1, Nat.le_trans r.2 (Nat.le_add_right _ _)⟩
    | none =>
      intro hg
      have r := outVar_some S j g hg
      exact ⟨r.1, Nat.le_trans r.2 (Nat.le_add_left _ _)⟩

theorem find_max (f : Nat → Nat) : ∀ (T : List Nat) (k : Nat),
    ∃ i, memB i (k :: T) = true ∧ sumL f (k :: T) ≤ (T.length + 1) * f i
  | [], k => ⟨k, by show (Nat.beq k k || false) = true; rw [LibAccModFlip.beq_self]; rfl,
      Nat.le_of_eq (by show f k + 0 = 1 * f k; rw [Nat.one_mul]; rfl)⟩
  | k2 :: T2, k =>
    match find_max f T2 k2 with
    | ⟨i, hi, hs⟩ =>
      match Nat.lt_or_ge (f i) (f k) with
      | Or.inl hlt => ⟨k, by show (Nat.beq k k || memB k (k2 :: T2)) = true; rw [LibAccModFlip.beq_self]; rfl, by
          show f k + sumL f (k2 :: T2) ≤ (T2.length + 1 + 1) * f k
          rw [Nat.succ_mul]
          refine Nat.le_trans (Nat.add_le_add_left hs _) (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _))
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)) _))⟩
      | Or.inr hge => ⟨i, by
          show (Nat.beq i k || memB i (k2 :: T2)) = true
          rw [hi]
          exact Bool.or_true _, by
          show f k + sumL f (k2 :: T2) ≤ (T2.length + 1 + 1) * f i
          rw [Nat.succ_mul]
          exact Nat.le_trans (Nat.add_le_add_left hs _) (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _))
            (Nat.add_le_add_left hge _))⟩

end LibAccSubbotPar

#print axioms LibAccSubbotPar.beq_comm
#print axioms LibAccSubbotPar.orFF
#print axioms LibAccSubbotPar.xr_mid
#print axioms LibAccSubbotPar.xr_not
#print axioms LibAccSubbotPar.par_congr
#print axioms LibAccSubbotPar.par_out
#print axioms LibAccSubbotPar.er_mem
#print axioms LibAccSubbotPar.par_st
#print axioms LibAccSubbotPar.len_er
#print axioms LibAccSubbotPar.mem_er
#print axioms LibAccSubbotPar.nd_er
#print axioms LibAccSubbotPar.par_flip
#print axioms LibAccSubbotPar.par_nc
#print axioms LibAccSubbotPar.sumL_add
#print axioms LibAccSubbotPar.sum0
#print axioms LibAccSubbotPar.sum_lit
#print axioms LibAccSubbotPar.some_ne_none
#print axioms LibAccSubbotPar.none_ne_some
#print axioms LibAccSubbotPar.lv_sum
#print axioms LibAccSubbotPar.outVar_some
#print axioms LibAccSubbotPar.find_max
