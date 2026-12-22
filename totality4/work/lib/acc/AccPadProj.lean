/-
  lib/acc/AccPadProj.lean — T46 shared library, P vs NP cell 5' (round 220, route A of work/PNP_MAG.md): the padding
  and composition steps of the projection route. Projections compose (pcomp, pcomp_pv): a projection of a projection
  is a projection, so chains L ≤_proj L1 ≤_proj … ≤_proj sig3 φ collapse to one projection and lib/acc/AccProjClose
  applies once. Padding x ↦ x ++ [true] ++ (false repeated) is a projection (padP, pad_pv): fixing the padding
  bits of a formula for the padded language gives a formula for the original language of the same depth (+1),
  modulus and at most twice the size (pad_formula).
    gb, asgL, pcomp, pcomp_pv, padP, getD_lt, getD_ge, getD_rep, beqr, asc, getD_pad, pad_formula
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccProjClose

namespace LibAccPadProj
open Found.Pnp815 LibAccModelTr LibAccCompose LibAccProjClose

/-- the assignment of a bit list (false beyond its end). -/
def gb : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: x, i + 1 => gb x i

def asgL (x : List Bool) (i : Nat) : Bool := gb x i

/-- the composition of projections: first pr2, then pr1 read at the result. -/
def pcomp (pr1 pr2 : Nat → PL) (i : Nat) : PL :=
  match pr1 i with
  | .cst b => .cst b
  | .lit s j => match s, pr2 j with
    | _, .cst b => .cst (match s with | true => b | false => !b)
    | true, .lit t k => .lit t k
    | false, .lit t k => .lit (!t) k

theorem pcomp_pv (pr1 pr2 : Nat → PL) (x : Nat → Bool) (i : Nat) :
    pv x (pcomp pr1 pr2 i) = pv (fun j => pv x (pr2 j)) (pr1 i) := by
  unfold pcomp
  match pr1 i with
  | .cst _ => rfl
  | .lit true j =>
    show pv x (match true, pr2 j with
      | _, .cst b => .cst (match true with | true => b | false => !b)
      | true, .lit t k => .lit t k
      | false, .lit t k => .lit (!t) k) = pv x (pr2 j)
    match pr2 j with
    | .cst _ => rfl
    | .lit _ _ => rfl
  | .lit false j =>
    show pv x (match false, pr2 j with
      | _, .cst b => .cst (match false with | true => b | false => !b)
      | true, .lit t k => .lit t k
      | false, .lit t k => .lit (!t) k) = !(pv x (pr2 j))
    match pr2 j with
    | .cst _ => rfl
    | .lit true _ => rfl
    | .lit false k => exact (Bool.not_not (x k)).symm

/-- padding x (length n) to x ++ [true] ++ falses. -/
def padP (n : Nat) (i : Nat) : PL :=
  match Nat.blt i n with
  | true => .lit true i
  | false => .cst (Nat.beq i n)

theorem getD_lt : ∀ (x y : List Bool) (i : Nat), i < x.length → gb (x ++ y) i = gb x i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: x, y, i + 1, h => getD_lt x y i (Nat.lt_of_succ_lt_succ h)

theorem getD_ge : ∀ (x y : List Bool) (i : Nat), x.length ≤ i → gb (x ++ y) i = gb y (i - x.length)
  | [], _, i, _ => rfl
  | _ :: _, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: x, y, i + 1, h => by
    show gb (x ++ y) i = gb y (i + 1 - (x.length + 1))
    rw [Nat.succ_sub_succ]; exact getD_ge x y i (Nat.le_of_succ_le_succ h)

theorem getD_rep : ∀ (k j : Nat), gb (List.replicate k false) j = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | k + 1, j + 1 => getD_rep k j

theorem beqr : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beqr n

theorem asc : ∀ a b : Nat, a + b - a = b
  | 0, b => by rw [Nat.zero_add]; rfl
  | a + 1, b => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact asc a b

theorem getD_pad (x : List Bool) (k i : Nat) :
    asgL (x ++ true :: List.replicate k false) i = pv (asgL x) (padP x.length i) := by
  unfold asgL padP
  match e : Nat.blt i x.length with
  | true =>
    exact getD_lt x _ i (Nat.le_of_ble_eq_true e)
  | false =>
    have hge : x.length ≤ i := by
      match Nat.lt_or_ge i x.length with
      | Or.inl hl => exact absurd (Nat.ble_eq_true_of_le hl) (by rw [show Nat.ble (i + 1) x.length = Nat.blt i x.length from rfl, e]; exact fun c => Bool.noConfusion c)
      | Or.inr hg => exact hg
    rw [getD_ge x _ i hge]
    show gb (true :: List.replicate k false) (i - x.length) = Nat.beq i x.length
    match Nat.le.dest hge with
    | ⟨0, hn⟩ =>
      have e1 : i = x.length := hn.symm
      rw [e1, Nat.sub_self, beqr]; rfl
    | ⟨m + 1, hn⟩ =>
      have e1 : i - x.length = m + 1 := by rw [← hn, asc]
      rw [e1]
      have hb : Nat.beq i x.length = false := by
        match e2 : Nat.beq i x.length with
        | false => rfl
        | true =>
          have := Nat.eq_of_beq_eq_true e2
          rw [this] at hn
          exact absurd (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) x.length) (Nat.le_of_eq hn)) (Nat.not_succ_le_self _)
      rw [hb]
      exact getD_rep k m

/-- **Fixing the padding bits.** A formula f deciding the padded language gives the projected formula deciding L. -/
theorem pad_formula (L : List Bool → Bool) (n k : Nat) (f : AF)
    (hf : ∀ x : List Bool, x.length = n → evA (asgL (x ++ true :: List.replicate k false)) f = L x) :
    ∀ x : List Bool, x.length = n → evA (asgL x) (substA (sgm (padP n)) f) = L x := by
  intro x hx
  rw [proj_ev, ← hf x hx]
  apply ev_congr
  intro i
  rw [getD_pad, hx]

end LibAccPadProj

#print axioms LibAccPadProj.pcomp_pv
#print axioms LibAccPadProj.getD_lt
#print axioms LibAccPadProj.getD_ge
#print axioms LibAccPadProj.getD_rep
#print axioms LibAccPadProj.beqr
#print axioms LibAccPadProj.asc
#print axioms LibAccPadProj.getD_pad
#print axioms LibAccPadProj.pad_formula
