/-
  ym/ZdPlaq — T45C-g6 step 2 (bookkeeping): the four links of a plaquette p = (x, μ, ν) of Z^d,
      l1 = (x, μ), l2 = (x + e_μ, ν), l3 = (x + e_ν, μ), l4 = (x, ν)   (P = U_{l1} U_{l2} U_{l3}^* U_{l4}^*),
  their positions in a link list LL, and the masks of ym/Poly.spP at those positions.
    idxL                 the position of a link in LL (first occurrence)
    getO_idx, idx_lt     a link of LL sits at its position, which is < |LL|
    padB_id, nthB_mapN   padB L x = x for |x| = L; nthB (x.map nzb) j = nzb (nthN x j)
    lk1_in … lk4_in      the four links lie in p
    mask_link            if l ∈ LL lies in the i-th plaquette, spP L (Pn.map (vec LL)) i is true at idxL LL l
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.ZdDist

namespace ZdPlaq

theorem sne (m : Nat) : m + 1 ≠ 0 := fun e => Nat.noConfusion e


open YMChain Closure Factor Seeds InjCount ZdLinks ZdDegree Degree Reach ZdDist

def idxL : List Lk → Lk → Nat
  | [], _ => 0
  | l' :: LL, l => if l = l' then 0 else idxL LL l + 1

theorem getO_idx : ∀ (LL : List Lk) (l : Lk), memL l LL → Indep.getO LL (idxL LL l) = some l
  | [], _, h => h.elim
  | l' :: LL, l, h =>
    if e : l = l' then by
      show Indep.getO (l' :: LL) (if l = l' then 0 else idxL LL l + 1) = some l
      rw [if_pos e, e]
      rfl
    else by
      show Indep.getO (l' :: LL) (if l = l' then 0 else idxL LL l + 1) = some l
      rw [if_neg e]
      exact getO_idx LL l (h.resolve_left e)

theorem idx_lt : ∀ (LL : List Lk) (l : Lk), memL l LL → idxL LL l < LL.length
  | [], _, h => h.elim
  | l' :: LL, l, h =>
    if e : l = l' then by
      show (if l = l' then 0 else idxL LL l + 1) < LL.length + 1
      rw [if_pos e]
      exact Nat.succ_pos _
    else by
      show (if l = l' then 0 else idxL LL l + 1) < LL.length + 1
      rw [if_neg e]
      exact Nat.succ_lt_succ (idx_lt LL l (h.resolve_left e))

theorem padB_id (L : Nat) : ∀ (x : List Bool), x.length = L → Poly.padB L x = x := by
  induction L with
  | zero =>
    intro x h
    cases x with
    | nil => rfl
    | cons b x => exact absurd h (sne _)
  | succ L ih =>
    intro x h
    cases x with
    | nil => exact absurd h.symm (sne _)
    | cons b x =>
      show b :: Poly.padB L x = b :: x
      rw [ih x (Nat.succ.inj h)]

theorem nthB_mapN : ∀ (x : List Nat) (j : Nat), nthB (x.map nzb) j = nzb (nthN x j)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: x, j + 1 => nthB_mapN x j

def lk1 (p : Pq) : Lk := (p.1, p.2.1)
def lk2 (p : Pq) : Lk := (shf p.1 p.2.1, p.2.2)
def lk3 (p : Pq) : Lk := (shf p.1 p.2.2, p.2.1)
def lk4 (p : Pq) : Lk := (p.1, p.2.2)

theorem lk1_in (p : Pq) : linkIn (lk1 p) p = true := decide_eq_true (Or.inl rfl)
theorem lk2_in (p : Pq) : linkIn (lk2 p) p = true := decide_eq_true (Or.inr (Or.inl rfl))
theorem lk3_in (p : Pq) : linkIn (lk3 p) p = true := decide_eq_true (Or.inr (Or.inr (Or.inl rfl)))
theorem lk4_in (p : Pq) : linkIn (lk4 p) p = true := decide_eq_true (Or.inr (Or.inr (Or.inr rfl)))

theorem mask_link (LL : List Lk) (L : Nat) (hL : LL.length = L) (Pn : List Pq) (i : Nat) (hi : i < Pn.length)
    (l : Lk) (hl : memL l LL) (hin : linkIn l (getP Pn i) = true) :
    nthB (Poly.spP L (Pn.map (vec LL)) i) (idxL LL l) = true := by
  unfold Poly.spP
  rw [nthL_map LL Pn i hi]
  rw [padB_id L ((vec LL (getP Pn i)).map nzb) ((StripAxial.len_map_g nzb _).trans ((StripAxial.len_map_g _ LL).trans hL))]
  rw [nthB_mapN, nthN_vec, getO_idx LL l hl]
  exact hin

end ZdPlaq

#print axioms ZdPlaq.getO_idx
#print axioms ZdPlaq.idx_lt
#print axioms ZdPlaq.padB_id
#print axioms ZdPlaq.nthB_mapN
#print axioms ZdPlaq.lk1_in
#print axioms ZdPlaq.lk2_in
#print axioms ZdPlaq.lk3_in
#print axioms ZdPlaq.lk4_in
#print axioms ZdPlaq.mask_link
