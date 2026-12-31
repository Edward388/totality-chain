/-
  bsd/HeckeCoef.lean — T39 goal BB-1q-5b-5b-2 (the Hecke coefficient as a finite sum): for y^2 = x^3 - x the Hecke
  coefficient c(n) is the sum of the primary Gaussian integers of norm n. Every such element lies in the box of pairs
  with coordinates of absolute value at most n (bsd/GaussBox), so c(n) is the sum over the filtered box
      hc n = sum of u in box(n) with N(u) = n and primB u = true,
  and an element is in the filtered box exactly when it is primary of norm n (mem_primL). Small values (hc_1, hc_3,
  hc_5, hc_9, hc_13) are computed.
    flt, mem_flt, of_mem_flt      a hand filter and its membership rules
    primL, hc                     the filtered box and the coefficient
    abs_le_norm                   |u1|, |u2| <= N(u)
    mem_primL                     membership in the filtered box
    hc_1 .. hc_13                 values
  Lean 4 core plus bsd/PrimDec, bsd/GaussBox. Proofs by hand.
-/
import bsd.PrimDec
import bsd.GaussBox

namespace HeckeCoef
open LibInt EulerMatch GaussEuclid GaussBox

/-- A filter by a Boolean test, by hand. -/
def flt {α : Type} (f : α → Bool) : List α → List α
  | [] => []
  | x :: l => cond (f x) (x :: flt f l) (flt f l)

theorem mem_flt {α : Type} (f : α → Bool) (x : α) (hx : f x = true) : ∀ l : List α, x ∈ l → x ∈ flt f l
  | [], h => nomatch h
  | y :: l, h => by
    cases h with
    | head =>
      show x ∈ cond (f x) (x :: flt f l) (flt f l)
      rw [hx]
      exact List.Mem.head _
    | tail _ h' =>
      show x ∈ cond (f y) (y :: flt f l) (flt f l)
      cases hy : f y with
      | true => exact List.Mem.tail _ (mem_flt f x hx l h')
      | false => exact mem_flt f x hx l h'

theorem of_mem_flt {α : Type} (f : α → Bool) (x : α) : ∀ l : List α, x ∈ flt f l → f x = true
  | [], h => nomatch h
  | y :: l, h => by
    revert h
    show x ∈ cond (f y) (y :: flt f l) (flt f l) → f x = true
    cases hy : f y with
    | true =>
      intro h
      cases h with
      | head => exact hy
      | tail _ h' => exact of_mem_flt f x l h'
    | false => exact fun h => of_mem_flt f x l h

/-- The pairs of the box of size n that are primary of norm n. -/
def primL (n : Nat) : List (Int × Int) :=
  flt (fun u => Nat.beq (normN u) n && PrimDec.primB u) (boxL (intsL n) (intsL n))

/-- The sum of a list of Gaussian integers. -/
def gsumL : List (Int × Int) → Int × Int
  | [] => (0, 0)
  | u :: l => gadd u (gsumL l)

/-- The Hecke coefficient of y^2 = x^3 - x: the sum of the primary Gaussian integers of norm n. -/
def hc (n : Nat) : Int × Int := gsumL (primL n)

theorem abs_le_norm (u : Int × Int) : absN u.1 ≤ normN u ∧ absN u.2 ≤ normN u :=
  ⟨Nat.le_trans (le_sq (absN u.1))
      (Nat.le_trans (LibMod.le_add_l _ (absN u.2 * absN u.2)) (Nat.le_of_eq (Nat.add_comm _ _))),
   Nat.le_trans (le_sq (absN u.2)) (LibMod.le_add_l _ (absN u.1 * absN u.1))⟩

/-- **An element is in the filtered box exactly when it is primary of norm n.** -/
theorem mem_primL (n : Nat) (u : Int × Int) : u ∈ primL n ↔ normN u = n ∧ GaussPrimFac.Primary u := by
  constructor
  · intro h
    have hb := PrimDec.and_true (of_mem_flt _ u _ h)
    exact ⟨Nat.eq_of_beq_eq_true hb.1, (PrimDec.prim_iff u).1 hb.2⟩
  · intro h
    have ht : (Nat.beq (normN u) n && PrimDec.primB u) = true := by
      rw [h.1, PrimDec.beq_self n, (PrimDec.prim_iff u).2 h.2]
      rfl
    have ha := abs_le_norm u
    have h1 : absN u.1 ≤ n := h.1 ▸ ha.1
    have h2 : absN u.2 ≤ n := h.1 ▸ ha.2
    exact mem_flt _ u ht _ (mem_box u.1 u.2 (intsL n) (mem_ints n u.2 h2) (intsL n) (mem_ints n u.1 h1))

theorem hc_1 : hc 1 = (1, 0) := rfl
theorem hc_3 : hc 3 = (0, 0) := rfl
theorem hc_5 : hc 5 = (-2, 0) := rfl
set_option maxRecDepth 100000 in
theorem hc_9 : hc 9 = (-3, 0) := rfl
set_option maxRecDepth 100000 in
theorem hc_13 : hc 13 = (6, 0) := rfl

end HeckeCoef

#print axioms HeckeCoef.flt
#print axioms HeckeCoef.mem_flt
#print axioms HeckeCoef.of_mem_flt
#print axioms HeckeCoef.primL
#print axioms HeckeCoef.gsumL
#print axioms HeckeCoef.hc
#print axioms HeckeCoef.abs_le_norm
#print axioms HeckeCoef.mem_primL
#print axioms HeckeCoef.hc_1
#print axioms HeckeCoef.hc_3
#print axioms HeckeCoef.hc_5
#print axioms HeckeCoef.hc_9
#print axioms HeckeCoef.hc_13
