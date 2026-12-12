/-
  lang/HermRed — T51 / G4 (b1) at all n, tool (sw2a): **Hermitian Lagrange reduction over O = ℤ[θ]:
  a binary Hermitian form H(α, β) = a N(α) + Tr(ᾱ b β) + c N(β) with a ≥ 1 and a c − N(b) = D takes a value v at some
  (α, β) ≠ (0, 0) with v² ≤ 8 D.**
  Reduction with fuel a: shift α ↦ α − λβ with ORound (8 N(b − aλ) ≤ 7a²), then a ≤ c′ (8a² ≤ 8D + 7a²) or swap.
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.ORound
import lang.BinRed

namespace HermRed

open Euc11 (en)

/-- the product of O = ℤ[θ], θ² = θ − 3. -/
def ml (x y : Int × Int) : Int × Int := (x.1 * y.1 - 3 * (x.2 * y.2), x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
def cj (z : Int × Int) : Int × Int := (z.1 + z.2, -z.2)
def tr (z : Int × Int) : Int := 2 * z.1 + z.2

/-- the Hermitian form. -/
def H (a : Nat) (b : Int × Int) (c : Nat) (α β : Int × Int) : Int :=
  (a : Int) * en α + tr (ml (cj α) (ml b β)) + (c : Int) * en β

def Good (a : Nat) (b : Int × Int) (c : Nat) (D : Nat) : Prop :=
  ∃ α β : Int × Int, ¬(α = (0, 0) ∧ β = (0, 0)) ∧ ∃ v : Nat, (v : Int) = H a b c α β ∧ v * v ≤ 8 * D

/-- the shift α ↦ α − λβ. -/
theorem shift (a : Nat) (b : Int × Int) (c : Int) (α β l : Int × Int) :
    (a : Int) * en (α.1 - (ml l β).1, α.2 - (ml l β).2) + tr (ml (cj (α.1 - (ml l β).1, α.2 - (ml l β).2)) (ml b β)) + c * en β =
      (a : Int) * en α + tr (ml (cj α) (ml (b.1 - (a : Int) * l.1, b.2 - (a : Int) * l.2) β)) +
        ((a : Int) * en l - tr (ml (cj l) b) + c) * en β := by
  show (a : Int) * (((α.1) - ((l.1) * (β.1) - 3 * ((l.2) * (β.2)))) * ((α.1) - ((l.1) * (β.1) - 3 * ((l.2) * (β.2)))) + ((α.1) - ((l.1) * (β.1) - 3 * ((l.2) * (β.2)))) * ((α.2) - ((l.1) * (β.2) + (l.2) * (β.1) + (l.2) * (β.2))) + 3 * (((α.2) - ((l.1) * (β.2) + (l.2) * (β.1) + (l.2) * (β.2))) * ((α.2) - ((l.1) * (β.2) + (l.2) * (β.1) + (l.2) * (β.2))))) + (2 * ((((α.1) - ((l.1) * (β.1) - 3 * ((l.2) * (β.2)))) + ((α.2) - ((l.1) * (β.2) + (l.2) * (β.1) + (l.2) * (β.2)))) * ((b.1) * (β.1) - 3 * ((b.2) * (β.2))) - 3 * ((-((α.2) - ((l.1) * (β.2) + (l.2) * (β.1) + (l.2) * (β.2)))) * ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2)))) + ((((α.1) - ((l.1) * (β.1) - 3 * ((l.2) * (β.2)))) + ((α.2) - ((l.1) * (β.2) + (l.2) * (β.1) + (l.2) * (β.2)))) * ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2)) + (-((α.2) - ((l.1) * (β.2) + (l.2) * (β.1) + (l.2) * (β.2)))) * ((b.1) * (β.1) - 3 * ((b.2) * (β.2))) + (-((α.2) - ((l.1) * (β.2) + (l.2) * (β.1) + (l.2) * (β.2)))) * ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2)))) + c * ((β.1) * (β.1) + (β.1) * (β.2) + 3 * ((β.2) * (β.2))) =
    (a : Int) * ((α.1) * (α.1) + (α.1) * (α.2) + 3 * ((α.2) * (α.2))) + (2 * (((α.1) + (α.2)) * ((b.1 - (a : Int) * l.1) * (β.1) - 3 * ((b.2 - (a : Int) * l.2) * (β.2))) - 3 * ((-(α.2)) * ((b.1 - (a : Int) * l.1) * (β.2) + (b.2 - (a : Int) * l.2) * (β.1) + (b.2 - (a : Int) * l.2) * (β.2)))) + (((α.1) + (α.2)) * ((b.1 - (a : Int) * l.1) * (β.2) + (b.2 - (a : Int) * l.2) * (β.1) + (b.2 - (a : Int) * l.2) * (β.2)) + (-(α.2)) * ((b.1 - (a : Int) * l.1) * (β.1) - 3 * ((b.2 - (a : Int) * l.2) * (β.2))) + (-(α.2)) * ((b.1 - (a : Int) * l.1) * (β.2) + (b.2 - (a : Int) * l.2) * (β.1) + (b.2 - (a : Int) * l.2) * (β.2)))) + ((a : Int) * ((l.1) * (l.1) + (l.1) * (l.2) + 3 * ((l.2) * (l.2))) - (2 * (((l.1) + (l.2)) * (b.1) - 3 * ((-(l.2)) * (b.2))) + (((l.1) + (l.2)) * (b.2) + (-(l.2)) * (b.1) + (-(l.2)) * (b.2))) + c) * ((β.1) * (β.1) + (β.1) * (β.2) + 3 * ((β.2) * (β.2)))
  lib_int

/-- the swap. -/
theorem swap (a : Nat) (b : Int × Int) (c : Nat) (α β : Int × Int) : H a b c α β = H c (cj b) a β α := by
  show ((a : Int)) * ((α.1) * (α.1) + (α.1) * (α.2) + 3 * ((α.2) * (α.2))) + (2 * (((α.1) + (α.2)) * ((b.1) * (β.1) - 3 * ((b.2) * (β.2))) - 3 * ((-(α.2)) * ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2)))) + (((α.1) + (α.2)) * ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2)) + (-(α.2)) * ((b.1) * (β.1) - 3 * ((b.2) * (β.2))) + (-(α.2)) * ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2)))) + ((c : Int)) * ((β.1) * (β.1) + (β.1) * (β.2) + 3 * ((β.2) * (β.2))) =
    ((c : Int)) * ((β.1) * (β.1) + (β.1) * (β.2) + 3 * ((β.2) * (β.2))) + (2 * (((β.1) + (β.2)) * (((b.1) + (b.2)) * (α.1) - 3 * ((-(b.2)) * (α.2))) - 3 * ((-(β.2)) * (((b.1) + (b.2)) * (α.2) + (-(b.2)) * (α.1) + (-(b.2)) * (α.2)))) + (((β.1) + (β.2)) * (((b.1) + (b.2)) * (α.2) + (-(b.2)) * (α.1) + (-(b.2)) * (α.2)) + (-(β.2)) * (((b.1) + (b.2)) * (α.1) - 3 * ((-(b.2)) * (α.2))) + (-(β.2)) * (((b.1) + (b.2)) * (α.2) + (-(b.2)) * (α.1) + (-(b.2)) * (α.2)))) + ((a : Int)) * ((α.1) * (α.1) + (α.1) * (α.2) + 3 * ((α.2) * (α.2)))
  lib_int

/-- the determinant is unchanged by the shift. -/
theorem det_shift (a : Nat) (b l : Int × Int) (c : Int) :
    (a : Int) * ((a : Int) * en l - tr (ml (cj l) b) + c) - en (b.1 - (a : Int) * l.1, b.2 - (a : Int) * l.2) =
      (a : Int) * c - en b := by
  show (a : Int) * ((a : Int) * ((l.1) * (l.1) + (l.1) * (l.2) + 3 * ((l.2) * (l.2))) - (2 * (((l.1) + (l.2)) * (b.1) - 3 * ((-(l.2)) * (b.2))) + (((l.1) + (l.2)) * (b.2) + (-(l.2)) * (b.1) + (-(l.2)) * (b.2))) + c) - ((b.1 - (a : Int) * l.1) * (b.1 - (a : Int) * l.1) + (b.1 - (a : Int) * l.1) * (b.2 - (a : Int) * l.2) + 3 * ((b.2 - (a : Int) * l.2) * (b.2 - (a : Int) * l.2))) =
    (a : Int) * c - ((b.1) * (b.1) + (b.1) * (b.2) + 3 * ((b.2) * (b.2)))
  lib_int

theorem en_cj (b : Int × Int) : en (cj b) = en b := by
  show ((b.1) + (b.2)) * ((b.1) + (b.2)) + ((b.1) + (b.2)) * (-(b.2)) + 3 * ((-(b.2)) * (-(b.2))) = (b.1) * (b.1) + (b.1) * (b.2) + 3 * ((b.2) * (b.2))
  lib_int

theorem cj_cj (b : Int × Int) : cj (cj b) = b :=
  Prod.ext (show b.1 + b.2 + -b.2 = b.1 by lib_int) (show -(-b.2) = b.2 by lib_int)

theorem H10 (a : Nat) (b : Int × Int) (c : Nat) : H a b c (1, 0) (0, 0) = (a : Int) := by
  show ((a : Int)) * ((1) * (1) + (1) * (0) + 3 * ((0) * (0))) + (2 * (((1) + (0)) * ((b.1) * (0) - 3 * ((b.2) * (0))) - 3 * ((-(0)) * ((b.1) * (0) + (b.2) * (0) + (b.2) * (0)))) + (((1) + (0)) * ((b.1) * (0) + (b.2) * (0) + (b.2) * (0)) + (-(0)) * ((b.1) * (0) - 3 * ((b.2) * (0))) + (-(0)) * ((b.1) * (0) + (b.2) * (0) + (b.2) * (0)))) + ((c : Int)) * ((0) * (0) + (0) * (0) + 3 * ((0) * (0))) = (a : Int)
  lib_int

theorem ne10 : ¬(((1 : Int), (0 : Int)) = (0, 0) ∧ ((0 : Int), (0 : Int)) = (0, 0)) :=
  fun h => Nat.noConfusion (Int.ofNat.inj (show Int.ofNat 1 = Int.ofNat 0 from congrArg Prod.fst h.1))

/-- one reduction step, given λ with 8 N(b − aλ) ≤ 7 a². -/
theorem step (a0 c : Nat) (b l : Int × Int) (w D : Nat)
    (hw : en (b.1 - ((a0 + 1 : Nat) : Int) * l.1, b.2 - ((a0 + 1 : Nat) : Int) * l.2) = (w : Int))
    (hw8 : 8 * w ≤ 7 * ((a0 + 1) * (a0 + 1)))
    (hE : ((a0 + 1 : Nat) : Int) * (c : Int) - en b = (D : Int))
    (IH : ∀ c0 : Nat, c0 + 1 ≤ a0 → ∀ b'' : Int × Int,
      ((c0 + 1 : Nat) : Int) * ((a0 + 1 : Nat) : Int) - en b'' = (D : Int) → Good (c0 + 1) b'' (a0 + 1) D) :
    Good (a0 + 1) b c D := by
  have hd := det_shift (a0 + 1) b l (c : Int)
  rw [hE, hw] at hd
  generalize hc : ((a0 + 1 : Nat) : Int) * en l - tr (ml (cj l) b) + (c : Int) = c' at hd
  have key : ((a0 + 1 : Nat) : Int) * c' = (((D + w) : Nat) : Int) := by
    have e : (((D + w) : Nat) : Int) = (D : Int) + (w : Int) := rfl
    rw [e, ← hd]; lib_int
  match c', key, hc, hd with
  | Int.negSucc k, key, _, _ => exact (BinRed.neg_ne a0 k (D + w) key).elim
  | Int.ofNat c2, key, hc, hd =>
    have keyN : (a0 + 1) * c2 = D + w :=
      Int.ofNat.inj (show Int.ofNat ((a0 + 1) * c2) = Int.ofNat (D + w) from key)
    match Nat.decLe (a0 + 1) c2 with
    | isTrue hac =>
      refine ⟨(1, 0), (0, 0), ne10, a0 + 1, (H10 _ _ _).symm, ?_⟩
      have s1 : 8 * ((a0 + 1) * (a0 + 1)) ≤ 8 * ((a0 + 1) * c2) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hac)
      have s2 : 8 * ((a0 + 1) * c2) = 8 * D + 8 * w := by rw [keyN]; lib_nat
      have s3 : (a0 + 1) * (a0 + 1) + 7 * ((a0 + 1) * (a0 + 1)) ≤ 8 * D + 7 * ((a0 + 1) * (a0 + 1)) := by
        have t : (a0 + 1) * (a0 + 1) + 7 * ((a0 + 1) * (a0 + 1)) = 8 * ((a0 + 1) * (a0 + 1)) := by lib_nat
        rw [t]
        exact Nat.le_trans s1 (Nat.le_trans (Nat.le_of_eq s2) (Nat.add_le_add_left hw8 _))
      exact GaussEuclid.le_cancel _ _ _ s3
    | isFalse hnot =>
      have hlt : c2 ≤ a0 := Nat.le_of_lt_succ (Nat.gt_of_not_le hnot)
      match c2, hlt, keyN, hc, hd with
      | 0, _, _, hc, _ =>
        refine ⟨(-l.1, -l.2), (1, 0), fun h => Nat.noConfusion (Int.ofNat.inj
          (show Int.ofNat 1 = Int.ofNat 0 from congrArg Prod.fst h.2)), 0, ?_, Nat.zero_le _⟩
        have h0 : H (a0 + 1) b c (-l.1, -l.2) (1, 0) =
            ((a0 + 1 : Nat) : Int) * en l - tr (ml (cj l) b) + (c : Int) := by
          show (((a0 + 1 : Nat) : Int)) * ((-l.1) * (-l.1) + (-l.1) * (-l.2) + 3 * ((-l.2) * (-l.2))) + (2 * (((-l.1) + (-l.2)) * ((b.1) * (1) - 3 * ((b.2) * (0))) - 3 * ((-(-l.2)) * ((b.1) * (0) + (b.2) * (1) + (b.2) * (0)))) + (((-l.1) + (-l.2)) * ((b.1) * (0) + (b.2) * (1) + (b.2) * (0)) + (-(-l.2)) * ((b.1) * (1) - 3 * ((b.2) * (0))) + (-(-l.2)) * ((b.1) * (0) + (b.2) * (1) + (b.2) * (0)))) + ((c : Int)) * ((1) * (1) + (1) * (0) + 3 * ((0) * (0))) =
            ((a0 + 1 : Nat) : Int) * ((l.1) * (l.1) + (l.1) * (l.2) + 3 * ((l.2) * (l.2))) - (2 * (((l.1) + (l.2)) * (b.1) - 3 * ((-(l.2)) * (b.2))) + (((l.1) + (l.2)) * (b.2) + (-(l.2)) * (b.1) + (-(l.2)) * (b.2))) + (c : Int)
          lib_int
        exact (h0.trans hc).symm
      | c0 + 1, hle, _, hc, hd =>
        have hc' : ((a0 + 1 : Nat) : Int) * en l - tr (ml (cj l) b) + (c : Int) = ((c0 + 1 : Nat) : Int) := hc
        have hI : ((c0 + 1 : Nat) : Int) * ((a0 + 1 : Nat) : Int) -
            en (cj (b.1 - ((a0 + 1 : Nat) : Int) * l.1, b.2 - ((a0 + 1 : Nat) : Int) * l.2)) = (D : Int) := by
          rw [en_cj]
          have hd' : ((a0 + 1 : Nat) : Int) * ((c0 + 1 : Nat) : Int) - (w : Int) = (D : Int) := hd
          rw [hw, ← hd']; lib_int
        match IH c0 hle _ hI with
        | ⟨x, y, hnz, v, hv, h8⟩ =>
          refine ⟨(y.1 - (ml l x).1, y.2 - (ml l x).2), x, ?_, v, ?_, h8⟩
          · intro h
            apply hnz
            have hx : x = (0, 0) := h.2
            have z : ml l x = (0, 0) := by
              rw [hx]
              exact Prod.ext (show l.1 * 0 - 3 * (l.2 * 0) = 0 by lib_int) (show l.1 * 0 + l.2 * 0 + l.2 * 0 = 0 by lib_int)
            have h1 : y.1 - (ml l x).1 = 0 := congrArg Prod.fst h.1
            have h2 : y.2 - (ml l x).2 = 0 := congrArg Prod.snd h.1
            rw [z] at h1 h2
            have h1' : y.1 - 0 = 0 := h1
            have h2' : y.2 - 0 = 0 := h2
            exact ⟨hx, Prod.ext ((show y.1 = y.1 - 0 by lib_int).trans h1') ((show y.2 = y.2 - 0 by lib_int).trans h2')⟩
          · rw [hv, swap (c0 + 1), cj_cj]
            have hs := shift (a0 + 1) b (c : Int) y x l
            unfold H
            rw [hs, hc']

/-- **Hermitian reduction: v² ≤ 8 D for some nonzero (α, β).** -/
theorem red : ∀ N a0 c : Nat, ∀ b : Int × Int, ∀ D : Nat, a0 + 1 ≤ N →
    ((a0 + 1 : Nat) : Int) * (c : Int) - en b = (D : Int) → Good (a0 + 1) b c D
  | 0, a0, _, _, _, hN, _ => (Nat.not_succ_le_zero a0 hN).elim
  | N + 1, a0, c, b, D, hN, hE =>
    match ORound.oround a0 b.1 b.2 with
    | ⟨l1, l2, w, hw, hw8⟩ =>
      step a0 c b (l1, l2) w D hw hw8 hE
        (fun c0 hc0 b'' h => red N c0 (a0 + 1) b'' D (Nat.le_trans hc0 (Nat.le_of_succ_le_succ hN)) h)

end HermRed

#print axioms HermRed.ml
#print axioms HermRed.cj
#print axioms HermRed.tr
#print axioms HermRed.H
#print axioms HermRed.Good
#print axioms HermRed.shift
#print axioms HermRed.swap
#print axioms HermRed.det_shift
#print axioms HermRed.en_cj
#print axioms HermRed.cj_cj
#print axioms HermRed.H10
#print axioms HermRed.ne10
#print axioms HermRed.step
#print axioms HermRed.red
