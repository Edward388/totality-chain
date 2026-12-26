/-
  lib/acc/AccBkCubeP.lean — T46 shared library, P vs NP cell 5' (round 1167, corrected bridge W66cube'). The pair
  circuit (one MOD_6 gate per pair, top = parity of the count) computes b2 while its count mod 3 is constant on no
  subcube of dimension 2, so mix3_bk's hypothesis is too strong. top_xorP: if at every point of the subcube the top
  phi separates the two parities at the attained residue mod 3 with the same value kappa on even parity, then the
  MOD_6 top equals the XOR of the gates xor kappa there. mix3_bkP: under that hypothesis, a circuit computing bit j of
  the count of the free inputs on the subcube has m^(e+2) <= 2 Kc (e+1) W. This covers a constant residue (mix3_bk) and
  a top that ignores the residue (an XOR top).
    top_xorP, mix3_bkP
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBkCube
namespace LibAccBkCubeP
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXorTop (xsF)
open LibAccSubXor (cntB)
open LibAccGateMerge (xsF_congr)
open LibAccW65Stmt (wiresM)
open LibAccW66Sub (ext)
open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccMix3 (gc v6 gs_zero)
open LibAccBkCube (main_bkS)


/-- **The bridge W66cube' in its exact form.** If at every point of the subcube the top separates the two parities at the
    attained residue mod 3 with the same value kappa on even parity, the MOD_6 top acts there as an XOR top plus kappa. -/
theorem top_xorP (F : Nat → (Nat → Bool) → Bool) (r n' : Nat) (φ : Nat → Bool) (κ : Bool)
    (hκ : ∀ y, φ (md 6 (v6 false (gc F r (ext n' y)))) = κ)
    (hs : ∀ y, φ (md 6 (v6 true (gc F r (ext n' y)))) = !κ) :
    ∀ y, φ (md 6 (gc F r (ext n' y))) = xor (xsF F r (ext n' y)) κ := by
  intro y
  rw [LibAccMix3.md6_split (gc F r (ext n' y)) (gc F r (ext n' y)) (xsF F r (ext n' y)) (LibAccMix3.par_gc F _ r) rfl]
  cases hx : xsF F r (ext n' y)
  · have t := hκ y
    cases κ <;> exact t
  · have t := hs y
    cases κ <;> exact t

/-- **MOD_6 top acting as an XOR top on a subcube: the degree ladder.** Same as mix3_bk with the weaker hypothesis of
    top_xorP (covers both a constant residue mod 3 and a top that ignores the residue). -/
theorem mix3_bkP (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n n' m j e : Nat) (φ : Nat → Bool) (κ : Bool)
    (ha : ∀ g i, a g i < 6) (hn : n' ≤ n) (hj : 2 ^ j = e + 2) (hm : m * (e + 2) ≤ n')
    (hC : ∀ y, φ (md 6 (gc (fun g y => h g (md 6 (sw (a g) y n))) r (ext n' y))) = LibAccBkNz.bk j (cntB y n'))
    (hκ : ∀ y, φ (md 6 (v6 false (gc (fun g y => h g (md 6 (sw (a g) y n))) r (ext n' y)))) = κ)
    (hs : ∀ y, φ (md 6 (v6 true (gc (fun g y => h g (md 6 (sw (a g) y n))) r (ext n' y)))) = !κ) :
    m ^ (e + 2) ≤ 2 * LibAccBkGate.Kc (e + 1) * wiresM a r n := by
  let a' : Nat → Nat → Nat := fun g i => cond (Nat.blt g r) (a g i) 0
  let h' : Nat → Nat → Bool := fun g v => xor (cond (Nat.blt g r) (h g v) κ) false
  have ha' : ∀ g i, a' g i < 6 := fun g i => by
    show cond (Nat.blt g r) (a g i) 0 < 6
    cases Nat.blt g r
    · exact Nat.succ_pos 5
    · exact ha g i
  have xr : ∀ y, xsF (fun g y => h' g (md 6 (sw (a' g) y n))) r y = xsF (fun g y => h g (md 6 (sw (a g) y n))) r y :=
    fun y => xsF_congr _ _ y r (fun g hg => by
      have hb : Nat.blt g r = true := Nat.ble_eq_true_of_le hg
      show xor (cond (Nat.blt g r) (h g (md 6 (sw (fun i => cond (Nat.blt g r) (a g i) 0) y n))) κ) false = _
      rw [hb]; exact Bool.xor_false _)
  have last : ∀ y, h' r (md 6 (sw (a' r) y n)) = κ := fun y => by
    show xor (cond (Nat.blt r r) _ κ) false = κ
    rw [LibAccMix3.mix3S.blt_self r]; exact Bool.xor_false _
  have hC' : ∀ y, xsF (fun g y => h' g (md 6 (sw (a' g) y n))) (r + 1) (ext n' y) = LibAccBkNz.bk j (cntB y n') :=
    fun y => by
      show xor (xsF (fun g y => h' g (md 6 (sw (a' g) y n))) r (ext n' y)) (h' r (md 6 (sw (a' r) (ext n' y) n))) = _
      rw [xr, last, ← hC y]
      exact (top_xorP _ r n' φ κ hκ hs y).symm
  have mm := main_bkS h' a' (r + 1) n n' m j e ha' hn hj hm hC'
  have hw : wiresM a' (r + 1) n = wiresM a r n := by
    show gsum (fun g => gsum (fun e => ind (!Nat.beq (a' g e) 0)) n) r + gsum (fun e => ind (!Nat.beq (a' r e) 0)) n
      = gsum (fun g => gsum (fun e => ind (!Nat.beq (a g e) 0)) n) r
    have z : gsum (fun e => ind (!Nat.beq (a' r e) 0)) n = 0 := by
      rw [gsum_congr _ (fun _ => 0) n (fun e _ => by
        show ind (!Nat.beq (cond (Nat.blt r r) (a r e) 0) 0) = 0
        rw [LibAccMix3.mix3S.blt_self r]; rfl)]
      exact gs_zero n
    rw [z, Nat.add_zero]
    exact gsum_congr _ _ r (fun g hg => by
      have hb : Nat.blt g r = true := Nat.ble_eq_true_of_le hg
      exact gsum_congr _ _ n (fun e _ => by
        show ind (!Nat.beq (cond (Nat.blt g r) (a g e) 0) 0) = _
        rw [hb]; rfl))
  rw [hw] at mm; exact mm

end LibAccBkCubeP

#print axioms LibAccBkCubeP.top_xorP
#print axioms LibAccBkCubeP.mix3_bkP
