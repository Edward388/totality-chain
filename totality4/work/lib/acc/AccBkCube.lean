/-
  lib/acc/AccBkCube.lean — T46 shared library, P vs NP cell 5' (round 1162, W66mix route (4)). **The degree ladder on
  a subcube, and for a MOD_6 top on a mod-3-constant subcube.** main_bkS: if an XOR of MOD_6 gates (weights < 6) on
  n inputs computes bit j of the count of the free inputs on the subcube ext n' (inputs from n' on fixed to 1), with
  2^j = e + 2 and m (e + 2) <= n', then m^(e+2) <= 2 Kc (e+1) W, W the wires of the whole circuit (the fixed part moves
  into the gate functions as in AccW66Sub.main_genS, then AccBkMain.main_bk). mix3_bk: the same bound for a MOD_6 top
  phi(count of gates on, mod 6) when the count is constant mod 3 on the subcube and phi separates the two parities
  there (AccMix3.top_xor turns the top into an XOR plus one constant gate with no wires).
    main_bkS, mix3_bk
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMix3
import lib.acc.AccBkMain
namespace LibAccBkCube
set_option autoImplicit false

open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXorTop (xsF)
open LibAccSubXor (cntB)
open LibAccGateMerge (xsF_congr)
open LibAccSig3Xor (xsF_comp)
open LibAccW65Stmt (wiresM)
open LibAccW66Sub (ext tl sw_ext)

/-- **main_bk on a subcube.** If an XOR of MOD_6 gates (weights below 6) on n inputs computes bit j of the count of the
    free inputs on the subcube where the inputs from n' on are fixed to 1, with 2^j = e + 2 and m (e + 2) <= n', then
    m^(e+2) <= 2 Kc (e+1) W with W the wires of the whole circuit. -/
theorem main_bkS (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n n' m j e : Nat) (ha : ∀ g i, a g i < 6)
    (hn : n' ≤ n) (hj : 2 ^ j = e + 2) (hm : m * (e + 2) ≤ n')
    (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r (ext n' y) = LibAccBkNz.bk j (cntB y n')) :
    m ^ (e + 2) ≤ 2 * LibAccBkGate.Kc (e + 1) * wiresM a r n := by
  obtain ⟨k, hk⟩ := Nat.le.dest hn
  let h' : Nat → Nat → Bool := fun g v => h g (md 6 (tl (a g) n' k + v))
  have gate : ∀ y g, h' g (md 6 (sw (a g) y n')) = h g (md 6 (sw (a g) (ext n' y) n)) := fun y g => by
    show h g (md 6 (tl (a g) n' k + md 6 (sw (a g) y n'))) = _
    rw [← hk, sw_ext, LibMod.md_add_r (by decide), Nat.add_comm (tl (a g) n' k)]
  have hC' : ∀ y, xsF (fun g y => h' g (md 6 (sw (a g) y n'))) r y = LibAccBkNz.bk j (cntB y n') := fun y => by
    rw [xsF_congr _ (fun i y => (fun i y => h i (md 6 (sw (a i) y n))) i (ext n' y)) y r (fun i _ => gate y i),
      xsF_comp (fun i y => h i (md 6 (sw (a i) y n))) (ext n') y r]
    exact hC y
  refine Nat.le_trans (LibAccBkMain.main_bk h' a r n' m j e ha hj hm hC') (Nat.mul_le_mul_left _ ?_)
  exact LibAccW65Sum.gs_le _ _ r (fun g _ => LibAccB3Main.pre_le _ n' n hn)

open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccMix3 (gc v6 top_xor gs_zero)

/-- **MOD_6 top on a mod-3-constant subcube: the degree ladder.** Bottom gates h_g((sum a_g y) mod 6), a_g < 6, top
    phi(count of gates on, mod 6). If on the subcube ext n' the count is constant mod 3 (residue of c), phi separates
    the two parities at that residue, and the circuit computes bit j of the count of the free inputs there, with
    2^j = e + 2 and m (e + 2) <= n', then m^(e+2) <= 2 Kc (e+1) W. -/
theorem mix3_bk (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n n' m j e c : Nat) (φ : Nat → Bool)
    (ha : ∀ g i, a g i < 6) (hn : n' ≤ n) (hj : 2 ^ j = e + 2) (hm : m * (e + 2) ≤ n')
    (hC : ∀ y, φ (md 6 (gc (fun g y => h g (md 6 (sw (a g) y n))) r (ext n' y))) = LibAccBkNz.bk j (cntB y n'))
    (h3 : ∀ y, md 3 (gc (fun g y => h g (md 6 (sw (a g) y n))) r (ext n' y)) = md 3 c)
    (hψ : φ (md 6 (v6 false c)) ≠ φ (md 6 (v6 true c))) :
    m ^ (e + 2) ≤ 2 * LibAccBkGate.Kc (e + 1) * wiresM a r n := by
  let t0 := φ (md 6 (v6 false c))
  let a' : Nat → Nat → Nat := fun g i => cond (Nat.blt g r) (a g i) 0
  let h' : Nat → Nat → Bool := fun g v => xor (cond (Nat.blt g r) (h g v) t0) false
  have ha' : ∀ g i, a' g i < 6 := fun g i => by
    show cond (Nat.blt g r) (a g i) 0 < 6
    cases Nat.blt g r
    · exact Nat.succ_pos 5
    · exact ha g i
  have xr : ∀ y, xsF (fun g y => h' g (md 6 (sw (a' g) y n))) r y = xsF (fun g y => h g (md 6 (sw (a g) y n))) r y :=
    fun y => xsF_congr _ _ y r (fun g hg => by
      have hb : Nat.blt g r = true := Nat.ble_eq_true_of_le hg
      show xor (cond (Nat.blt g r) (h g (md 6 (sw (fun i => cond (Nat.blt g r) (a g i) 0) y n))) t0) false = _
      rw [hb]; exact Bool.xor_false _)
  have last : ∀ y, h' r (md 6 (sw (a' r) y n)) = t0 := fun y => by
    show xor (cond (Nat.blt r r) _ t0) false = t0
    rw [LibAccMix3.mix3S.blt_self r]; exact Bool.xor_false _
  have hC' : ∀ y, xsF (fun g y => h' g (md 6 (sw (a' g) y n))) (r + 1) (ext n' y) = LibAccBkNz.bk j (cntB y n') :=
    fun y => by
      show xor (xsF (fun g y => h' g (md 6 (sw (a' g) y n))) r (ext n' y)) (h' r (md 6 (sw (a' r) (ext n' y) n))) = _
      rw [xr, last]
      exact top_xor _ r n' c φ (fun y => LibAccBkNz.bk j (cntB y n')) hC h3 hψ y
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

end LibAccBkCube

#print axioms LibAccBkCube.main_bkS
#print axioms LibAccBkCube.mix3_bk
