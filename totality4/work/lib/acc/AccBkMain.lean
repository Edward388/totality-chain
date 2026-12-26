/-
  lib/acc/AccBkMain.lean — T46 shared library, P vs NP cell 5' (round 972, W66deg D3). **The degree ladder for
  XOR-of-MOD_6.** main_bk: if an XOR of MOD_6 gates (weights below 6) computes bit j of the count of n inputs, with
  2^j = e + 2 and m (e + 2) <= n, then m^(e+2) <= 2 Kc (e+1) W, W the number of wires and
  Kc (e+1) = 2^(e+3) (e+2)^(e+3): every 2^j-tuple of blocks must be kept alive (AccB3Main.cover4 with
  AccBkNz.bk_nz), while one gate keeps at most 2^n Kc S of them (AccBkGate.gateB, gateB0). w66deg states it as the
  proposition W66deg. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBkGate
namespace LibAccBkMain
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXorTop (xsF)
open LibAccSubXor (cntB)
open LibAccDep2Sep (gsum)
open LibAccSurvQ (sv)
open LibAccBkNz (memL)
open LibAccBkGate (TB TB_le TB_const TB_gsum Kc gateB gateB0)
open LibAccW65Stmt (wiresM)

/-- **W66deg: an XOR of MOD_6 gates computing bit j of the count (2^j = e + 2) on n >= m (e + 2) inputs has
    m^(e+2) <= 2 Kc (e+1) W wires.** -/
theorem main_bk (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n m j e : Nat) (ha : ∀ g i, a g i < 6)
    (hj : 2 ^ j = e + 2) (hm : m * (e + 2) ≤ n)
    (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = LibAccBkNz.bk j (cntB y n)) :
    m ^ (e + 2) ≤ 2 * Kc (e + 1) * wiresM a r n := by
  have big : TB m (e + 2) (fun _ => 2 ^ n)
      ≤ TB m (e + 2) (fun L => gsum (fun g => gsum (fun j' => sv (a g) j' (memL L) n) 3) r) :=
    TB_le m (e + 2) _ _ (fun L ⟨hnd, hlen, hlt⟩ =>
      LibAccB3Main.cover4 (fun z => LibAccBkNz.bk j (cntB z n)) h a r n ha hC (memL L) (fun β =>
        LibAccBkNz.bk_nz j n L β (by rw [hlen, hj]) hnd (fun p hp => Nat.lt_of_lt_of_le (hlt p hp) hm)))
  rw [TB_const, TB_gsum m r] at big
  have per : gsum (fun g => TB m (e + 2) (fun L => gsum (fun j' => sv (a g) j' (memL L) n) 3)) r
      ≤ gsum (fun g => 2 * Kc (e + 1) * LibAccW65Sum.S (a g) n * 2 ^ n) r :=
    LibAccW65Sum.gs_le _ _ r (fun g _ => by
      rw [TB_gsum m 3 (e + 2) (fun j' L => sv (a g) j' (memL L) n), LibAccB3Main.sum3, gateB0 (a g) m n e hm]
      have b1 := gateB (a g) (ha g) 1 (Or.inl rfl) m n (e + 1) hm
      have b2 := gateB (a g) (ha g) 2 (Or.inr rfl) m n (e + 1) hm
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_refl 0) b1) b2) (Nat.le_of_eq ?_)
      generalize 2 ^ n = P; generalize Kc (e + 1) = K; generalize LibAccW65Sum.S (a g) n = s; lib_nat)
  have tot : gsum (fun g => 2 * Kc (e + 1) * LibAccW65Sum.S (a g) n * 2 ^ n) r = 2 * Kc (e + 1) * wiresM a r n * 2 ^ n := by
    rw [LibAccW65Sum.gs_mulr (fun g => 2 * Kc (e + 1) * LibAccW65Sum.S (a g) n) (2 ^ n) r,
      LibAccW65Sum.gs_mull (fun g => LibAccW65Sum.S (a g) n) (2 * Kc (e + 1)) r]
    rfl
  have fin := Nat.le_trans big (Nat.le_trans per (Nat.le_of_eq tot))
  have fin' : 2 ^ n * m ^ (e + 2) ≤ 2 ^ n * (2 * Kc (e + 1) * wiresM a r n) := by
    rw [Nat.mul_comm (2 ^ n), Nat.mul_comm (2 ^ n)]; exact fin
  exact Nat.le_of_mul_le_mul_left fin' (LibAccW65Sum.gs_pos n)

/-- The statement W66deg (PNP_MAG round 965 plan): the degree ladder for XOR-of-MOD_6. -/
def W66deg : Prop :=
  ∀ (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n m j e : Nat), (∀ g i, a g i < 6) → 2 ^ j = e + 2 →
    m * (e + 2) ≤ n → (∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = LibAccBkNz.bk j (cntB y n)) →
    m ^ (e + 2) ≤ 2 * Kc (e + 1) * wiresM a r n

theorem w66deg : W66deg := fun h a r n m j e ha hj hm hC => main_bk h a r n m j e ha hj hm hC

end LibAccBkMain

#print axioms LibAccBkMain.main_bk
#print axioms LibAccBkMain.W66deg
#print axioms LibAccBkMain.w66deg
