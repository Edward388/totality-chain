/-
  lib/acc/AccBlkZsQL.lean — T46 shared library, P vs NP cell 5' (round 1027, wall W60: linear zero-sum blocks).
  For a prime q = k + 1 with 10r+1 <= k, any k (10r+1) vectors of length r have a subset whose sum vanishes mod 6 in
  every coordinate and whose size is 1 mod q (blk_zs_qL). Same proof as AccBlkZsQ.blk_zs_q with the quadratic
  Davenport block (2r+1)(r+1) replaced by the linear one, 10r+1 (uflatL from AccDavLin.dav_lin): the block loss of
  the depth induction becomes k (10r+1), linear in the number r of large gates. Lean 4 core only, no axioms.
-/
import lib.acc.AccBlkZsQ
import lib.acc.AccTB6Z
namespace LibAccBlkZsQL
set_option autoImplicit false

open LibMod
open LibAccMod2Affine (sw sw_congr)
open LibAccDepModP (natS)
open LibAccOrDav (sw_false sw_natS sw_blocks xB xB_at natS_eq dc_term)
open LibAccBlkZsQ (sw_and sw_one_le sw_one_pos)

theorem sumG_sw (g : Nat → Nat → Nat) (x : Nat → Bool) (b : Nat) : ∀ n, LibAccDavCover.sumG g x b n = sw (fun l => g l b) x n
  | 0 => rfl
  | n + 1 => by
    show LibAccDavCover.sumG g x b n + cond (x n) (g n b) 0 = sw (fun l => g l b) x n + cond (x n) (g n b) 0
    rw [sumG_sw g x b n]

/-- **Flat linear Davenport mod 6: 10r+1 vectors have a nonempty zero-sum subset** (AccDavLin.dav_lin). -/
theorem uflatL (r : Nat) (A : Nat → Nat → Nat) :
    ∃ y : Nat → Bool, (∀ j, j < r → md 6 (sw (fun i => A i j) y (10 * r + 1)) = 0) ∧
      ∃ i, i < 10 * r + 1 ∧ y i = true := by
  obtain ⟨x, hx, hz⟩ := LibAccDavLin.dav_lin (10 * r + 1) r (fun i j => A i j) (Nat.le_refl _)
  exact ⟨x, fun j hj => (congrArg (md 6) (sumG_sw (fun i j => A i j) x j (10 * r + 1))).symm.trans
    (LibAccTB6Z.allZ6_t _ r hz j hj), LibAccTB6Z.anyT_t x _ hx⟩

/-- group of i: e picks groups, Y g the subset inside group g. -/
def xselL (B : Nat) (e : Nat → Bool) (Y : Nat → Nat → Bool) (i : Nat) : Bool := e (dv B i) && Y (dv B i) (md B i)

/-- **Zero-sum subsets of size 1 mod a prime q > 10r+1 (linear Davenport).** -/
theorem blk_zs_qL (k : Nat) (hp : LibZp.Prime1 k) (r : Nat) (hB : (10 * r + 1) ≤ k) (A : Nat → Nat → Nat) :
    ∃ x : Nat → Bool, (∀ j, j < r → md 6 (sw (fun i => A i j) x (k * ((10 * r + 1)))) = 0) ∧
      md (k + 1) (sw (fun _ => 1) x (k * ((10 * r + 1)))) = md (k + 1) 1 := by
  obtain ⟨Y, hY⟩ := LibAccSDav6.famT (fun g (y : Nat → Bool) =>
      (∀ j, j < r → md 6 (sw (fun i => A (g * ((10 * r + 1)) + i) j) y ((10 * r + 1))) = 0) ∧
      ∃ i, i < (10 * r + 1) ∧ y i = true)
    (fun g => uflatL r (fun i j => A (g * ((10 * r + 1)) + i) j)) (fun _ => false) k
  have Bpos : 0 < (10 * r + 1) := Nat.succ_pos _
  have hf : ∀ g, g < k → md (k + 1) (sw (fun _ => 1) (Y g) ((10 * r + 1))) ≠ 0 := by
    intro g hg
    obtain ⟨i, hi, hy⟩ := (hY g hg).2
    have p := sw_one_pos (Y g) _ i hi hy
    have u := sw_one_le (Y g) ((10 * r + 1))
    rw [md_of_lt (pos k) (Nat.lt_of_le_of_lt (Nat.le_trans u hB) (Nat.lt_succ_self k))]
    exact Nat.ne_of_gt p
  obtain ⟨e, he⟩ := LibAccCDCover.cd_cover k hp (fun g => sw (fun _ => 1) (Y g) ((10 * r + 1))) hf 1
  have hx : ∀ g t, t < (10 * r + 1) →
      xselL ((10 * r + 1)) e Y (g * ((10 * r + 1)) + t) = (e g && Y g t) := by
    intro g t ht
    have hu := md_unique ht (show g * ((10 * r + 1)) + t = (10 * r + 1) * g + t by lib_nat)
    show (e (dv _ _) && Y (dv _ _) (md _ _)) = _
    rw [hu.1, hu.2]
  refine ⟨xselL ((10 * r + 1)) e Y, ?_, ?_⟩
  · intro j hj
    rw [sw_blocks]
    have c := LibAccSDav6.natS_cong 6 (by decide)
      (fun g => sw (fun t => A (g * ((10 * r + 1)) + t) j)
        (fun t => xselL ((10 * r + 1)) e Y (g * ((10 * r + 1)) + t)) ((10 * r + 1)))
      (fun _ => 0) k (fun g hg => by
      show md 6 (sw _ (fun t => xselL ((10 * r + 1)) e Y (g * ((10 * r + 1)) + t)) _) = md 6 0
      rw [sw_congr _ _ (fun t => e g && Y g t) _ (fun t ht => hx g t ht), sw_and]
      cases hE : e g
      · rfl
      · show md 6 (sw _ (Y g) _) = md 6 0
        rw [(hY g hg).1 j hj]; rfl)
    rw [c, LibAccSDav6.natS_zero]; rfl
  · rw [sw_blocks, ← he, sw_natS]
    rw [natS_eq _ (fun t => cond (e t) (sw (fun _ => 1) (Y t) ((10 * r + 1))) 0) k (fun g _ => by
      show sw _ (fun t => xselL ((10 * r + 1)) e Y (g * ((10 * r + 1)) + t)) _ = _
      rw [sw_congr _ _ (fun t => e g && Y g t) _ (fun t ht => hx g t ht), sw_and])]


end LibAccBlkZsQL

#print axioms LibAccBlkZsQL.sumG_sw
#print axioms LibAccBlkZsQL.uflatL
#print axioms LibAccBlkZsQL.xselL
#print axioms LibAccBlkZsQL.blk_zs_qL
