/-
  lib/acc/AccSepLB2.lean — T46 shared library, P vs NP cell 5' (round 1358, separation for the second count bit).
  sepL_b2: AccSepLH.sepL_hard with the hard point from AccZs4Quad.zs4_quad. A layered MOD_6 circuit (layers L, NGood,
  cnt0 <= n, F = FB r L separating forms) cannot compute a function f that differs from f(0^n) at every 0/1 point whose
  number of ones is 2 or 3 mod 4, once (28 F + 11)(10 F + 1) <= n. b2v x n: the second bit of the count of ones of x
  below n. sepLX_b2: the same on a subcube P (others 0) for b2v; sepLXR_b2: the RN form (AccReachN).
    b2v (definition); tb, sw_sumN, sepL_b2, b2v_sep, sepLX_b2, sepLXR_b2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSepLH
import lib.acc.AccZs4Quad
import lib.acc.AccReachN
namespace LibAccSepLB2
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccCoverB (sumN)
open LibAccDep2Sep (gsum gsum_congr cntS selF)
open LibAccDep2Sub (emb sw_emb)
open LibAccDep3Red (bv)
open LibAccDepGen (lay up up_congr)
open LibAccLayAff (SLay lays cnt0)
open LibAccSepL (FB FG NGood Z)

/-- the second bit of the number of ones of x below n. -/
def b2v (x : Nat → Bool) (n : Nat) : Bool := Nat.ble 2 (md 4 (sw (fun _ => 1) x n))

theorem tb : ∀ v : Nat, v ≤ 1 → cond (Nat.beq v 1) 1 0 = v
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero k)

theorem sw_sumN (w : Nat → Nat) (x : Nat → Bool) (n : Nat) : sw w x n = sumN (fun j => cond (x j) 1 0 * w j) n := by
  rw [← LibAccSep3D.sumG_sw (fun l _ => w l) x 0 n]
  exact LibAccZs4B.sumG_sumN (fun l _ => w l) x 0 n

/-- **Separation for count-bit targets.** -/
theorem sepL_b2 (n r : Nat) (L : List SLay) (T : Nat → Bool) (f : (Nat → Bool) → Bool)
    (h0 : cnt0 r L ≤ n)
    (hN : NGood n r L (fun _ => 0) LibAccDep2OrW.eb)
    (hn : (28 * FB r L + 11) * (10 * FB r L + 1) ≤ n)
    (hf : ∀ x : Nat → Bool, (md 4 (sw (fun _ => 1) x n) = 2 ∨ md 4 (sw (fun _ => 1) x n) = 3) →
      f x ≠ f (fun _ => false))
    (hc : ∀ x, T (md 6 (gsum (LibAccDepGen.up (lays L) (fun t => cond (x t) 1 0)) r)) = f x) : False := by
  obtain ⟨x, hx1, hxz, hxs⟩ := LibAccZs4Quad.zs4_quad n (FB r L) (fun l b => FG r L (fun _ => 0) LibAccDep2OrW.eb b l) hn
  have hcv : ∀ (w : Nat → Nat), sw w (fun j => Nat.beq (x j) 1) n = sumN (fun j => x j * w j) n := fun w => by
    rw [sw_sumN]
    exact LibAccTernPar.sum_congr _ _ n (fun j hj => by rw [tb (x j) (hx1 j hj)])
  refine LibAccSepLH.sepL_hard n r L T f h0 hN ⟨fun j => Nat.beq (x j) 1, fun k hk => ?_, hf _ ?_⟩ hc
  · rw [hcv]
    exact hxz k hk
  · rw [hcv, LibAccTernPar.sum_congr (fun j => x j * 1) x n (fun j _ => Nat.mul_one _)]
    exact hxs

theorem b2v_sep (x : Nat → Bool) (n : Nat) (h : md 4 (sw (fun _ => 1) x n) = 2 ∨ md 4 (sw (fun _ => 1) x n) = 3) :
    b2v x n ≠ b2v (fun _ => false) n := by
  have z : sw (fun _ => 1) (fun _ => false) n = 0 := LibAccSep3.sw_false _ n
  unfold b2v
  rw [z]
  match h with
  | .inl h2 => rw [h2]; exact fun q => Bool.noConfusion q
  | .inr h3 => rw [h3]; exact fun q => Bool.noConfusion q

/-- **The subcube form**: a depth-(|L|+1) MOD_6 circuit computing b2v cannot satisfy NGood on P with
  |P| >= (28 F + 11)(10 F + 1). -/
theorem sepLX_b2 (n r : Nat) (ab hb : Nat → Nat → Nat) (S1 : Nat → Bool) (L : List SLay) (T : Nat → Bool)
    (P : Nat → Bool)
    (hN : NGood (cntS P n) r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) (fun _ => 0)
      LibAccDep2OrW.eb)
    (hn : (28 * FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) + 11) *
      (10 * FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) + 1) ≤ cntS P n)
    (hc : ∀ x, T (md 6 (gsum (up (lays L) (fun t => bv n ab hb t x)) r)) = b2v x n) : False := by
  refine sepL_b2 (cntS P n) r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) T
    (fun y => b2v (emb P y) n) (Nat.le_refl _) hN hn (fun y hy => ?_) (fun y => ?_)
  · have e0 : sw (fun _ => 1) (emb P y) n = sw (fun _ => 1) y (cntS P n) := sw_emb P (fun _ => 1) y n
    have e1 : sw (fun _ => 1) (emb P (fun _ => false)) n = sw (fun _ => 1) (fun _ => false) (cntS P n) :=
      sw_emb P (fun _ => 1) (fun _ => false) n
    show Nat.ble 2 (md 4 (sw (fun _ => 1) (emb P y) n)) ≠ Nat.ble 2 (md 4 (sw (fun _ => 1) (emb P (fun _ => false)) n))
    rw [e0, e1]
    exact b2v_sep y (cntS P n) hy
  · show T (md 6 (gsum (up (lays L) (lay (cntS P n) (fun t i => ab t (selF P n i)) hb (fun s => cond (y s) 1 0))) r)) = _
    have hv : ∀ t, lay (cntS P n) (fun t i => ab t (selF P n i)) hb (fun s => cond (y s) 1 0) t = bv n ab hb t (emb P y) :=
      fun t => by
        rw [LibAccSepLX.lay_bv]
        show hb t (md 6 (sw (fun i => ab t (selF P n i)) y (cntS P n))) = hb t (md 6 (sw (ab t) (emb P y) n))
        rw [sw_emb P (ab t) y n]
    rw [gsum_congr _ _ r (fun i _ => up_congr (lays L) _ _ hv i)]
    exact hc (emb P y)

theorem sepLXR_b2 (n r : Nat) (ab hb : Nat → Nat → Nat) (S1 : Nat → Bool) (L : List SLay) (T : Nat → Bool)
    (P : Nat → Bool)
    (hR : LibAccReachN.RN (cntS P n) r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) (fun t j => j = t))
    (hn : (28 * FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) + 11) *
      (10 * FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) + 1) ≤ cntS P n)
    (hc : ∀ x, T (md 6 (gsum (up (lays L) (fun t => bv n ab hb t x)) r)) = b2v x n) : False :=
  sepLX_b2 n r ab hb S1 L T P
    (LibAccReachN.ngood_of _ r _ _ _ _ (fun t j hz => LibAccReachN.eb_supp t j hz) hR) hn hc

end LibAccSepLB2

#print axioms LibAccSepLB2.tb
#print axioms LibAccSepLB2.sw_sumN
#print axioms LibAccSepLB2.sepL_b2
#print axioms LibAccSepLB2.b2v_sep
#print axioms LibAccSepLB2.sepLX_b2
#print axioms LibAccSepLB2.sepLXR_b2
