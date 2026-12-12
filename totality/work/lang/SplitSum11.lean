/-
  lang/SplitSum11 — T51 / G4 (b2), (E1b uniform) step (L3) at a split prime p = 2m + 3: with a root r of
  r² − r + 3 = 0, e (1 − 2r) = 1 and π ∈ O of norm p with φ₁(π) = 0,
    wsum_split   Σ_c [N c = −1] = p − 1                          (Φ: #{c₁c₂ = −1} = Σ_{c₁ ≠ 0} 1)
    per_x        [N x = p N] cnt(x) + [x ∈ πO ⊕ π̄O] + [x ∈ π̄O ⊕ πO] = [N x = p N] + p [p | x ∧ N x = p N]
                 (lang/SplitAsm11.split_asm when x ≢ 0, the p − 1 + 2 = p + 1 lines when x ≡ 0; π-divisibility
                 read off mod p by lang/PiRed11)
    split_left   the box sums of per_x.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.PiRed11
import lang.InertRow11
import lib.RingTac
import lib.IntRing

namespace SplitSum11

open FTAChain ZMod YMChain FiniteRecChain BijCount
open LibRing (castZ)
open Euc11 (en)
open HermRed (ml cj)
open SplitPhi11 (phi1 phi2)
open ScaleCnt11 (qn)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

theorem phi0 (r : Zp (2 * m + 1 + 1)) : SplitAsm11.Phi m r ((𝔽).zero, (𝔽).zero) = ((𝔽).zero, (𝔽).zero) :=
  Prod.ext (show (𝔽).add (𝔽).zero ((𝔽).mul (𝔽).zero r) = (𝔽).zero by lib_ring)
    (show (𝔽).add (𝔽).zero ((𝔽).mul (𝔽).zero ((𝔽).add (𝔽).one ((𝔽).neg r))) = (𝔽).zero by lib_ring)

/-- **Σ_c [N c = −1] = p − 1 at a split prime.** -/
theorem wsum_split (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero)
    (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one) :
    sumK ZZ (CountC11.wc m) (Pairs.pL m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1 := by
  have t : ∀ c, CountC11.wc m c
      = SplitCnt11.T m (𝔽).zero (𝔽).zero (𝔽).zero (𝔽).zero (SplitAsm11.Phi m r c).1 (SplitAsm11.Phi m r c).2 := by
    intro c
    have h := SplitAsm11.term m r e hr he ((𝔽).zero, (𝔽).zero) ((𝔽).zero, (𝔽).zero) c
    rw [InertRow11.mz m c, Pairs.dg_one _ _ rfl, phi0] at h
    calc CountC11.wc m c = (LibInt.intR).mul (CountC11.wc m c) 1 := by
          show _ = CountC11.wc m c * 1
          generalize CountC11.wc m c = w
          lib_int
      _ = _ := h
  rw [sumK_ext ZZ _ _ t,
    reindex LibInt.intR (Pairs.pL m) (Pairs.complete_prod m) (SplitAsm11.Phi m r) (SplitAsm11.Psi m r e)
      (SplitAsm11.psi_phi m r e he) (SplitAsm11.phi_psi m r e he)
      (fun d => SplitCnt11.T m (𝔽).zero (𝔽).zero (𝔽).zero (𝔽).zero d.1 d.2)]
  unfold Pairs.pL
  rw [Pairs.sum_prodL]
  have inner : ∀ c1 : Zp (2 * m + 1 + 1),
      sumK LibInt.intR (fun c2 => SplitCnt11.T m (𝔽).zero (𝔽).zero (𝔽).zero (𝔽).zero (c1, c2).1 (c1, c2).2)
          (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1))
        = 1 - delta LibInt.intR c1 (𝔽).zero := by
    intro c1
    have e1 : ∀ c2, SplitCnt11.T m (𝔽).zero (𝔽).zero (𝔽).zero (𝔽).zero (c1, c2).1 (c1, c2).2
        = SplitCnt11.dl m ((𝔽).add ((𝔽).mul c1 c2) (𝔽).one) (𝔽).zero := by
      intro c2
      show SplitCnt11.dl m ((𝔽).add ((𝔽).mul c1 c2) (𝔽).one) (𝔽).zero
          * (SplitCnt11.dl m ((𝔽).mul c1 (𝔽).zero) (𝔽).zero * SplitCnt11.dl m ((𝔽).mul c2 (𝔽).zero) (𝔽).zero) = _
      rw [SplitCnt11.dl_mz_eq m c1 _ rfl, SplitCnt11.dl_mz_eq m c2 _ rfl]
      generalize SplitCnt11.dl m ((𝔽).add ((𝔽).mul c1 c2) (𝔽).one) (𝔽).zero = t
      show t * (1 * 1) = t
      lib_int
    rw [sumK_ext LibInt.intR _ _ e1]
    by_cases hc : c1 = (𝔽).zero
    · rw [Pairs.dg_one _ _ hc, hc]
      exact SplitCnt11.inner_zero m
    · rw [Pairs.dg_zero _ _ hc]
      exact (SplitCnt11.inner_ne m hpr c1 hc).trans (show (1 : Int) = 1 - 0 by lib_int)
  rw [sumK_ext LibInt.intR _ _ inner]
  have hone : sumK LibInt.intR (fun c1 => (LibInt.intR).add (1 - delta LibInt.intR c1 (𝔽).zero) (delta LibInt.intR c1 (𝔽).zero))
      (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)) = ((2 * m + 1 + 1 + 1 : Nat) : Int) :=
    (sumK_ext LibInt.intR _ (fun _ => (1 : Int)) (fun c1 => by
      show 1 - delta LibInt.intR c1 (𝔽).zero + delta LibInt.intR c1 (𝔽).zero = 1
      generalize delta LibInt.intR c1 (𝔽).zero = t
      lib_int) _).trans (LinCount.ones1 m (2 * m + 1 + 1 + 1))
  have hd : sumK LibInt.intR (fun c1 => delta LibInt.intR c1 (𝔽).zero) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)) = 1 :=
    CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (𝔽).zero
  have hs : sumK LibInt.intR (fun c1 => 1 - delta LibInt.intR c1 (𝔽).zero) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)) + 1
      = ((2 * m + 1 + 1 + 1 : Nat) : Int) :=
    calc _ = (LibInt.intR).add (sumK LibInt.intR (fun c1 => 1 - delta LibInt.intR c1 (𝔽).zero) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)))
            (sumK LibInt.intR (fun c1 => delta LibInt.intR c1 (𝔽).zero) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1))) := by
          rw [hd]; rfl
      _ = _ := (sumK_add LibInt.intR (fun c1 => 1 - delta LibInt.intR c1 (𝔽).zero) (fun c1 => delta LibInt.intR c1 (𝔽).zero)
            (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1))).symm
      _ = _ := hone
  generalize sumK LibInt.intR (fun c1 => 1 - delta LibInt.intR c1 (𝔽).zero) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)) = S at hs
  calc S = (S + 1) - 1 := by lib_int
    _ = ((2 * m + 1 + 1 + 1 : Nat) : Int) - 1 := by rw [hs]

/-- the two π-ideal indicators. -/
def P1 (π : Int × Int) (N : Nat) (x : P4) : Int := PiCnt11.PP (2 * m + 1 + 1) N π (cj π) x
def P2 (π : Int × Int) (N : Nat) (x : P4) : Int := PiCnt11.PP (2 * m + 1 + 1) N (cj π) π x

theorem cnt_zero (x : P4) (h1 : RedO11.red m x.1 = ((𝔽).zero, (𝔽).zero)) (h2 : RedO11.red m x.2 = ((𝔽).zero, (𝔽).zero)) :
    DoubleCnt11.cnt m x = sumK ZZ (CountC11.wc m) (Pairs.pL m) := by
  unfold DoubleCnt11.cnt
  rw [h1, h2]
  exact sumK_ext ZZ _ _ (fun c => by
    rw [InertRow11.mz m c, Pairs.dg_one _ _ rfl]
    show CountC11.wc m c * 1 = CountC11.wc m c
    generalize CountC11.wc m c = t
    lib_int) _

/-- a π-indicator is the dz of the Φ-coordinates (given N x = p N). -/
theorem pp_dz (N : Nat) (ρ σ : Int × Int) (x : P4) (hq : qn x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int))
    (u v : Zp (2 * m + 1 + 1)) (hu : PiCnt11.mem (2 * m + 1 + 1) ρ x.1 ↔ u = (𝔽).zero)
    (hv : PiCnt11.mem (2 * m + 1 + 1) σ x.2 ↔ v = (𝔽).zero) :
    PiCnt11.PP (2 * m + 1 + 1) N ρ σ x = SplitCnt11.dz m u v := by
  unfold PiCnt11.PP
  by_cases h0 : u = (𝔽).zero
  · by_cases h1 : v = (𝔽).zero
    · rw [ite_pos' _ _ ⟨⟨hu.2 h0, hv.2 h1⟩, hq⟩, SplitCnt11.dz_one m u v h0 h1]
    · rw [ite_neg' _ _ (fun k => h1 (hv.1 k.1.2)), SplitCnt11.dz_r m u v h1]
  · rw [ite_neg' _ _ (fun k => h0 (hu.1 k.1.1)), SplitCnt11.dz_l m u v h0]

theorem ar1 (P : Int) : ZZ.add (ZZ.add (ZZ.mul 1 (P - 1)) 1) 1 = ZZ.add 1 (ZZ.mul P 1) := by
  show 1 * (P - 1) + 1 + 1 = 1 + P * 1; lib_int
theorem ar2 (P c d1 d2 : Int) (h : c + d1 + d2 = 1) : ZZ.add (ZZ.add (ZZ.mul 1 c) d1) d2 = ZZ.add 1 (ZZ.mul P 0) := by
  show 1 * c + d1 + d2 = 1 + P * 0
  rw [show 1 * c + d1 + d2 = c + d1 + d2 by lib_int, h]; lib_int
theorem ar0 (P c : Int) : ZZ.add (ZZ.add (ZZ.mul 0 c) 0) 0 = ZZ.add 0 (ZZ.mul P 0) := by
  show 0 * c + 0 + 0 = 0 + P * 0; lib_int

/-- **per vector at a split prime.** -/
theorem per_x (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero)
    (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one)
    (π : Int × Int) (hπ : en π = ((2 * m + 1 + 1 + 1 : Nat) : Int)) (h0 : phi1 (𝔽) r (RedO11.red m π) = (𝔽).zero)
    (N : Nat) (x : P4) :
    ZZ.add (ZZ.add (ZZ.mul (DoubleCnt11.ind m N x) (DoubleCnt11.cnt m x)) (P1 m π N x)) (P2 m π N x)
      = ZZ.add (DoubleCnt11.ind m N x) (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (InertSum11.D m N x)) := by
  have m1 := PiRed11.mem_iff m r e hr he π hπ h0
  have m2 := PiRed11.mem_iff2 m r e hr he π hπ h0
  by_cases hq : qn x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int)
  · have q1 : P1 m π N x = SplitCnt11.dz m (SplitAsm11.Phi m r (RedO11.red m x.1)).1 (SplitAsm11.Phi m r (RedO11.red m x.2)).2 :=
      pp_dz m N π (cj π) x hq _ _ (m1 x.1) (m2 x.2)
    have q2 : P2 m π N x = SplitCnt11.dz m (SplitAsm11.Phi m r (RedO11.red m x.1)).2 (SplitAsm11.Phi m r (RedO11.red m x.2)).1 :=
      pp_dz m N (cj π) π x hq _ _ (m2 x.1) (m1 x.2)
    rw [q1, q2]
    unfold DoubleCnt11.ind InertSum11.D
    rw [ite_pos' _ _ hq]
    by_cases hz : RedO11.red m x.1 = ((𝔽).zero, (𝔽).zero) ∧ RedO11.red m x.2 = ((𝔽).zero, (𝔽).zero)
    · have d1 : SplitCnt11.dz m (SplitAsm11.Phi m r ((𝔽).zero, (𝔽).zero)).1 (SplitAsm11.Phi m r ((𝔽).zero, (𝔽).zero)).2 = 1 :=
        SplitCnt11.dz_one m _ _ (congrArg Prod.fst (phi0 m r)) (congrArg Prod.snd (phi0 m r))
      have d2 : SplitCnt11.dz m (SplitAsm11.Phi m r ((𝔽).zero, (𝔽).zero)).2 (SplitAsm11.Phi m r ((𝔽).zero, (𝔽).zero)).1 = 1 :=
        SplitCnt11.dz_one m _ _ (congrArg Prod.snd (phi0 m r)) (congrArg Prod.fst (phi0 m r))
      rw [ite_pos' _ _ ⟨InertSum11.dv_of m x hz, hq⟩, cnt_zero m x hz.1 hz.2, wsum_split m hpr r e hr he,
        hz.1, hz.2, d1, d2]
      exact ar1 _
    · rw [ite_neg' _ _ (fun h => hz (InertSum11.of_dv m x h.1))]
      exact ar2 _ _ _ _ (SplitAsm11.split_asm m hpr r e hr he _ _ (InertSum11.iso m N x hq) hz)
  · have z1 : P1 m π N x = 0 := by unfold P1 PiCnt11.PP; exact ite_neg' _ _ (fun h => hq h.2)
    have z2 : P2 m π N x = 0 := by unfold P2 PiCnt11.PP; exact ite_neg' _ _ (fun h => hq h.2)
    rw [z1, z2]
    unfold DoubleCnt11.ind InertSum11.D
    rw [ite_neg' _ _ hq, ite_neg' _ _ (fun h => hq h.2)]
    exact ar0 _ _

/-- **the split left side (L3).** -/
theorem split_left (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero)
    (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one)
    (π : Int × Int) (hπ : en π = ((2 * m + 1 + 1 + 1 : Nat) : Int)) (h0 : phi1 (𝔽) r (RedO11.red m π) = (𝔽).zero)
    (N B : Nat) :
    ZZ.add (ZZ.add (sumK ZZ (fun x => ZZ.mul (DoubleCnt11.ind m N x) (DoubleCnt11.cnt m x)) (box4 B))
        (sumK ZZ (P1 m π N) (box4 B))) (sumK ZZ (P2 m π N) (box4 B))
      = ZZ.add (sumK ZZ (DoubleCnt11.ind m N) (box4 B))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (InertSum11.D m N) (box4 B))) := by
  calc ZZ.add (ZZ.add (sumK ZZ (fun x => ZZ.mul (DoubleCnt11.ind m N x) (DoubleCnt11.cnt m x)) (box4 B))
        (sumK ZZ (P1 m π N) (box4 B))) (sumK ZZ (P2 m π N) (box4 B))
        = ZZ.add (sumK ZZ (fun x => ZZ.add (ZZ.mul (DoubleCnt11.ind m N x) (DoubleCnt11.cnt m x)) (P1 m π N x)) (box4 B))
            (sumK ZZ (P2 m π N) (box4 B)) := by
          rw [sumK_add ZZ (fun x => ZZ.mul (DoubleCnt11.ind m N x) (DoubleCnt11.cnt m x)) (P1 m π N) (box4 B)]
      _ = sumK ZZ (fun x => ZZ.add (ZZ.add (ZZ.mul (DoubleCnt11.ind m N x) (DoubleCnt11.cnt m x)) (P1 m π N x))
            (P2 m π N x)) (box4 B) :=
          (sumK_add ZZ (fun x => ZZ.add (ZZ.mul (DoubleCnt11.ind m N x) (DoubleCnt11.cnt m x)) (P1 m π N x))
            (P2 m π N) (box4 B)).symm
      _ = sumK ZZ (fun x => ZZ.add (DoubleCnt11.ind m N x)
            (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (InertSum11.D m N x))) (box4 B) :=
          sumK_ext ZZ _ _ (per_x m hpr r e hr he π hπ h0 N) _
      _ = ZZ.add (sumK ZZ (DoubleCnt11.ind m N) (box4 B))
            (sumK ZZ (fun x => ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (InertSum11.D m N x)) (box4 B)) :=
          sumK_add ZZ _ _ _
      _ = _ := by rw [mul_sumK ZZ _ _ (box4 B)]

end SplitSum11

#print axioms SplitSum11.phi0
#print axioms SplitSum11.wsum_split
#print axioms SplitSum11.P1
#print axioms SplitSum11.P2
#print axioms SplitSum11.cnt_zero
#print axioms SplitSum11.pp_dz
#print axioms SplitSum11.ar1
#print axioms SplitSum11.ar2
#print axioms SplitSum11.ar0
#print axioms SplitSum11.per_x
#print axioms SplitSum11.split_left
