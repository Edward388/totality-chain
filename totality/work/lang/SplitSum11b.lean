/-
  lang/SplitSum11b — T51 / G4 (b2), (E1b uniform) step (L3) for the class A at a split prime p = 2m + 3: with a root r
  of r² − r + 3 = 0, e (1 − 2r) = 1 and π ∈ O of norm p with φ₁(π) = 0,
    per_x2       [H₂ x = p N] cnt₂(x) + [x ∈ M_π] + [x ∈ M_π̄] = [H₂ x = p N] + p [p | x ∧ H₂ x = p N]
                 (lang/SplitA11.count_A when x ≢ 0, p − 1 + 2 lines when x ≡ 0; M_ρ = lang/PiA11.memA, read off mod p
                 by lang/PiRed11)
    split_left2  the box sums of per_x2.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.SplitA11
import lang.InertSum11b
import lib.RingTac
import lib.IntRing

namespace SplitSum11b

open FTAChain ZMod YMChain FiniteRecChain BijCount
open LibRing (castZ)
open Euc11 (en)
open HermRed (ml cj)
open SplitPhi11 (phi1 phi2)

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

/-- red(α + s θ β) = α′. -/
theorem red_sh (x : P4) : RedO11.red m (PiA11.sh m x) = SplitA11.ap m (RedO11.red m x.1) (RedO11.red m x.2) := by
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ := x
  unfold SplitA11.ap SplitA11.addV SplitA11.ws SplitA11.h
  refine Prod.ext ?_ ?_
  · show castZ (𝔽) (x1 + (PiA11.tt m + 1) * (0 * y1 - 3 * (1 * y2)))
      = (𝔽).add (castZ (𝔽) x1) ((𝔽).add ((𝔽).mul (𝔽).zero (castZ (𝔽) y1))
          ((𝔽).neg ((𝔽).mul (castZ (𝔽) 3) ((𝔽).mul (castZ (𝔽) (PiA11.tt m + 1)) (castZ (𝔽) y2)))))
    generalize PiA11.tt m + 1 = s
    rw [RedO11.cz_add, RedO11.cz_mul, RedO11.cz_sub, RedO11.cz_mul, RedO11.cz_mul, RedO11.cz_mul]
    lib_ring
  · show castZ (𝔽) (x2 + (PiA11.tt m + 1) * (0 * y2 + 1 * y1 + 1 * y2))
      = (𝔽).add (castZ (𝔽) x2) ((𝔽).add ((𝔽).add ((𝔽).mul (𝔽).zero (castZ (𝔽) y2))
          ((𝔽).mul (castZ (𝔽) (PiA11.tt m + 1)) (castZ (𝔽) y1))) ((𝔽).mul (castZ (𝔽) (PiA11.tt m + 1)) (castZ (𝔽) y2)))
    generalize PiA11.tt m + 1 = s
    rw [RedO11.cz_add, RedO11.cz_mul, RedO11.cz_add, RedO11.cz_add, RedO11.cz_mul, RedO11.cz_mul, RedO11.cz_mul]
    lib_ring

theorem cnt_zero2 (x : P4) (h1 : RedO11.red m x.1 = ((𝔽).zero, (𝔽).zero)) (h2 : RedO11.red m x.2 = ((𝔽).zero, (𝔽).zero)) :
    DoubleCnt11b.cnt m x = sumK ZZ (CountC11b.wc2 m) (Pairs.pL m) := by
  unfold DoubleCnt11b.cnt
  rw [h1, h2]
  exact sumK_ext ZZ _ _ (fun c => by
    rw [InertRow11.mz m c, Pairs.dg_one _ _ rfl]
    show CountC11b.wc2 m c * 1 = CountC11b.wc2 m c
    generalize CountC11b.wc2 m c = t
    lib_int) _

/-- a π-lattice indicator of A is the dz of two Φ-coordinates (given H₂ x = p N). -/
theorem pa_dz (N : Nat) (ρ : Int × Int) (x : P4) (hq : IdealCnt11b.h2 x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int))
    (u v : Zp (2 * m + 1 + 1)) (hu : PiCnt11.mem (2 * m + 1 + 1) ρ (PiA11.sh m x) ↔ u = (𝔽).zero)
    (hv : PiCnt11.mem (2 * m + 1 + 1) (cj ρ) x.2 ↔ v = (𝔽).zero) :
    PiA11.PA m ρ N x = SplitCnt11.dz m u v := by
  unfold PiA11.PA PiA11.memA
  by_cases h0 : u = (𝔽).zero
  · by_cases h1 : v = (𝔽).zero
    · rw [ite_pos' _ _ ⟨⟨hu.2 h0, hv.2 h1⟩, hq⟩, SplitCnt11.dz_one m u v h0 h1]
    · rw [ite_neg' _ _ (fun k => h1 (hv.1 k.1.2)), SplitCnt11.dz_r m u v h1]
  · rw [ite_neg' _ _ (fun k => h0 (hu.1 k.1.1)), SplitCnt11.dz_l m u v h0]

/-- **per vector, class A, split prime.** -/
theorem per_x2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero)
    (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one)
    (π : Int × Int) (hπ : en π = ((2 * m + 1 + 1 + 1 : Nat) : Int)) (h0 : phi1 (𝔽) r (RedO11.red m π) = (𝔽).zero)
    (N : Nat) (x : P4) :
    ZZ.add (ZZ.add (ZZ.mul (DoubleCnt11b.ind m N x) (DoubleCnt11b.cnt m x)) (PiA11.PA m π N x)) (PiA11.PA m (cj π) N x)
      = ZZ.add (DoubleCnt11b.ind m N x) (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (InertSum11b.D m N x)) := by
  have m1 := PiRed11.mem_iff m r e hr he π hπ h0
  have m2 := PiRed11.mem_iff2 m r e hr he π hπ h0
  have h0' : phi1 (𝔽) r (RedO11.red m (cj (cj π))) = (𝔽).zero := by
    rw [RedQ11.red_cj, RedQ11.red_cj, PiRed11.phi1_cj, PiRed11.phi2_cj]
    exact h0
  have m3 := PiRed11.mem_iff m r e hr he (cj (cj π)) ((Ideal11.en_cj _).trans ((Ideal11.en_cj π).trans hπ)) h0'
  by_cases hq : IdealCnt11b.h2 x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int)
  · have q1 : PiA11.PA m π N x
        = SplitCnt11.dz m (phi1 (𝔽) r (SplitA11.ap m (RedO11.red m x.1) (RedO11.red m x.2))) (phi2 (𝔽) r (RedO11.red m x.2)) := by
      refine pa_dz m N π x hq _ _ ?_ (m2 x.2)
      rw [← red_sh m x]
      exact m1 (PiA11.sh m x)
    have q2 : PiA11.PA m (cj π) N x
        = SplitCnt11.dz m (phi2 (𝔽) r (SplitA11.ap m (RedO11.red m x.1) (RedO11.red m x.2))) (phi1 (𝔽) r (RedO11.red m x.2)) := by
      refine pa_dz m N (cj π) x hq _ _ ?_ (m3 x.2)
      rw [← red_sh m x]
      exact m2 (PiA11.sh m x)
    rw [q1, q2]
    unfold DoubleCnt11b.ind InertSum11b.D
    rw [ite_pos' _ _ hq]
    by_cases hz : RedO11.red m x.1 = ((𝔽).zero, (𝔽).zero) ∧ RedO11.red m x.2 = ((𝔽).zero, (𝔽).zero)
    · have z1 : phi1 (𝔽) r (SplitA11.ap m ((𝔽).zero, (𝔽).zero) ((𝔽).zero, (𝔽).zero)) = (𝔽).zero := by
        rw [SplitA11.pa1 m r hr]
        show (𝔽).add (phi1 (𝔽) r (SplitA11.zV m)) ((𝔽).mul ((𝔽).mul (SplitA11.h m) r) (phi1 (𝔽) r (SplitA11.zV m))) = (𝔽).zero
        rw [SplitA11.p1_z]; lib_ring
      have z2 : phi2 (𝔽) r (SplitA11.ap m ((𝔽).zero, (𝔽).zero) ((𝔽).zero, (𝔽).zero)) = (𝔽).zero := by
        rw [SplitA11.pa2 m r hr]
        show (𝔽).add (phi2 (𝔽) r (SplitA11.zV m))
          ((𝔽).mul ((𝔽).mul (SplitA11.h m) ((𝔽).add (𝔽).one ((𝔽).neg r))) (phi2 (𝔽) r (SplitA11.zV m))) = (𝔽).zero
        rw [SplitA11.p2_z]; lib_ring
      have d1 : SplitCnt11.dz m (phi1 (𝔽) r (SplitA11.ap m ((𝔽).zero, (𝔽).zero) ((𝔽).zero, (𝔽).zero)))
          (phi2 (𝔽) r ((𝔽).zero, (𝔽).zero)) = 1 := SplitCnt11.dz_one m _ _ z1 (SplitA11.p2_z m r)
      have d2 : SplitCnt11.dz m (phi2 (𝔽) r (SplitA11.ap m ((𝔽).zero, (𝔽).zero) ((𝔽).zero, (𝔽).zero)))
          (phi1 (𝔽) r ((𝔽).zero, (𝔽).zero)) = 1 := SplitCnt11.dz_one m _ _ z2 (SplitA11.p1_z m r)
      rw [ite_pos' _ _ ⟨InertSum11.dv_of m x hz, hq⟩, cnt_zero2 m x hz.1 hz.2, SplitA11.wsum2 m r e hr he hpr,
        hz.1, hz.2, d1, d2]
      exact SplitSum11.ar1 _
    · rw [ite_neg' _ _ (fun h => hz (InertSum11.of_dv m x h.1))]
      exact SplitSum11.ar2 _ _ _ _ (SplitA11.count_A m r e hr he hpr _ _ (RedQ11.iso2 m N x hq) hz)
  · have z1 : PiA11.PA m π N x = 0 := by unfold PiA11.PA; exact ite_neg' _ _ (fun h => hq h.2)
    have z2 : PiA11.PA m (cj π) N x = 0 := by unfold PiA11.PA; exact ite_neg' _ _ (fun h => hq h.2)
    rw [z1, z2]
    unfold DoubleCnt11b.ind InertSum11b.D
    rw [ite_neg' _ _ hq, ite_neg' _ _ (fun h => hq h.2)]
    exact SplitSum11.ar0 _ _

/-- **the split left side, class A (L3).** -/
theorem split_left2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (r e : Zp (2 * m + 1 + 1)) (hr : (𝔽).add ((𝔽).add ((𝔽).mul r r) ((𝔽).neg r)) (castZ (𝔽) 3) = (𝔽).zero)
    (he : (𝔽).mul e ((𝔽).add (𝔽).one ((𝔽).mul (castZ (𝔽) (-2)) r)) = (𝔽).one)
    (π : Int × Int) (hπ : en π = ((2 * m + 1 + 1 + 1 : Nat) : Int)) (h0 : phi1 (𝔽) r (RedO11.red m π) = (𝔽).zero)
    (N B : Nat) :
    ZZ.add (ZZ.add (sumK ZZ (fun x => ZZ.mul (DoubleCnt11b.ind m N x) (DoubleCnt11b.cnt m x)) (box4 B))
        (sumK ZZ (PiA11.PA m π N) (box4 B))) (sumK ZZ (PiA11.PA m (cj π) N) (box4 B))
      = ZZ.add (sumK ZZ (DoubleCnt11b.ind m N) (box4 B))
          (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (sumK ZZ (InertSum11b.D m N) (box4 B))) := by
  calc ZZ.add (ZZ.add (sumK ZZ (fun x => ZZ.mul (DoubleCnt11b.ind m N x) (DoubleCnt11b.cnt m x)) (box4 B))
        (sumK ZZ (PiA11.PA m π N) (box4 B))) (sumK ZZ (PiA11.PA m (cj π) N) (box4 B))
        = ZZ.add (sumK ZZ (fun x => ZZ.add (ZZ.mul (DoubleCnt11b.ind m N x) (DoubleCnt11b.cnt m x)) (PiA11.PA m π N x)) (box4 B))
            (sumK ZZ (PiA11.PA m (cj π) N) (box4 B)) := by
          rw [sumK_add ZZ (fun x => ZZ.mul (DoubleCnt11b.ind m N x) (DoubleCnt11b.cnt m x)) (PiA11.PA m π N) (box4 B)]
      _ = sumK ZZ (fun x => ZZ.add (ZZ.add (ZZ.mul (DoubleCnt11b.ind m N x) (DoubleCnt11b.cnt m x)) (PiA11.PA m π N x))
            (PiA11.PA m (cj π) N x)) (box4 B) :=
          (sumK_add ZZ (fun x => ZZ.add (ZZ.mul (DoubleCnt11b.ind m N x) (DoubleCnt11b.cnt m x)) (PiA11.PA m π N x))
            (PiA11.PA m (cj π) N) (box4 B)).symm
      _ = sumK ZZ (fun x => ZZ.add (DoubleCnt11b.ind m N x)
            (ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (InertSum11b.D m N x))) (box4 B) :=
          sumK_ext ZZ _ _ (per_x2 m hpr r e hr he π hπ h0 N) _
      _ = ZZ.add (sumK ZZ (DoubleCnt11b.ind m N) (box4 B))
            (sumK ZZ (fun x => ZZ.mul ((2 * m + 1 + 1 + 1 : Nat) : Int) (InertSum11b.D m N x)) (box4 B)) :=
          sumK_add ZZ _ _ _
      _ = _ := by rw [mul_sumK ZZ _ _ (box4 B)]

end SplitSum11b

#print axioms SplitSum11b.red_sh
#print axioms SplitSum11b.cnt_zero2
#print axioms SplitSum11b.pa_dz
#print axioms SplitSum11b.per_x2
#print axioms SplitSum11b.split_left2
