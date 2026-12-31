/-
  ym/PickTwo — T45, CL1-b3 (Band0, region of BandP, step 47m-15ew): **the numbers for two grids of one step**.
  The short grid covers three times v, the long grid three times v₂ ≥ v, and both have the step h = 1/(K (r + 2)) with any r ≥ 2 m, so h is as small as wanted.
    hB     the factor of the ratio for any r ≥ 2 m
    grd, cov, nx_i   the points of a grid, its end, and a larger range
    pick   **one factor ρ with ρ^N ≤ 2 which bounds the sum over the long grid at any link, and the sum over the short grid at any link, by the sum over the short grid at a link near 1**
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RatPick
import ym.LinkTwo

namespace PickTwo

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open TwistGap (H4 qn)
open WedgeLoss (hf)
open LinkMass (hh1)
open BmpMean (hf0)
open LinkIntegral (pwR)
open SU2Char (cN)
open PeakSum (pt cn)
open PeakFn (ee)
open LinkSum (Sm M3 m3_0)
open LinkNear (mn an sb n2 n3 n6 n15 n30)
open LinkRat (Af Bf Rf Mid c4 c2)
open CellSum (cg)
open OneRat (cm)
open RatPow (o1 rho rho_0)
open GridIt (mm)

open RatPick (z7 cmo one_c inv hy hM n30_0 n2c n3c n6c nat parts conds dk ptb Nx nx_s nx_m canc sm_0 ge1)

/-- B against A -/
theorem hB (m d : Nat) (q : Q) (hq : ratR.mul (cN ratR m) q = ratR.one) (m1 : 1 ≤ m) :
    ratO.le (Bf (48 * m) (2 * m + d) q) (ratR.mul (Af (48 * m) (2 * m + d)) (ratR.add ratR.one (ratR.mul (cN ratR 5) q))) := by
  have u := sb (one_c m1)
  have c5 : cN ratR 5 = ratR.add ratR.one (cN ratR 4) := rfl
  have t2 : cN ratR 2 = ratR.add ratR.one ratR.one := by
    show ratR.add ratR.one (ratR.add ratR.one ratR.zero) = _
    lib_ring
  unfold Bf Af
  rw [c2 (2 * m + d), SU2Char.cN_add ratR (2 * m) d, cm 48 m, cm 2 m, c5, c4, t2]
  have g0 := cn 48
  have d0 := cn d
  generalize cN ratR 48 = g at g0 ⊢
  generalize cN ratR d = z at d0 ⊢
  generalize cN ratR m = μ at hq u ⊢
  refine of_cert ratR ratO _ _ _ (mn g0 (an (an (an u u) (an u u)) (an (an d0 d0) d0))) ?_
  refine Eq.trans (b := ratR.add (ratR.add (ratR.mul (ratR.mul g μ) (ratR.add (ratR.add μ μ) z)) (ratR.mul (ratR.mul (ratR.mul g (ratR.add (ratR.add μ μ) z)) (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) ratR.one)) (ratR.mul μ q)))
    (ratR.neg (ratR.mul (ratR.add (ratR.add (ratR.mul g μ) (ratR.mul g (ratR.mul μ q))) g) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add (ratR.add μ μ) z))))) (by lib_ring) ?_
  rw [hq]
  lib_ring

/-- v + v = a k for v = a k / 2 -/
theorem vv (a k : Q) : ratR.add (ratR.mul hf (ratR.mul a k)) (ratR.mul hf (ratR.mul a k)) = ratR.mul a k := by
  refine Eq.trans (b := ratR.mul (ratR.add hf hf) (ratR.mul a k)) ?_ (by rw [hh1, ratR.one_mul])
  generalize hf = z
  lib_ring

/-- the points of a grid -/
theorem grd (h v : Q) (W : Nat) (h0 : ratO.le ratR.zero h) (v0 : ratO.le ratR.zero v) (hW : ratR.mul (cN ratR W) h = ratR.add v v) (x : Nat) (hx : x < W + W + W) :
    ratO.le (ratR.mul (pt h (ratR.neg (ratR.add (ratR.add v v) v)) x) (pt h (ratR.neg (ratR.add (ratR.add v v) v)) x)) (ratR.mul (ratR.add (ratR.add v v) (ratR.add v v)) (ratR.add (ratR.add v v) (ratR.add v v))) := by
  refine ptb (ratR.mul (cN ratR x) h) v (mn (cn x) h0) v0 ?_
  have t := ExpProdTail.mul_le_l ratR ratO _ h0 (cmo (Nat.le_of_lt hx))
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) (ratO.le_trans _ _ _ t (R2aAbs.leq ratR ratO _ _ ?_))
  rw [ratR.mul_comm, SU2Char.cN_add, SU2Char.cN_add]
  refine Eq.trans (b := ratR.add (ratR.add (ratR.mul (cN ratR W) h) (ratR.mul (cN ratR W) h)) (ratR.mul (cN ratR W) h)) ?_ (by rw [hW])
  generalize cN ratR W = x
  lib_ring

/-- the end of a grid -/
theorem cov (h v : Q) (W : Nat) (hW : ratR.mul (cN ratR W) h = ratR.add v v) : ratR.add (ratR.neg (ratR.add (ratR.add v v) v)) (ratR.mul (cN ratR (W + W + W)) h) = ratR.add (ratR.add v v) v := by
  rw [SU2Char.cN_add, SU2Char.cN_add]
  refine Eq.trans (b := ratR.add (ratR.neg (ratR.add (ratR.add v v) v)) (ratR.add (ratR.add (ratR.mul (cN ratR W) h) (ratR.mul (cN ratR W) h)) (ratR.mul (cN ratR W) h))) ?_ (by
    rw [hW]
    lib_ring)
  generalize cN ratR W = x
  lib_ring

/-- a larger range -/
theorem sq4 (v v2 : Q) (v0 : ratO.le ratR.zero v) (hv : ratO.le v v2) :
    ratO.le (ratR.mul (ratR.add (ratR.add v v) (ratR.add v v)) (ratR.add (ratR.add v v) (ratR.add v v))) (ratR.mul (ratR.add (ratR.add v2 v2) (ratR.add v2 v2)) (ratR.add (ratR.add v2 v2) (ratR.add v2 v2))) := by
  have s := sb hv
  have a : ratO.le (ratR.add (ratR.add v v) (ratR.add v v)) (ratR.add (ratR.add v2 v2) (ratR.add v2 v2)) := of_cert ratR ratO _ _ _ (an (an s s) (an s s)) (by lib_ring)
  have w0 := an (an v0 v0) (an v0 v0)
  exact mm _ _ _ _ w0 (ratO.le_trans _ _ _ w0 a) a a

set_option maxHeartbeats 4000000 in
/-- **the numbers** -/
theorem pick (N m m2 r K : Nat) (N1 : 1 ≤ N) (hm : 280 * N ≤ m) (hm2 : m ≤ m2) (hr : 2 * m ≤ r) (hK : 4 * (48 * m2 * (48 * m2)) * (4 * (48 * m2 * (48 * m2))) * (4 * (48 * m2 * (48 * m2))) ≤ K * K) :
    ∃ (G G2 : Nat) (h v v2 ρ : Q), 1 ≤ G ∧ ratO.le ratR.zero h ∧ ratR.mul (ratR.mul (cN ratR K) (cN ratR (r + 2))) h = ratR.one ∧
      ratR.add (ratR.neg (ratR.add (ratR.add v v) v)) (ratR.mul (cN ratR G) h) = ratR.add (ratR.add v v) v ∧ ratR.add (ratR.neg (ratR.add (ratR.add v2 v2) v2)) (ratR.mul (cN ratR G2) h) = ratR.add (ratR.add v2 v2) v2 ∧
      ratO.le ratR.zero v ∧ ratR.mul (cN ratR K) (ratR.add v v) = cN ratR (48 * m) ∧ ratR.mul (cN ratR K) (ratR.add v2 v2) = cN ratR (48 * m2) ∧ ratO.le ratR.zero ρ ∧ ratO.le (pwR ratR ρ N) (ratR.add ratR.one ratR.one) ∧
      G = 48 * m * (r + 2) + 48 * m * (r + 2) + 48 * m * (r + 2) ∧
      (∀ x, x < G → ratO.le (ratR.mul (pt h (ratR.neg (ratR.add (ratR.add v v) v)) x) (pt h (ratR.neg (ratR.add (ratR.add v v) v)) x)) (ratR.mul (ratR.add (ratR.add v v) (ratR.add v v)) (ratR.add (ratR.add v v) (ratR.add v v)))) ∧
      (∀ u u' : H4 Q, qn ratR u = ratR.one → qn ratR u' = ratR.one → ratO.le ratR.zero u'.w → Nx v u'.v.x → Nx v u'.v.y → Nx v u'.v.z →
        ratO.le (Sm (cg h (ratR.neg (ratR.add (ratR.add v v) v))) G u (K * K)) (ratR.mul ρ (Sm (cg h (ratR.neg (ratR.add (ratR.add v v) v))) G u' (K * K)))) ∧
      ∀ u u' : H4 Q, qn ratR u = ratR.one → qn ratR u' = ratR.one → ratO.le ratR.zero u'.w → Nx v u'.v.x → Nx v u'.v.y → Nx v u'.v.z →
        ratO.le (Sm (cg h (ratR.neg (ratR.add (ratR.add v2 v2) v2))) G2 u (K * K)) (ratR.mul ρ (Sm (cg h (ratR.neg (ratR.add (ratR.add v v) v))) G u' (K * K))) := by
  obtain ⟨m1, m5, _, _, _, _⟩ := nat N m N1 hm
  obtain ⟨m21, _, a1, a2, a3, a4'⟩ := nat N m2 N1 (Nat.le_trans hm hm2)
  have a4 : 1 + 2 * (48 * m * (48 * m)) * m ≤ 4 * (48 * m2 * (48 * m2)) * (4 * (48 * m2 * (48 * m2))) := by
    have t := Nat.mul_le_mul (Nat.le_refl 48) hm2
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 2) (Nat.mul_le_mul t t)) hm2) 1) a4'
  have w1 : 1 ≤ 48 * m := Nat.le_trans m1 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul m).symm) (Nat.mul_le_mul (by decide) (Nat.le_refl m)))
  have r21 : 2 * 1 ≤ r := Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) m1) hr
  have rp : 1 ≤ r := Nat.le_trans (by decide) r21
  -- the natural numbers
  have c1 : 1 ≤ 4 * (48 * m2 * (48 * m2)) := Nat.le_trans (by decide) a3
  have K1 : 1 ≤ K := by
    cases K with
    | zero => exact absurd (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul c1 c1) c1) hK) (Nat.not_succ_le_zero 0)
    | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
  have b1 : 960 * N * (4 * (48 * m2 * (48 * m2)) * (4 * (48 * m2 * (48 * m2)))) ≤ K * K := Nat.le_trans (Nat.mul_le_mul a1 (Nat.le_refl _)) (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) hK)
  have b2 : 112 * N * (1 + 2 * (48 * m * (48 * m)) * m) ≤ K * K := Nat.le_trans (Nat.mul_le_mul a2 a4) (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) hK)
  have b3 : 6 * (4 * (48 * m2 * (48 * m2))) ≤ K * K := Nat.le_trans (Nat.mul_le_mul (Nat.le_trans a3 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul c1 (Nat.le_refl _)))) (Nat.le_refl _)) hK
  have I1 : 1 ≤ 2 * (48 * m * (48 * m)) * m := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1 ≤ 2) (Nat.mul_le_mul w1 w1)) m1
  have KK1 : 1 ≤ K * K := Nat.mul_le_mul K1 K1
  -- the inverses
  obtain ⟨hq, q0⟩ := inv m m1
  obtain ⟨hθ', θ0⟩ := inv (2 * (48 * m * (48 * m)) * m) I1
  obtain ⟨hk, k0⟩ := inv K K1
  obtain ⟨hs, s0⟩ := inv (r + 2) (Nat.succ_le_succ (Nat.zero_le _))
  generalize invQ (cN ratR m) = q at hq q0
  generalize invQ (cN ratR (2 * (48 * m * (48 * m)) * m)) = θ at hθ' θ0
  generalize invQ (cN ratR K) = k at hk k0
  generalize invQ (cN ratR (r + 2)) = s at hs s0
  have hθ : ratR.mul θ (cN ratR (2 * (48 * m * (48 * m)) * m)) = ratR.one := (ratR.mul_comm _ _).trans hθ'
  have h0 := mn k0 s0
  have hh : ratR.mul (ratR.mul (cN ratR K) (cN ratR (r + 2))) (ratR.mul k s) = ratR.one := by
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR K) k) (ratR.mul (cN ratR (r + 2)) s)) ?_ (by rw [hk, hs, ratR.one_mul])
    generalize cN ratR K = x
    generalize cN ratR (r + 2) = y
    lib_ring
  have hWg : ∀ n : Nat, ratR.mul (cN ratR (n * (r + 2))) (ratR.mul k s) = ratR.mul (cN ratR n) k := fun n => by
    rw [cm n (r + 2)]
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR n) k) (ratR.mul (cN ratR (r + 2)) s)) ?_ (by rw [hs, ratR.mul_comm _ ratR.one, ratR.one_mul])
    generalize cN ratR n = x
    generalize cN ratR (r + 2) = y
    lib_ring
  have hKg : ∀ x : Q, ratR.mul (cN ratR K) (ratR.mul x k) = x := fun x => by
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR K) k) x) ?_ (by rw [hk, ratR.one_mul])
    generalize cN ratR K = y
    lib_ring
  have hJ : ratR.mul (cN ratR (K * K)) (ratR.mul k k) = ratR.one := by
    rw [cm K K]
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR K) k) (ratR.mul (cN ratR K) k)) ?_ (by rw [hk, ratR.one_mul])
    generalize cN ratR K = y
    lib_ring
  have hv := vv (cN ratR (48 * m)) k
  have hv2 := vv (cN ratR (48 * m2)) k
  have hKv := hKg (cN ratR (48 * m))
  have hKv2 := hKg (cN ratR (48 * m2))
  have hW := hWg (48 * m)
  have hW2 := hWg (48 * m2)
  -- τ = 16 v² = c/k
  have hτc : ratR.mul (ratR.add (ratR.mul (cN ratR (48 * m2)) k) (ratR.mul (cN ratR (48 * m2)) k)) (ratR.add (ratR.mul (cN ratR (48 * m2)) k) (ratR.mul (cN ratR (48 * m2)) k)) = ratR.mul (cN ratR (4 * (48 * m2 * (48 * m2)))) (ratR.mul k k) := by
    rw [cm 4 (48 * m2 * (48 * m2)), cm (48 * m2) (48 * m2), c4]
    generalize cN ratR (48 * m2) = x
    lib_ring
  have v0 : ratO.le ratR.zero (ratR.mul hf (ratR.mul (cN ratR (48 * m)) k)) := mn hf0 (mn (cn _) k0)
  have v20 : ratO.le ratR.zero (ratR.mul hf (ratR.mul (cN ratR (48 * m2)) k)) := mn hf0 (mn (cn _) k0)
  have vle : ratO.le (ratR.mul hf (ratR.mul (cN ratR (48 * m)) k)) (ratR.mul hf (ratR.mul (cN ratR (48 * m2)) k)) := by
    refine of_cert ratR ratO _ _ _ (mn hf0 (mn (sb (cmo (Nat.mul_le_mul (Nat.le_refl 48) hm2))) k0)) ?_
    generalize hf = z
    generalize cN ratR (48 * m) = x
    generalize cN ratR (48 * m2) = y
    lib_ring
  rw [← hv] at hW hKv
  rw [← hv2] at hW2 hKv2 hτc
  generalize ratR.mul hf (ratR.mul (cN ratR (48 * m)) k) = v at v0 vle hKv hW
  generalize ratR.mul hf (ratR.mul (cN ratR (48 * m2)) k) = v2 at v20 vle hKv2 hW2 hτc
  have q4 := sq4 v v2 v0 vle
  have gA := grd (ratR.mul k s) v (48 * m * (r + 2)) h0 v0 hW
  have gB := grd (ratR.mul k s) v2 (48 * m2 * (r + 2)) h0 v20 hW2
  generalize hτ : ratR.mul (ratR.add (ratR.add v2 v2) (ratR.add v2 v2)) (ratR.add (ratR.add v2 v2) (ratR.add v2 v2)) = τ at hτc q4 gB
  have τ0 : ratO.le ratR.zero τ := by
    rw [← hτ]
    exact SphPos.sq0 _
  -- θ and κ
  have I0 := cn (2 * (48 * m * (48 * m)) * m)
  have θ1 : ratO.le θ ratR.one := by
    rw [← hθ']
    exact ge1 _ θ (one_c I1) θ0
  have p1 := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ θ0 (by lib_ring) : ratO.le ratR.one (ratR.add ratR.one θ))
  have pe : ratR.mul (ratR.add ratR.one θ) (invQ (ratR.add ratR.one θ)) = ratR.one := mul_invQ _ p1.2
  have pi := LinkSum.inv_nn _ _ pe p1.1
  have κ0 := mn (mn hf0 hf0) pi
  have hκ : ratR.mul (ratR.mul (ratR.mul hf hf) (invQ (ratR.add ratR.one θ))) (ratR.add ratR.one θ) = ratR.mul hf hf := by
    refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add ratR.one θ) (invQ (ratR.add ratR.one θ))) (ratR.mul hf hf)) ?_ (by rw [pe, ratR.one_mul])
    generalize invQ (ratR.add ratR.one θ) = x
    generalize hf = z
    lib_ring
  generalize ratR.mul (ratR.mul hf hf) (invQ (ratR.add ratR.one θ)) = κ at κ0 hκ
  -- q
  have q1 : ratO.le q ratR.one := by
    rw [← hq]
    exact ge1 _ q (one_c m1) q0
  have q5 : ratO.le (ratR.mul (cN ratR 5) q) ratR.one := by
    rw [← hq]
    exact of_cert ratR ratO _ _ _ (mn (sb (cmo m5)) q0) (by lib_ring)
  -- ε
  have T1 := OneRat.kk K (r + 2) (ratR.mul k s) hh (48 * m)
  have hε : ratO.le (pwR ratR (ratR.add ratR.one (ratR.mul (ratR.add (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) (ratR.neg κ)) (ratR.mul (ratR.mul (cN ratR (48 * m * (r + 2))) (ratR.mul k s)) (ratR.mul (cN ratR (48 * m * (r + 2))) (ratR.mul k s))))) (K * K)) (ratR.add ratR.one q) := by
    have d := dk κ θ θ0 κ0 hκ
    have d0 := sb (LinkRat.kap κ θ θ0 θ1 κ0 hκ).2.1
    generalize ratR.add (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) (ratR.neg κ) = δ at d d0 ⊢
    have T0 := SphPos.sq0 (ratR.mul (cN ratR (48 * m * (r + 2))) (ratR.mul k s))
    generalize ratR.mul (ratR.mul (cN ratR (48 * m * (r + 2))) (ratR.mul k s)) (ratR.mul (cN ratR (48 * m * (r + 2))) (ratR.mul k s)) = T at T1 T0 ⊢
    have w0 := SphPos.sq0 (cN ratR (48 * m))
    have hq2 : ratR.add (ratR.mul (ratR.mul (cN ratR (48 * m)) (cN ratR (48 * m))) θ) (ratR.mul (ratR.mul (cN ratR (48 * m)) (cN ratR (48 * m))) θ) = q := by
      rw [cm (2 * (48 * m * (48 * m))) m, cm 2 (48 * m * (48 * m)), cm (48 * m) (48 * m), n2c] at hθ'
      unfold n2 at hθ'
      generalize ratR.mul (cN ratR (48 * m)) (cN ratR (48 * m)) = x at hθ' ⊢
      generalize cN ratR m = μ at hθ' hq
      refine Eq.trans (b := ratR.mul (ratR.add (ratR.mul x θ) (ratR.mul x θ)) (ratR.mul μ q)) (by rw [hq, ratR.mul_comm _ ratR.one, ratR.one_mul]) (Eq.trans (b := ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) x) μ) θ) q) (by lib_ring) (by rw [hθ', ratR.one_mul]))
    have b : ratO.le (ratR.add (ratR.mul (cN ratR (K * K)) (ratR.mul δ T)) (ratR.mul (cN ratR (K * K)) (ratR.mul δ T))) q := by
      rw [show ratR.mul (cN ratR (K * K)) (ratR.mul δ T) = ratR.mul δ (ratR.mul (cN ratR (K * K)) T) by
        generalize cN ratR (K * K) = y
        lib_ring, T1, ← hq2]
      have t := mn w0 (sb d)
      refine of_cert ratR ratO _ _ _ (an t t) ?_
      generalize ratR.mul (cN ratR (48 * m)) (cN ratR (48 * m)) = x
      lib_ring
    refine ratO.le_trans _ _ _ (RatPow.bern _ (mn d0 T0) (K * K) (ratO.le_trans _ _ _ b q1)) (of_cert ratR ratO _ _ _ (sb b) ?_)
    generalize ratR.mul (cN ratR (K * K)) (ratR.mul δ T) = y
    lib_ring
  -- z
  have r1 := cmo b1
  have r2 := cmo b2
  have r3 := cmo hK
  have r6 := cmo b3
  rw [cm (960 * N) (4 * (48 * m2 * (48 * m2)) * (4 * (48 * m2 * (48 * m2)))), cm 960 N, cm (4 * (48 * m2 * (48 * m2))) (4 * (48 * m2 * (48 * m2)))] at r1
  rw [cm (112 * N) (1 + 2 * (48 * m * (48 * m)) * m), cm 112 N, SU2Char.cN_add ratR 1, show cN ratR 1 = ratR.one by
    show ratR.add ratR.one ratR.zero = ratR.one
    lib_ring] at r2
  rw [cm (4 * (48 * m2 * (48 * m2)) * (4 * (48 * m2 * (48 * m2)))) (4 * (48 * m2 * (48 * m2))), cm (4 * (48 * m2 * (48 * m2))) (4 * (48 * m2 * (48 * m2)))] at r3
  rw [cm 6 (4 * (48 * m2 * (48 * m2))), n6c] at r6
  obtain ⟨z1, z2⟩ := parts (cN ratR N) (cN ratR (4 * (48 * m2 * (48 * m2)))) (cN ratR (2 * (48 * m * (48 * m)) * m)) (cN ratR (K * K)) (ratR.mul k k) τ (cn N) (cn _) I0 (cn _) (mn k0 k0) hJ hτc r1 r2 r3
  have η0 : ratO.le ratR.zero (ee (cN ratR (2 * (48 * m * (48 * m)) * m)) (ratR.mul τ (ratR.mul τ τ))) := mn (an o1 I0) (mn PeakFn.qq (mn τ0 (mn τ0 τ0)))
  obtain ⟨y1, y2, y3⟩ := conds (cN ratR N) (cN ratR (K * K)) _ (ratR.mul τ τ) (one_c N1) (one_c KK1) η0 (mn τ0 τ0) z1 z2
  have t6 : ratO.le (ratR.mul n6 τ) ratR.one := by
    rw [hτc, ← hJ]
    exact of_cert ratR ratO _ _ _ (mn (sb r6) (mn k0 k0)) (by lib_ring)
  have z0 : ratO.le ratR.zero (z7 (ee (cN ratR (2 * (48 * m * (48 * m)) * m)) (ratR.mul τ (ratR.mul τ τ))) τ) := an (mn (an (cn 7) (cn 7)) η0) (mn n30_0 (mn τ0 τ0))
  obtain ⟨g1, g2⟩ := hM _ _ τ η0 y1 y2
  have y35 := mn (cn 35) q0
  have hN8 : ratO.le (ratR.mul (cN ratR 8) (ratR.mul (cN ratR N) (ratR.mul (cN ratR 35) q))) ratR.one := by
    have t := cmo hm
    rw [cm 280 N, show cN ratR 280 = ratR.mul (cN ratR 8) (cN ratR 35) from cm 8 35] at t
    rw [← hq]
    refine of_cert ratR ratO _ _ _ (mn (sb t) q0) ?_
    generalize cN ratR 8 = a
    generalize cN ratR 35 = b
    lib_ring
  have hcovA := cov (ratR.mul k s) v _ hW
  have hcovB := cov (ratR.mul k s) v2 _ hW2
  obtain ⟨d, hd⟩ := BasePlain.le_ex _ _ hr
  have A0 := LinkRat.af_0 (48 * m) r
  have b := RatPow.le_rho (Af (48 * m) r) (Bf (48 * m) r q) (M3 (cN ratR (2 * (48 * m * (48 * m)) * m)) (ratR.mul τ (ratR.mul τ τ))) (ratR.add ratR.one (ratR.mul n30 (ratR.mul τ τ))) (ratR.mul (cN ratR 5) q) (ratR.mul (cN ratR 35) q) _ (K * K) A0 (LinkRat.bf_0 _ _ q q0)
    (m3_0 _ _ I0 (mn τ0 (mn τ0 τ0))) (an o1 (mn n30_0 (mn τ0 τ0))) (mn (cn 5) q0) z0 (by
      rw [hd]
      exact hB m d q hq m1) (hy q q0 q5) g1 g2
  obtain ⟨ia, ia0⟩ := inv (48 * m * r) (Nat.mul_le_mul w1 rp)
  rw [cm (48 * m) r] at ia ia0
  have key : ∀ (e2 : Q) (j : Nat), (∀ x, x < 48 * m * (r + 2) + j → ratO.le (ratR.mul (pt (ratR.mul k s) e2 x) (pt (ratR.mul k s) e2 x)) τ) →
      ∀ u u' : H4 Q, qn ratR u = ratR.one → qn ratR u' = ratR.one → ratO.le ratR.zero u'.w → Nx v u'.v.x → Nx v u'.v.y → Nx v u'.v.z →
        ratO.le (Sm (cg (ratR.mul k s) e2) (48 * m * (r + 2) + j) u (K * K)) (ratR.mul (rho (ratR.mul (cN ratR 35) q) (z7 (ee (cN ratR (2 * (48 * m * (48 * m)) * m)) (ratR.mul τ (ratR.mul τ τ))) τ) (K * K))
          (Sm (cg (ratR.mul k s) (ratR.neg (ratR.add (ratR.add v v) v))) (48 * m * (r + 2) + 48 * m * (r + 2) + 48 * m * (r + 2)) u' (K * K))) := fun e2 j h2 u u' hu hu' w0 n1 n2' n3' => by
    have l := LinkTwo.link K r (48 * m) j (ratR.mul k s) (ratR.neg (ratR.add (ratR.add v v) v)) e2 θ (cN ratR (2 * (48 * m * (48 * m)) * m)) κ q _ τ h0 hh K1 w1 θ0 θ1 I0 hθ κ0 hκ q0
      (fun a ha => by
        have t := ExpProdTail.mul_le_l ratR ratO _ h0 (cmo (Nat.le_of_lt ha))
        rw [ratR.mul_comm _ (cN ratR a), ratR.mul_comm _ (cN ratR (48 * m * (r + 2)))] at t
        exact mm _ _ _ _ (mn (cn a) h0) (mn (cn _) h0) t t) hε h2 (fun x l => ratO.le_trans _ _ _ (gA x l) q4) t6 u u' hu hu' w0
      (ratO.le_trans _ _ _ (nx_s v _ v0 n1) q4) (ratO.le_trans _ _ _ (nx_s v _ v0 n2') q4) (ratO.le_trans _ _ _ (nx_s v _ v0 n3') q4)
      (nx_m _ v _ _ hW n1) (nx_m _ v _ _ hW n2') (nx_m _ v _ _ hW n3')
    have S0 := sm_0 (cg (ratR.mul k s) (ratR.neg (ratR.add (ratR.add v v) v))) (CellSum.c_un _ _) (48 * m * (r + 2) + 48 * m * (r + 2) + 48 * m * (r + 2)) u' hu' (K * K)
    refine canc (Af (48 * m) r) _ _ _ ia ia0 (ratO.le_trans _ _ _ l (of_cert ratR ratO _ _ _ (mn (sb b) S0) ?_))
    unfold Rf
    generalize Sm _ _ u' (K * K) = x
    generalize rho _ _ _ = y
    generalize Af (48 * m) r = a
    lib_ring
  have G1 : 1 ≤ 48 * m * (r + 2) := Nat.mul_le_mul w1 (Nat.succ_le_succ (Nat.zero_le _))
  have gle : 48 * m * (r + 2) ≤ 48 * m2 * (r + 2) + 48 * m2 * (r + 2) + 48 * m2 * (r + 2) := Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 48) hm2) (Nat.le_refl _)) (Nat.le_add_left _ _)
  obtain ⟨j, hj⟩ := BasePlain.le_ex _ _ gle
  refine ⟨48 * m * (r + 2) + 48 * m * (r + 2) + 48 * m * (r + 2), 48 * m2 * (r + 2) + 48 * m2 * (r + 2) + 48 * m2 * (r + 2), ratR.mul k s, v, v2, rho (ratR.mul (cN ratR 35) q) (z7 (ee (cN ratR (2 * (48 * m * (48 * m)) * m)) (ratR.mul τ (ratR.mul τ τ))) τ) (K * K),
    Nat.le_trans G1 (Nat.le_add_left _ _), h0, hh, hcovA, hcovB, v0, hKv, hKv2, rho_0 _ _ y35 z0 _, RatPow.pow2 _ _ y35 z0 (K * K) N N1 hN8 y3, rfl, gA, ?_, ?_⟩
  · have t := key (ratR.neg (ratR.add (ratR.add v v) v)) (48 * m * (r + 2) + 48 * m * (r + 2))
    rw [← Nat.add_assoc] at t
    exact t (fun x l => ratO.le_trans _ _ _ (gA x l) q4)
  · rw [hj] at gB ⊢
    exact key (ratR.neg (ratR.add (ratR.add v2 v2) v2)) j gB

end PickTwo
#print axioms PickTwo.hB
#print axioms PickTwo.vv
#print axioms PickTwo.grd
#print axioms PickTwo.cov
#print axioms PickTwo.sq4
#print axioms PickTwo.pick
