/-
  lib/acc/AccYuSupp.lean — T46 shared library, P vs NP cell 5' (round 611, Yu ladder Y7d). Solutions with few ones:
  under Yu's support condition (independent forms u_0, ..., u_m over F_3, every i-dimensional subspace of their span
  with support at least 4i - 2), every right-hand side b has a 0/1 solution x with at most 2(m + 1) ones (yu_supp).
  The product PS U is nonzero of degree 2(m + 1); greedy clearing (grd_small) leaves at most 2(m + 1) variables with
  a nonzero product for the cleared forms, the cube Nullstellensatz step solves the cleared system, and x is that
  solution restricted to the variables left. For gates (0/1 weights): one input with at most 2(m + 1) ones switches
  every gate off (gates_off_small), so at least n - 2(m + 1) inputs stay 0, free for the rest of the argument.
    nthF_map, len_map2, lin_msk, cnt_le, ps_nz, yu_supp, kil_of_md, gates_off_small
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRm
namespace LibAccYuSupp
set_option autoImplicit false
open DetChain
open LibMod (ZN znR)
open LibAccSqZero (Sq sqR)
open LibAccTopDeg (zero_eq)
open LibAccCube1 (isZ isZ_zero)
open LibAccALMTop (lin prod0)
open LibAccALMSol (dz3 linEv alm_f3 isZ_zero_self)
open LibAccEch2 (Indep)
open LibAccQG (PS)
open LibAccMS (MS)
open LibAccTower (fld3)
open LibAccYuF3 (yu_f3)
open LibAccYuSol (nthF ps_prod neg_prod neg_zero_of)
open LibAccFacetCount (cntS)
open LibAccDelta3 (T3)
open LibAccSubXor (ev)
open LibAccKillRes (killR killR_lt kill_exists)
open LibAccLiveSum (kil)
open LibAccGatesOff (formsL nth_formsL len_formsL lin_cnt ev_md)
open LibAccRm (Rm msk Rm_PS cntT grd grd_small isZ_eq)

theorem nthF_map {R : Type} (K : CRing R) (f : (Nat → R) → (Nat → R)) :
    ∀ (U : List (Nat → R)) j, j < U.length → nthF K (U.map f) j = f (nthF K U j)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: U, j + 1, h => nthF_map K f U j (Nat.lt_of_succ_lt_succ h)

theorem len_map2 {X Y : Type} (f : X → Y) : ∀ L : List X, (L.map f).length = L.length
  | [] => rfl
  | _ :: L => congrArg (· + 1) (len_map2 f L)

theorem lin_msk (Z p : Nat → Bool) (u : Nat → ZN 2) : ∀ n,
    linEv (znR 2) (msk (znR 2) Z u) p n = linEv (znR 2) u (fun j => p j && !Z j) n
  | 0 => rfl
  | n + 1 => by
    show (znR 2).add (linEv (znR 2) (msk (znR 2) Z u) p n) (cond (p n) (cond (Z n) (znR 2).zero (u n)) (znR 2).zero)
      = (znR 2).add (linEv (znR 2) u (fun j => p j && !Z j) n) (cond (p n && !Z n) (u n) (znR 2).zero)
    rw [lin_msk Z p u n]
    cases p n <;> cases Z n <;> rfl

theorem cnt_le (x T : Nat → Bool) (h : ∀ j, x j = true → T j = true) : ∀ n, cntT x n ≤ cntT T n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show cntT x n + cond (x n) 1 0 ≤ cntT T n + cond (T n) 1 0
    have ih := cnt_le x T h n
    cases hx : x n with
    | false => exact Nat.le_trans ih (Nat.le_add_right _ _)
    | true => rw [h n hx]; exact Nat.succ_le_succ ih

/-- A nonzero product of squares gives the nonvanishing that the cube Nullstellensatz step needs. -/
theorem ps_nz (N m : Nat) (U : List (Nat → ZN 2)) (hl : U.length = m + 1)
    (h : isZ (znR 2) dz3 N (PS (znR 2) N U) = false) :
    isZ (znR 2) dz3 N (prod0 (znR 2) N (fun j => (sqR (znR 2) N).neg ((sqR (znR 2) N).mul
      (lin (znR 2) (nthF (znR 2) U j) N) (lin (znR 2) (nthF (znR 2) U j) N))) (m + 1)) = false := by
  cases e : isZ (znR 2) dz3 N (prod0 (znR 2) N (fun j => (sqR (znR 2) N).neg ((sqR (znR 2) N).mul
      (lin (znR 2) (nthF (znR 2) U j) N) (lin (znR 2) (nthF (znR 2) U j) N))) (m + 1)) with
  | false => rfl
  | true =>
    have z := isZ_zero (znR 2) dz3 LibAccALMSol.dz3_t N _ e
    rw [zero_eq] at z
    have hp : PS (znR 2) N U = (sqR (znR 2) N).zero := by
      rw [← ps_prod (znR 2) N U, hl]
      cases neg_prod (znR 2) N (fun j => (sqR (znR 2) N).mul (lin (znR 2) (nthF (znR 2) U j) N) (lin (znR 2) (nthF (znR 2) U j) N)) (m + 1) with
      | inl q => rw [← q]; exact z
      | inr q => rw [q] at z; exact neg_zero_of (znR 2) N _ z
    rw [hp, isZ_zero_self (znR 2) dz3 rfl N] at h
    exact Bool.noConfusion h

/-- **A solution with at most 2(m + 1) ones.** -/
theorem yu_supp (N m : Nat) (U : List (Nat → ZN 2)) (hl : U.length = m + 1) (hi : Indep (znR 2) N U)
    (hm : MS fld3 N (fun i => 4 * i - 2) U) (b : Nat → ZN 2) :
    ∃ x : Nat → Bool, cntT x N ≤ 2 * (m + 1) ∧ ∀ j, j < m + 1 → linEv (znR 2) (nthF (znR 2) U j) x N = b j := by
  have hg : isZ (znR 2) fld3.dz N (PS (znR 2) N U) = false := by
    cases e : isZ (znR 2) fld3.dz N (PS (znR 2) N U) with
    | false => rfl
    | true => exact absurd (isZ_eq (znR 2) fld3 N _ e) (yu_f3 N m U hl hi hm)
  have hd := LibAccHiDeg.degLe_PS (K := znR 2) N U
  rw [hl] at hd
  obtain ⟨hnz, hcnt⟩ := grd_small (znR 2) fld3 N (PS (znR 2) N U) (2 * (m + 1)) hg hd
  let Z := grd (znR 2) fld3 N (PS (znR 2) N U) N
  rw [Rm_PS] at hnz
  have hl' : (U.map (msk (znR 2) Z)).length = m + 1 := by rw [len_map2]; exact hl
  obtain ⟨p, hp⟩ := alm_f3 N (m + 1) (nthF (znR 2) (U.map (msk (znR 2) Z))) b (ps_nz N m _ hl' hnz)
  refine ⟨fun j => p j && !Z j, Nat.le_trans (cnt_le _ (fun j => !Z j) (fun j hj => by
      cases e : Z j with
      | false => rfl
      | true => rw [e] at hj; exact absurd hj (by cases p j <;> exact fun h => Bool.noConfusion h)) N) hcnt, fun j hj => ?_⟩
  have q := hp j hj
  rw [nthF_map (znR 2) (msk (znR 2) Z) U j (by rw [hl]; exact hj), lin_msk] at q
  exact q

theorem kil_of_md (t : T3) (c : Nat) (h : LibMod.md 3 c = killR t) : kil t c = false := by
  have a : ev t c = ev t (killR t) := by
    have q := ev_md t c 0; rw [h] at q; exact q
  have b : ev t (c + 2) = ev t (killR t + 2) := by
    have q := ev_md t c 2; rw [h] at q; exact q
  show xor (ev t c) (ev t (c + 2)) = false
  rw [a, b, ← kill_exists t]
  cases ev t (killR t) <;> rfl

/-- **All gates off with at most 2(m + 1) inputs set to 1.** -/
theorem gates_off_small (N m : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (hi : Indep (znR 2) N (formsL S 0 (m + 1)))
    (hm : MS fld3 N (fun i => 4 * i - 2) (formsL S 0 (m + 1))) :
    ∃ x : Nat → Bool, cntT x N ≤ 2 * (m + 1) ∧ ∀ g, g < m + 1 → kil (t g) (cntS (S g) x N) = false := by
  obtain ⟨x, hc, hx⟩ := yu_supp N m _ (len_formsL S (m + 1) 0) hi hm (fun g => LibMod.mk 2 (killR (t g)))
  refine ⟨x, hc, fun g hg => kil_of_md (t g) _ ?_⟩
  have e := congrArg Subtype.val (hx g hg)
  rw [nth_formsL S (m + 1) 0 g hg, Nat.zero_add, lin_cnt] at e
  exact e.trans (LibMod.md_of_lt (by decide) (killR_lt (t g)))

end LibAccYuSupp

#print axioms LibAccYuSupp.nthF_map
#print axioms LibAccYuSupp.len_map2
#print axioms LibAccYuSupp.lin_msk
#print axioms LibAccYuSupp.cnt_le
#print axioms LibAccYuSupp.ps_nz
#print axioms LibAccYuSupp.yu_supp
#print axioms LibAccYuSupp.kil_of_md
#print axioms LibAccYuSupp.gates_off_small
