/-
  lib/acc/AccBtoA.lean — T46 shared library, P vs NP cell 5' (round 592, Yu ladder Y4j). The statements A(n,k), B(n,k)
  of Yu's Theorem 7 (with n = m + 1) and the step "B(n,k) and A(n-1,k) imply A(n,k)" (b_to_a), following the
  original: normalize a basis at a variable x (norm_basis), divide by u = u1 + x (Rd), differentiate to get
  g u1 P = 0 (dx_key), apply B to E_x U (exu_indep, exu_ms), cut the multiplier to degree k - 2 (trunc_fac, filling the
  degree claim the original leaves implicit), apply A to span(u2..un), and use u1^2 = (u1 - x)(u1 + x) in Im(U).
    AS, BS, indep_tail, ar3, trunc_fac, sq_in_ig, b_to_a
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRDiv
import lib.acc.AccHiDeg
namespace LibAccBtoA
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR var var_sq Dx)
open LibAccTopDeg (degLe degLe_zero degLe_add degLe_mono)
open LibAccALMTop (lin degLe_lin degLe_neg)
open LibAccThm5Lin (zeroAt degLe_mul0 zero_mul0 Fld)
open LibAccThm5 (setup)
open LibAccVecSp (lcF InSp)
open LibAccEch2 (Indep)
open LibAccQG (PS lin_cube ps_change ps_kill)
open LibAccMS (MS ms_mono IG ig_mono)
open LibAccNormB (norm_basis NB)
open LibAccExU (exu_indep exu_ms)
open LibAccRDiv (Rd rd_split Dx_rd degLe_rd rd_ker dx_key)
open LibAccHiDeg (Hi hi_any0 hi_mono hi_mul hi_lin hi_PS degLe_PS tr degLe_tr hi_sub_tr low_zero)

variable {R : Type} {K : CRing R}

/-- Theorem 7 (A) for dim U = m + 1. -/
def AS (F : Fld K) (N m k : Nat) : Prop :=
  ∀ U : List (Nat → R), U.length = m + 1 → Indep K N U → MS F N (fun i => 4 * i - 2 + 2 * k) U →
    ∀ f : Sq R N, degLe K N f k → (sqR K N).mul f (PS K N U) = (sqR K N).zero → IG (K := K) N U f

/-- Theorem 7 (B) for dim U = m + 1 (degree 2n - 2 + k = 2m + k). -/
def BS (F : Fld K) (N m k : Nat) : Prop :=
  ∀ U : List (Nat → R), U.length = m + 1 → Indep K N U → MS F N (fun i => 4 * i - 3 + 2 * k) U →
    ∀ f : Sq R N, degLe K N f (2 * m + k) → (∀ u, u ∈ U → (sqR K N).mul f (lin K u N) = (sqR K N).zero) →
      ∃ g, f = (sqR K N).mul g (PS K N U)

theorem indep_tail (N : Nat) (w : Nat → R) (Us : List (Nat → R)) (h : Indep K N (w :: Us)) : Indep K N Us := by
  intro c hc i hi
  exact h (fun i => Nat.casesOn (motive := fun _ => R) i K.zero (fun i => c i)) (fun j hj => by
    have e : lcF K Us (fun i => c i) j = K.zero := hc j hj
    show K.add (K.mul K.zero (w j)) (lcF K Us (fun i => c i) j) = K.zero
    rw [e]; lib_ring) (i + 1) (Nat.succ_lt_succ hi)

theorem ar3 (a : Nat) : ∀ M, a + 1 + (2 + M) = a + 2 + M + 1
  | 0 => rfl
  | M + 1 => congrArg Nat.succ (ar3 a M)

/-- **Cutting the multiplier**: from g P = d (W P) with deg W = 2, get d' with deg (g - d' W) <= k, (g - d' W) P = 0. -/
theorem trunc_fac (N : Nat) (g P W d : Sq R N) (k M : Nat)
    (hg : degLe K N g k) (hP : degLe K N P M) (hPh : Hi K N P M) (hW : degLe K N W 2) (hWh : Hi K N W 2)
    (he : (sqR K N).mul g P = (sqR K N).mul d ((sqR K N).mul W P)) :
    ∃ d', degLe K N ((sqR K N).add g ((sqR K N).neg ((sqR K N).mul d' W))) k ∧
      (sqR K N).mul ((sqR K N).add g ((sqR K N).neg ((sqR K N).mul d' W))) P = (sqR K N).zero := by
  let A := sqR K N
  have hWP : Hi K N (A.mul W P) (2 + M) := hi_mul K N W P 2 M hWh hPh
  have hWPd : degLe K N (A.mul W P) (2 + M) := degLe_mul0 K N W P 2 M hW hP
  have hgP : degLe K N (A.mul g P) (k + M) := degLe_mul0 K N g P k M hg hP
  have hdWP : Hi K N (A.mul d (A.mul W P)) (0 + (2 + M)) := hi_mul K N d _ 0 (2 + M) (hi_any0 K N d) hWP
  have z0 : ∀ D, D + 1 ≤ 0 + (2 + M) → degLe K N (A.mul g P) D →
      (sqR K N).mul ((sqR K N).add g ((sqR K N).neg ((sqR K N).mul A.zero W))) P = (sqR K N).zero := by
    intro D hD hdeg
    have hh : Hi K N (A.mul g P) (D + 1) := by rw [he]; exact hi_mono K N _ _ _ hD hdWP
    have z := low_zero K N _ D hdeg hh
    rw [zero_mul0]
    show A.mul (A.add g (A.neg A.zero)) P = A.zero
    rw [show A.mul (A.add g (A.neg A.zero)) P = A.mul g P by lib_ring, z]
  match k, hg, hgP with
  | 0, hg, hgP =>
    refine ⟨A.zero, ?_, z0 M ?_ (degLe_mono K N _ _ _ hgP (Nat.le_of_eq (Nat.zero_add M)))⟩
    · rw [zero_mul0]; exact degLe_add K N _ _ 0 hg (degLe_neg K N _ 0 (degLe_zero K N 0))
    · rw [Nat.zero_add, Nat.add_comm 2 M]; exact Nat.le_succ _
  | 1, hg, hgP =>
    refine ⟨A.zero, ?_, z0 (1 + M) ?_ hgP⟩
    · rw [zero_mul0]; exact degLe_add K N _ _ 1 hg (degLe_neg K N _ 1 (degLe_zero K N 1))
    · rw [Nat.zero_add, Nat.add_comm 1 M, Nat.add_comm 2 M]; exact Nat.le_refl _
  | k + 2, hg, hgP =>
    refine ⟨tr K N k d, degLe_add K N _ _ _ hg (degLe_neg K N _ _ (degLe_mul0 K N _ _ k 2 (degLe_tr K N k d) hW)), ?_⟩
    have e4 : A.mul (A.add d (A.neg (tr K N k d))) (A.mul W P) = A.add (A.mul g P) (A.neg (A.mul (tr K N k d) (A.mul W P))) := by
      rw [he]; lib_ring
    have hdeg : degLe K N (A.mul (A.add d (A.neg (tr K N k d))) (A.mul W P)) (k + 2 + M) := by
      rw [e4]
      exact degLe_add K N _ _ _ hgP (degLe_neg K N _ _ (degLe_mono K N _ _ _ (degLe_mul0 K N _ _ k (2 + M) (degLe_tr K N k d) hWPd)
        (Nat.le_of_eq (Nat.add_assoc k 2 M).symm)))
    have hh : Hi K N (A.mul (A.add d (A.neg (tr K N k d))) (A.mul W P)) (k + 2 + M + 1) := by
      have q := hi_mul K N _ _ (k + 1) (2 + M) (hi_sub_tr K N k d) hWP
      rw [ar3 k M] at q; exact q
    have z := low_zero K N _ _ hdeg hh
    have e2 : A.mul (A.add g (A.neg (A.mul (tr K N k d) W))) P = A.add (A.mul g P) (A.neg (A.mul (tr K N k d) (A.mul W P))) := by lib_ring
    rw [e2, ← e4, z]

/-- u1^2 is in the ideal of span(u), u = u1 + x. -/
theorem sq_in_ig (N x : Nat) (hx : x < N) (w0 : Nat → R) (hw : w0 x = K.one) (Us : List (Nat → R)) (d : Sq R N) :
    IG (K := K) N (w0 :: Us) ((sqR K N).mul d ((sqR K N).mul (lin K (zeroAt K w0 x) N) (lin K (zeroAt K w0 x) N))) := by
  let A := sqR K N
  let u1 := lin K (zeroAt K w0 x) N
  let v := var K N x
  have t := (setup N w0 x hx hw).1
  have e : A.mul d (A.mul u1 u1) = A.mul (A.mul d (A.add u1 (A.neg v))) (lin K w0 N) := by
    rw [t]
    have e1 : A.mul (A.mul d (A.add u1 (A.neg v))) (A.add u1 v) = A.add (A.mul d (A.mul u1 u1)) (A.neg (A.mul d (A.mul v v))) := by lib_ring
    rw [e1, var_sq]
    show A.mul d (A.mul u1 u1) = A.add (A.mul d (A.mul u1 u1)) (A.neg (A.mul d A.zero)); lib_ring
  rw [e]; exact IG.gen _ w0 (InSp.gen w0 (List.Mem.head Us))

/-- **Claim of Theorem 7: B(n,k) and A(n-1,k) imply A(n,k)** (n = m + 2). -/
theorem b_to_a (F : Fld K) (h1 : F.dz K.one = false) (N m k : Nat) (hB : BS F N (m + 1) k) (hA : AS F N m k) :
    AS F N (m + 1) k := by
  intro U hl hi hm f hf hz
  let A := sqR K N
  obtain ⟨x, U', hx, hl', hnb, hi', hsp1, hsp2⟩ := norm_basis F h1 N U (by rw [hl]; exact Nat.le_add_left 1 (m + 1)) hi
  refine ig_mono N U U' hsp1 f ?_
  cases U' with
  | nil => exact hnb.elim
  | cons w0 Us =>
    have hw : w0 x = K.one := hnb.1
    have hU : ∀ v, v ∈ Us → v x = K.zero := hnb.2
    have hUs : Us.length = m + 1 := Nat.succ.inj (hl'.trans hl)
    have hm' := ms_mono F N _ U (w0 :: Us) hm hsp1
    have hz' : A.mul f (PS K N (w0 :: Us)) = A.zero := by
      obtain ⟨c, hc⟩ := ps_change K F N U (w0 :: Us) hl' hsp1
      rw [hc, show A.mul f (A.mul c (PS K N U)) = A.mul c (A.mul f (PS K N U)) by lib_ring, hz]
      show A.mul c A.zero = A.zero; lib_ring
    let g := Rd K N x w0 f
    let u1 := lin K (zeroAt K w0 x) N
    let P := PS K N Us
    have hgD := Dx_rd N x hx w0 hw f
    have hgdeg : degLe K N g k := degLe_rd N x w0 f k hf
    have hgz : A.mul g (PS K N (w0 :: Us)) = A.zero := rd_ker N x hx w0 hw f _ hz' (by
      show A.mul (lin K w0 N) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) P) = A.zero
      rw [show A.mul (lin K w0 N) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) P)
          = A.mul (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (lin K w0 N)) P by lib_ring, lin_cube K F w0 N]
      show A.mul A.zero P = A.zero; lib_ring)
    have key : A.mul (A.mul g u1) P = A.zero := dx_key F N x hx w0 hw Us hU g hgD hgz
    -- apply B to E_x U
    have ha2 : 2 ≤ (fun i => 4 * i - 2 + 2 * k) 1 := Nat.le_add_right 2 (2 * k)
    have haa : ∀ i, 1 ≤ i → (fun i => 4 * i - 3 + 2 * k) i + 1 ≤ (fun i => 4 * i - 2 + 2 * k) i := by
      intro i hi1
      obtain ⟨j, hj⟩ := Nat.le.dest hi1
      rw [← hj, Nat.add_comm 1 j]
      exact Nat.le_of_eq (Nat.add_right_comm (4 * j + 1) (2 * k) 1)
    have hE := hB (zeroAt K w0 x :: Us) (congrArg Nat.succ hUs) (exu_indep F N x hx _ ha2 w0 Us hU hi' hm')
      (exu_ms F N x _ _ haa w0 Us hU hm') (A.mul g P) (by
        have q := degLe_mul0 K N g P k _ hgdeg (degLe_PS K N Us)
        rw [hUs, Nat.add_comm] at q; exact q) (fun u hu => by
        cases hu with
        | head =>
          show A.mul (A.mul g P) u1 = A.zero
          rw [show A.mul (A.mul g P) u1 = A.mul (A.mul g u1) P by lib_ring, key]
        | tail _ hm2 =>
          rw [show A.mul (A.mul g P) (lin K u N) = A.mul g (A.mul P (lin K u N)) by lib_ring,
            ps_kill K F N Us u (InSp.gen u hm2)]
          show A.mul g A.zero = A.zero; lib_ring)
    obtain ⟨d, hd⟩ := hE
    obtain ⟨d', hd1, hd2⟩ := trunc_fac N g P (A.mul u1 u1) d k (2 * Us.length) hgdeg (degLe_PS K N Us) (hi_PS K N Us)
      (degLe_mul0 K N _ _ 1 1 (degLe_lin K _ N) (degLe_lin K _ N)) (hi_mul K N _ _ 1 1 (hi_lin K _ N) (hi_lin K _ N)) hd
    -- apply A to span(u2..un)
    have hIa := hA Us hUs (indep_tail N w0 Us hi') (ms_mono F N _ (w0 :: Us) Us hm' (fun v hv => InSp.gen v (List.Mem.tail w0 hv))) _ hd1 hd2
    have hIg : IG (K := K) N (w0 :: Us) g := by
      have q := IG.add _ _ (ig_mono N (w0 :: Us) Us (fun v hv => InSp.gen v (List.Mem.tail w0 hv)) _ hIa)
        (sq_in_ig N x hx w0 hw Us d')
      rw [show A.add (A.add g (A.neg (A.mul d' (A.mul u1 u1)))) (A.mul d' (A.mul u1 u1)) = g by lib_ring] at q
      exact q
    have q := IG.add _ _ hIg (IG.gen (Dx K N x f) w0 (InSp.gen w0 (List.Mem.head Us)))
    rw [← rd_split N x hx w0 hw f] at q
    exact q

end LibAccBtoA

#print axioms LibAccBtoA.AS
#print axioms LibAccBtoA.BS
#print axioms LibAccBtoA.indep_tail
#print axioms LibAccBtoA.ar3
#print axioms LibAccBtoA.trunc_fac
#print axioms LibAccBtoA.sq_in_ig
#print axioms LibAccBtoA.b_to_a
