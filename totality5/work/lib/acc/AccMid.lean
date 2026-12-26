/-
  lib/acc/AccMid.lean — T46 shared library, P vs NP cell 5' (round 600, Yu ladder Y4k4). The middle of the claim
  "A(n, k-1) implies B(n, k)" in Yu's Theorem 7: with W = (u_1 + x) :: u_n :: (u_2, ..., u_{n-1}) normalized at x,
  ms_i(W) >= 4i - 3 + 2k, ms_i(u_2..u_{n-1}) >= 4i + 1 + 2k, d_x g = 0, deg g <= k and g u_n in the ideal of
  span(u_1 + x, u_2, ..., u_{n-1}), the element g lies in the ideal of span(W) (mid). The proof follows the paper:
  equation (2) (step2), A(n, k-1) on E_x(W) for d_x(a_1) (only when k >= 2; for k <= 1 that element is zero by
  degree), and the dummy variable y with A(n-1, k) in N + 1 variables (dummy).
    killP, d0_kill, ha2_arith, haa_arith, mid_form, mid
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccStep2
namespace LibAccMid
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR Dx)
open LibAccTopDeg (degLe degLe_zero degLe_add)
open LibAccALMTop (lin degLe_lin)
open LibAccThm5Lin (Fld zeroAt degLe_mul0 Dx_deg0 degLe_Dx)
open LibAccVecSp (InSp)
open LibAccEch2 (Indep)
open LibAccQG (PS lin_cube ps_kill)
open LibAccMS (MS IG ig_mono ms_mono)
open LibAccExU (exu_indep exu_ms)
open LibAccBtoA (AS indep_tail sq_in_ig)
open LibAccIGSum (sumL ig_sum sum_trunc sum_kill)
open LibAccDummy (dummy)
open LibAccStep2 (step2 ig_deg0 kill_tail)

variable {R : Type} {K : CRing R}

theorem killP (F : Fld K) (N : Nat) (Vs : List (Nat → R)) :
    ∀ v, v ∈ Vs → (sqR K N).mul (lin K v N) (PS K N Vs) = (sqR K N).zero := by
  intro v hv
  let A := sqR K N
  rw [show A.mul (lin K v N) (PS K N Vs) = A.mul (PS K N Vs) (lin K v N) by lib_ring]
  exact ps_kill K F N Vs v (InSp.gen v hv)

/-- From (2): d_x(c_0) u_1^2 u_n^2 P = 0. -/
theorem d0_kill (F : Fld K) (N : Nat) (g D0 u1 lun : Sq R N) (Vs : List (Nat → R)) (e : Nat → Sq R N)
    (hcube : (sqR K N).mul ((sqR K N).mul lun lun) lun = (sqR K N).zero)
    (h2 : (sqR K N).add ((sqR K N).mul g lun) ((sqR K N).mul D0 ((sqR K N).mul u1 u1)) = sumL K N e Vs) :
    (sqR K N).mul D0 ((sqR K N).mul ((sqR K N).mul u1 u1) ((sqR K N).mul ((sqR K N).mul lun lun) (PS K N Vs))) = (sqR K N).zero := by
  let A := sqR K N
  have k1 : A.mul (sumL K N e Vs) (A.mul (A.mul lun lun) (PS K N Vs)) = A.zero :=
    sum_kill N _ Vs e (kill_tail F N Vs (A.mul lun lun))
  rw [← h2] at k1
  have ee : A.mul D0 (A.mul (A.mul u1 u1) (A.mul (A.mul lun lun) (PS K N Vs)))
      = A.add (A.mul (A.add (A.mul g lun) (A.mul D0 (A.mul u1 u1))) (A.mul (A.mul lun lun) (PS K N Vs)))
          (A.neg (A.mul (A.mul g (PS K N Vs)) (A.mul (A.mul lun lun) lun))) := by lib_ring
  rw [ee, k1, hcube]; lib_ring

theorem ha2_arith (k' : Nat) : 2 ≤ (fun i => 4 * i - 3 + 2 * (k' + 1)) 1 :=
  Nat.le_trans (Nat.le_add_left 2 (2 * k')) (Nat.le_add_left (2 * k' + 2) 1)

theorem haa_arith (k' : Nat) : ∀ i, 1 ≤ i → (fun i => 4 * i - 2 + 2 * k') i + 1 ≤ (fun i => 4 * i - 3 + 2 * (k' + 1)) i := by
  intro i hi1
  obtain ⟨j, hj⟩ := Nat.le.dest hi1
  rw [← hj, Nat.add_comm 1 j]
  show (4 * j + 1 + 1 + 2 * k') + 1 ≤ (4 * j + 1 + 2 * k' + 1) + 1
  exact Nat.le_of_eq (congrArg (· + 1) (Nat.add_right_comm (4 * j + 1) 1 (2 * k')))

/-- The element G = g + d_1 u_1^2 of the paper. -/
theorem mid_form (F : Fld K) (N m k : Nat) (hAp : ∀ k', k = k' + 1 → AS F N (m + 1) k')
    (x : Nat) (hx : x < N) (w0 : Nat → R) (un : Nat → R) (hun : un x = K.zero)
    (Vs : List (Nat → R)) (hV : ∀ v, v ∈ Vs → v x = K.zero) (hl : Vs.length = m)
    (hiW : Indep K N (w0 :: un :: Vs)) (hmW : MS F N (fun i => 4 * i - 3 + 2 * k) (w0 :: un :: Vs))
    (g c0 : Sq R N) (hc0 : degLe K N c0 k) (e : Nat → Sq R N)
    (h2 : (sqR K N).add ((sqR K N).mul g (lin K un N))
      ((sqR K N).mul (Dx K N x c0) ((sqR K N).mul (lin K (zeroAt K w0 x) N) (lin K (zeroAt K w0 x) N))) = sumL K N e Vs) :
    ∃ d1 : Sq R N, degLe K N ((sqR K N).mul d1 ((sqR K N).mul (lin K (zeroAt K w0 x) N) (lin K (zeroAt K w0 x) N))) k ∧
      (sqR K N).mul ((sqR K N).add ((sqR K N).mul g (lin K un N))
        ((sqR K N).mul ((sqR K N).mul d1 ((sqR K N).mul (lin K (zeroAt K w0 x) N) (lin K (zeroAt K w0 x) N))) (lin K un N)))
        (PS K N Vs) = (sqR K N).zero := by
  let A := sqR K N
  let u1 := lin K (zeroAt K w0 x) N
  let lun := lin K un N
  let P := PS K N Vs
  have k1 : A.mul (sumL K N e Vs) P = A.zero := sum_kill N P Vs e (killP F N Vs)
  rw [← h2] at k1
  have hz : Dx K N x c0 = A.zero → ∃ d1 : Sq R N, degLe K N (A.mul d1 (A.mul u1 u1)) k ∧
      A.mul (A.add (A.mul g lun) (A.mul (A.mul d1 (A.mul u1 u1)) lun)) P = A.zero := by
    intro hD
    refine ⟨A.zero, ?_, ?_⟩
    · rw [show A.mul A.zero (A.mul u1 u1) = A.zero by lib_ring]; exact degLe_zero K N k
    · rw [hD] at k1
      rw [show A.mul (A.add (A.mul g lun) (A.mul (A.mul A.zero (A.mul u1 u1)) lun)) P
          = A.mul (A.add (A.mul g lun) (A.mul A.zero (A.mul u1 u1))) P by lib_ring]
      exact k1
  cases k with
  | zero => exact hz (Dx_deg0 K N x c0 hc0)
  | succ k' =>
    have hA := hAp k' rfl
    have hUs : ∀ v, v ∈ un :: Vs → v x = K.zero := fun v hv => by
      cases hv with
      | head => exact hun
      | tail _ h => exact hV v h
    have hD0 : IG (K := K) N (zeroAt K w0 x :: un :: Vs) (Dx K N x c0) :=
      hA (zeroAt K w0 x :: un :: Vs) (by show (Vs.length + 1) + 1 = m + 1 + 1; rw [hl])
        (exu_indep F N x hx _ (ha2_arith k') w0 (un :: Vs) hUs hiW hmW)
        (exu_ms F N x _ _ (haa_arith k') w0 (un :: Vs) hUs hmW) (Dx K N x c0) (degLe_Dx K N x c0 k' hc0)
        (d0_kill F N g _ u1 lun Vs e (lin_cube K F un N) h2)
    cases k' with
    | zero => exact hz (ig_deg0 N _ _ hD0 (degLe_Dx K N x c0 0 hc0))
    | succ j =>
      obtain ⟨a, ha⟩ := ig_sum N _ _ hD0
      obtain ⟨d, hd, hdd⟩ := sum_trunc N _ a (j + 1) (by rw [← ha]; exact degLe_Dx K N x c0 (j + 1) hc0)
      have eD : Dx K N x c0 = A.add (A.mul (d 0) u1) (A.add (A.mul (d 1) lun) (sumL K N (fun i => d (i + 2)) Vs)) := ha.trans hd
      refine ⟨d 1, degLe_mul0 K N (d 1) (A.mul u1 u1) j 2 (hdd 1 j (Nat.le_refl _))
        (degLe_mul0 K N _ _ 1 1 (degLe_lin K _ N) (degLe_lin K _ N)), ?_⟩
      have k2 : A.mul (sumL K N (fun i => d (i + 2)) Vs) (A.mul (A.mul u1 u1) P) = A.zero :=
        sum_kill N _ Vs _ (kill_tail F N Vs (A.mul u1 u1))
      have k3 : A.mul (A.mul u1 u1) u1 = A.zero := lin_cube K F (zeroAt K w0 x) N
      have ee : A.mul (A.add (A.mul g lun) (A.mul (A.mul (d 1) (A.mul u1 u1)) lun)) P
          = A.add (A.add (A.mul (A.add (A.mul g lun) (A.mul (Dx K N x c0) (A.mul u1 u1))) P)
              (A.neg (A.mul (A.mul (d 0) P) (A.mul (A.mul u1 u1) u1))))
              (A.neg (A.mul (sumL K N (fun i => d (i + 2)) Vs) (A.mul (A.mul u1 u1) P))) := by
        rw [eD]; lib_ring
      rw [ee, k1, k3, k2]; lib_ring

/-- **The middle of the claim: g lies in the ideal of span(W).** -/
theorem mid (F : Fld K) (N m k : Nat) (hA0 : AS F (N + 1) m k) (hAp : ∀ k', k = k' + 1 → AS F N (m + 1) k')
    (x : Nat) (hx : x < N) (w0 : Nat → R) (hw : w0 x = K.one) (un : Nat → R) (hun : un x = K.zero)
    (Vs : List (Nat → R)) (hV : ∀ v, v ∈ Vs → v x = K.zero) (hl : Vs.length = m)
    (hiW : Indep K N (w0 :: un :: Vs)) (hmW : MS F N (fun i => 4 * i - 3 + 2 * k) (w0 :: un :: Vs))
    (hmV : MS F N (fun i => 4 * i + 1 + 2 * k) Vs)
    (g : Sq R N) (hg : Dx K N x g = (sqR K N).zero) (hgd : degLe K N g k)
    (hI : IG (K := K) N (w0 :: Vs) ((sqR K N).mul g (lin K un N))) : IG (K := K) N (w0 :: un :: Vs) g := by
  let A := sqR K N
  obtain ⟨a, ha⟩ := ig_sum N _ _ hI
  obtain ⟨c, hc, hcd⟩ := sum_trunc N (w0 :: Vs) a (k + 1) (by rw [← ha]; exact degLe_mul0 K N g _ k 1 hgd (degLe_lin K un N))
  have he : A.mul g (lin K un N) = A.add (A.mul (c 0) (lin K w0 N)) (sumL K N (fun i => c (i + 1)) Vs) := ha.trans hc
  have h2 := step2 N x hx w0 hw un hun Vs hV g hg (c 0) (fun i => c (i + 1)) he
  obtain ⟨d1, hd1, hz⟩ := mid_form F N m k hAp x hx w0 un hun Vs hV hl hiW hmW g (c 0) (hcd 0 k (Nat.le_refl _)) _ h2
  have hGz : A.mul (A.mul (A.add g (A.mul d1 (A.mul (lin K (zeroAt K w0 x) N) (lin K (zeroAt K w0 x) N)))) (lin K un N)) (PS K N Vs) = A.zero := by
    rw [show A.mul (A.add g (A.mul d1 (A.mul (lin K (zeroAt K w0 x) N) (lin K (zeroAt K w0 x) N)))) (lin K un N)
        = A.add (A.mul g (lin K un N)) (A.mul (A.mul d1 (A.mul (lin K (zeroAt K w0 x) N) (lin K (zeroAt K w0 x) N))) (lin K un N)) by lib_ring]
    exact hz
  have hIG := dummy F N m k hA0 un Vs hl (indep_tail N w0 (un :: Vs) hiW) hmV
    (ms_mono F N _ (w0 :: un :: Vs) (un :: Vs) hmW (fun v hv => InSp.gen v (List.Mem.tail w0 hv))) _
    (degLe_add K N _ _ k hgd hd1) hGz
  have q := IG.add _ _ (ig_mono N (w0 :: un :: Vs) (un :: Vs) (fun v hv => InSp.gen v (List.Mem.tail w0 hv)) _ hIG)
    (sq_in_ig N x hx w0 hw (un :: Vs) (A.neg d1))
  rw [show A.add (A.add g (A.mul d1 (A.mul (lin K (zeroAt K w0 x) N) (lin K (zeroAt K w0 x) N))))
      (A.mul (A.neg d1) (A.mul (lin K (zeroAt K w0 x) N) (lin K (zeroAt K w0 x) N))) = g by lib_ring] at q
  exact q

end LibAccMid

#print axioms LibAccMid.killP
#print axioms LibAccMid.d0_kill
#print axioms LibAccMid.ha2_arith
#print axioms LibAccMid.haa_arith
#print axioms LibAccMid.mid_form
#print axioms LibAccMid.mid
