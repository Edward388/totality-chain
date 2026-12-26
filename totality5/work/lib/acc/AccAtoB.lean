/-
  lib/acc/AccAtoB.lean — T46 shared library, P vs NP cell 5' (round 601, Yu ladder Y4k5). The claim "A(n, k-1) implies
  B(n, k)" of Yu's Theorem 7 (v2), for n = m + 2 over a constructive field of characteristic 3 with pairwise distinct
  scalars e: from B(n-1, k+2), A(n-1, k+1), A(n-1, k) in N + 1 variables, and A(n, k-1) when k >= 1, get B(n, k)
  (a_to_b). Steps as in the paper: Lemma 6 gives V inside U with ms_i(V) >= 4i + 1 + 2k; V is normalized at a
  coordinate x; u_n is a vector of U outside span(V), cleared at x; B(n-1, k+2) gives f = g PS(V); g is cut to degree
  k and made free of x (Rd); A(n-1, k+1) gives g u_n in the ideal of V; the middle step (mid) gives g in the ideal of
  W = V + u_n; then f = h u_n PS(V), and A(n, k-1) on W gives f = d PS(W), moved to PS(U) by ps_change.
    mono_a, arith_v, arith_b, arith_c, arith_f, deg_conv, a_to_b
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMid
namespace LibAccAtoB
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR Dx)
open LibAccTopDeg (degLe degLe_zero)
open LibAccALMTop (lin degLe_lin)
open LibAccThm5Lin (Fld zeroAt degLe_mul0)
open LibAccVecSp (InSp inSp_trans)
open LibAccEch2 (Indep)
open LibAccQG (PS lin_cube ps_change)
open LibAccMS (MS IG ms_mono ker_span)
open LibAccHiDeg (Hi hi_any0 hi_mul hi_lin hi_PS degLe_PS low_zero)
open LibAccNormB (norm_basis NB)
open LibAccElim (indep_cons outside)
open LibAccAvoid (Gen)
open LibAccLem6 (lemma6)
open LibAccRDiv (Rd rd_split Dx_rd degLe_rd)
open LibAccBtoA (AS BS)
open LibAccIGSum (sumL ig_sum sum_kill cut_mul)
open LibAccStep2 (indep_swap ms_le kill_tail)
open LibAccMid (mid)

variable {R : Type} {K : CRing R}

theorem mono_a (k : Nat) : ∀ i j, i ≤ j → (fun i => 4 * i - 3 + 2 * k) i ≤ (fun i => 4 * i - 3 + 2 * k) j :=
  fun _ _ h => Nat.add_le_add_right (Nat.sub_le_sub_right (Nat.mul_le_mul (Nat.le_refl 4) h) 3) (2 * k)

theorem arith_v (k : Nat) : ∀ i, 1 ≤ i → (fun i => 4 * i + 1 + 2 * k) i ≤ (fun i => (fun i => 4 * i - 3 + 2 * k) (1 + i)) i := by
  intro i _
  show 4 * i + 1 + 2 * k ≤ 4 * (1 + i) - 3 + 2 * k
  rw [Nat.add_comm 1 i]
  exact Nat.le_refl _

theorem arith_b (k : Nat) : ∀ i, 1 ≤ i → (fun i => 4 * i - 3 + 2 * (k + 2)) i ≤ (fun i => 4 * i + 1 + 2 * k) i := by
  intro i hi1
  obtain ⟨j, hj⟩ := Nat.le.dest hi1
  rw [← hj, Nat.add_comm 1 j]
  show 4 * j + 1 + (2 * k + 4) ≤ 4 * j + 1 + 4 + 2 * k
  exact Nat.le_of_eq ((Nat.add_assoc (4 * j + 1) (2 * k) 4).symm.trans (Nat.add_right_comm (4 * j + 1) (2 * k) 4))

theorem arith_c (k : Nat) : ∀ i, 1 ≤ i → (fun i => 4 * i - 2 + 2 * (k + 1)) i ≤ (fun i => 4 * i + 1 + 2 * k) i := by
  intro i hi1
  obtain ⟨j, hj⟩ := Nat.le.dest hi1
  rw [← hj, Nat.add_comm 1 j]
  show 4 * j + 2 + (2 * k + 2) ≤ 4 * j + 4 + 1 + 2 * k
  exact Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (4 * j + 2) (2 * k) 2).symm.trans (Nat.add_right_comm (4 * j + 2) (2 * k) 2)))
    (Nat.add_le_add_right (Nat.le_succ (4 * j + 4)) (2 * k))

theorem arith_f (k' : Nat) : ∀ i, 1 ≤ i → (fun i => 4 * i - 2 + 2 * k') i ≤ (fun i => 4 * i - 3 + 2 * (k' + 1)) i := by
  intro i hi1
  obtain ⟨j, hj⟩ := Nat.le.dest hi1
  rw [← hj, Nat.add_comm 1 j]
  show 4 * j + 1 + 1 + 2 * k' ≤ 4 * j + 1 + (2 * k' + 2)
  exact Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm (4 * j + 1) 1 (2 * k')))
    (Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq (Nat.add_assoc (4 * j + 1) (2 * k') 2)))

theorem deg_conv (X k' : Nat) : k' + (X + 1) = X + (k' + 1) :=
  (Nat.add_comm k' (X + 1)).trans (Nat.add_right_comm X 1 k')

/-- **Claim: A(n, k-1) implies B(n, k)** (with the induction hypotheses for n - 1). -/
theorem a_to_b (F : Fld K) (h1 : F.dz K.one = false) (N m k : Nat) (e : Nat → R) (he : Gen F e)
    (hB2 : BS F N m (k + 2)) (hA1 : AS F N m (k + 1)) (hA0 : AS F (N + 1) m k)
    (hAp : ∀ k', k = k' + 1 → AS F N (m + 1) k') : BS F N (m + 1) k := by
  intro U hl hi hm f hf hk
  let A := sqR K N
  -- Lemma 6
  obtain ⟨V, hVl, hVi, hVsp, hVm⟩ := lemma6 F h1 N e he _ (mono_a k) U hi hm (m + 1) 1
    (by rw [hl]; exact Nat.add_comm 1 (m + 1))
  have hVm' : MS F N (fun i => 4 * i + 1 + 2 * k) V := ms_le F N _ _ V hVm (arith_v k)
  -- normalize V at x
  obtain ⟨x, V', hx, hl'', hnb, hi', hsp1, _⟩ := norm_basis F h1 N V (by rw [hVl]; exact Nat.le_add_left 1 m) hVi
  cases V' with
  | nil => exact hnb.elim
  | cons w0 Vs =>
    have hw : w0 x = K.one := hnb.1
    have hV : ∀ v, v ∈ Vs → v x = K.zero := hnb.2
    have hVsl : Vs.length = m := Nat.succ.inj (hl''.trans hVl)
    have hspU : ∀ v, v ∈ w0 :: Vs → InSp K N U v := fun v hv => inSp_trans K N U V hVsp v (hsp1 v hv)
    -- choose u_n outside span(V')
    obtain ⟨u, huU, hnot⟩ := outside F h1 N U (w0 :: Vs) hi
      (by rw [hl]; show Vs.length + 1 < m + 1 + 1; rw [hVsl]; exact Nat.lt_succ_self _)
    let un : Nat → R := fun j => K.add (u j) (K.neg (K.mul (u x) (w0 j)))
    have hun : un x = K.zero := by
      show K.add (u x) (K.neg (K.mul (u x) (w0 x))) = K.zero
      rw [hw]; lib_ring
    have hw0V : InSp K N (w0 :: Vs) w0 := InSp.gen w0 (List.Mem.head Vs)
    have hnot' : ¬ InSp K N (w0 :: Vs) un := fun h => hnot (InSp.congr _ _
      (InSp.add un (fun j => K.mul (u x) (w0 j)) h (InSp.smul (u x) w0 hw0V))
      (fun j _ => by show K.add (K.add (u j) (K.neg (K.mul (u x) (w0 j)))) (K.mul (u x) (w0 j)) = u j; lib_ring))
    have hunU : InSp K N U un := InSp.congr _ _
      (InSp.add u (fun j => K.mul (K.neg (u x)) (w0 j)) (InSp.gen u huU) (InSp.smul (K.neg (u x)) w0 (hspU w0 (List.Mem.head Vs))))
      (fun j _ => by show K.add (u j) (K.mul (K.neg (u x)) (w0 j)) = K.add (u j) (K.neg (K.mul (u x) (w0 j))); lib_ring)
    have hiW : Indep K N (w0 :: un :: Vs) := indep_swap N un w0 Vs (indep_cons F N un (w0 :: Vs) hi' hnot')
    have hWsp : ∀ v, v ∈ w0 :: un :: Vs → InSp K N U v := by
      intro v hv
      cases hv with
      | head => exact hspU w0 (List.Mem.head Vs)
      | tail _ h =>
        cases h with
        | head => exact hunU
        | tail _ h2 => exact hspU v (List.Mem.tail w0 h2)
    have hmW : MS F N (fun i => 4 * i - 3 + 2 * k) (w0 :: un :: Vs) := ms_mono F N _ U _ hm hWsp
    have hmV' : MS F N (fun i => 4 * i + 1 + 2 * k) (w0 :: Vs) := ms_mono F N _ V _ hVm' hsp1
    have hmVs : MS F N (fun i => 4 * i + 1 + 2 * k) Vs := ms_mono F N _ _ Vs hmV' (fun v hv => InSp.gen v (List.Mem.tail w0 hv))
    have hkU : ∀ v, InSp K N U v → A.mul f (lin K v N) = A.zero := ker_span N U f hk
    have hlV : (w0 :: Vs).length = m + 1 := congrArg (· + 1) hVsl
    -- B(n-1, k+2) on V'
    have hfB : degLe K N f (2 * m + (k + 2)) := by
      have q : 2 * (m + 1) + k = 2 * m + (k + 2) := (Nat.add_assoc (2 * m) 2 k).trans (congrArg (2 * m + ·) (Nat.add_comm 2 k))
      rw [← q]; exact hf
    obtain ⟨g0, hg0⟩ := hB2 (w0 :: Vs) hlV hi' (ms_le F N _ _ _ hmV' (arith_b k)) f hfB
      (fun v hv => hkU v (hspU v hv))
    -- cut g0 to degree k, then make it free of x
    have hfk : degLe K N f (k + 2 * (w0 :: Vs).length) := by
      rw [hlV, Nat.add_comm]; exact hf
    obtain ⟨hft, htd⟩ := cut_mul N f g0 (PS K N (w0 :: Vs)) k _ (hi_PS K N _) (degLe_PS K N _) hfk hg0
    have hcubeV : A.mul (lin K w0 N) (PS K N (w0 :: Vs)) = A.zero := by
      show A.mul (lin K w0 N) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (PS K N Vs)) = A.zero
      rw [show A.mul (lin K w0 N) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (PS K N Vs))
          = A.mul (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (lin K w0 N)) (PS K N Vs) by lib_ring, lin_cube K F w0 N]
      show A.mul A.zero (PS K N Vs) = A.zero; lib_ring
    have hfg : f = A.mul (Rd K N x w0 (LibAccHiDeg.tr K N k g0)) (PS K N (w0 :: Vs)) := by
      have q := rd_split N x hx w0 hw (LibAccHiDeg.tr K N k g0)
      rw [hft]
      conv => lhs; rw [q]
      rw [show A.mul (A.add (Rd K N x w0 (LibAccHiDeg.tr K N k g0)) (A.mul (Dx K N x (LibAccHiDeg.tr K N k g0)) (lin K w0 N))) (PS K N (w0 :: Vs))
          = A.add (A.mul (Rd K N x w0 (LibAccHiDeg.tr K N k g0)) (PS K N (w0 :: Vs)))
              (A.mul (Dx K N x (LibAccHiDeg.tr K N k g0)) (A.mul (lin K w0 N) (PS K N (w0 :: Vs)))) by lib_ring, hcubeV]
      lib_ring
    -- A(n-1, k+1) on V'
    have hgun : A.mul (A.mul (Rd K N x w0 (LibAccHiDeg.tr K N k g0)) (lin K un N)) (PS K N (w0 :: Vs)) = A.zero := by
      rw [show A.mul (A.mul (Rd K N x w0 (LibAccHiDeg.tr K N k g0)) (lin K un N)) (PS K N (w0 :: Vs))
          = A.mul (A.mul (Rd K N x w0 (LibAccHiDeg.tr K N k g0)) (PS K N (w0 :: Vs))) (lin K un N) by lib_ring, ← hfg]
      exact hkU un hunU
    have hgd : degLe K N (Rd K N x w0 (LibAccHiDeg.tr K N k g0)) k := degLe_rd N x w0 _ k htd
    have hIgu := hA1 (w0 :: Vs) hlV hi' (ms_le F N _ _ _ hmV' (arith_c k)) _
      (degLe_mul0 K N _ _ k 1 hgd (degLe_lin K un N)) hgun
    -- the middle step
    have hIg := mid F N m k hA0 hAp x hx w0 hw un hun Vs hV hVsl hiW hmW hmVs _ (Dx_rd N x hx w0 hw _) hgd hIgu
    -- f = h u_n PS(V')
    obtain ⟨b, hb⟩ := ig_sum N _ _ hIg
    let Q := A.mul (lin K un N) (PS K N (w0 :: Vs))
    have hfQ : f = A.mul (b 1) Q := by
      rw [hfg, hb]
      show A.mul (A.add (A.mul (b 0) (lin K w0 N)) (A.add (A.mul (b 1) (lin K un N)) (sumL K N (fun i => b (i + 2)) Vs))) (PS K N (w0 :: Vs)) = _
      have k2 : A.mul (sumL K N (fun i => b (i + 2)) Vs) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (PS K N Vs)) = A.zero :=
        sum_kill N _ Vs _ (kill_tail F N Vs _)
      have k2' : A.mul (sumL K N (fun i => b (i + 2)) Vs) (PS K N (w0 :: Vs)) = A.zero := k2
      rw [show A.mul (A.add (A.mul (b 0) (lin K w0 N)) (A.add (A.mul (b 1) (lin K un N)) (sumL K N (fun i => b (i + 2)) Vs))) (PS K N (w0 :: Vs))
          = A.add (A.add (A.mul (b 0) (A.mul (lin K w0 N) (PS K N (w0 :: Vs)))) (A.mul (b 1) Q))
              (A.mul (sumL K N (fun i => b (i + 2)) Vs) (PS K N (w0 :: Vs))) by lib_ring, hcubeV, k2']
      lib_ring
    have hQh : Hi K N Q (1 + 2 * (w0 :: Vs).length) := hi_mul K N _ _ 1 _ (hi_lin K un N) (hi_PS K N _)
    have hQd : degLe K N Q (1 + 2 * (w0 :: Vs).length) := degLe_mul0 K N _ _ 1 _ (degLe_lin K un N) (degLe_PS K N _)
    have hM : 1 + 2 * (w0 :: Vs).length = 2 * (m + 1) + 1 := by rw [hlV]; exact Nat.add_comm 1 _
    cases k with
    | zero =>
      have hfz : f = A.zero := by
        apply low_zero K N f (2 * (m + 1) + 0) hf
        have q := hi_mul K N (b 1) Q 0 _ (hi_any0 K N (b 1)) hQh
        rw [hM, Nat.zero_add] at q
        rw [hfQ]; exact q
      exact ⟨A.zero, by rw [hfz]; lib_ring⟩
    | succ k' =>
      have hfM : degLe K N f (k' + (1 + 2 * (w0 :: Vs).length)) := by
        rw [hM, deg_conv]; exact hf
      obtain ⟨hft2, htd2⟩ := cut_mul N f (b 1) Q k' _ hQh hQd hfM hfQ
      have hzW : A.mul (LibAccHiDeg.tr K N k' (b 1)) (PS K N (w0 :: un :: Vs)) = A.zero := by
        show A.mul (LibAccHiDeg.tr K N k' (b 1)) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (A.mul (A.mul (lin K un N) (lin K un N)) (PS K N Vs))) = A.zero
        have q := hkU un hunU
        rw [hft2] at q
        rw [show A.mul (LibAccHiDeg.tr K N k' (b 1)) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (A.mul (A.mul (lin K un N) (lin K un N)) (PS K N Vs)))
            = A.mul (A.mul (LibAccHiDeg.tr K N k' (b 1)) (A.mul (lin K un N) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (PS K N Vs)))) (lin K un N) by lib_ring]
        exact q
      have hIh := hAp k' rfl (w0 :: un :: Vs) (by show Vs.length + 1 + 1 = m + 1 + 1; rw [hVsl]) hiW
        (ms_le F N _ _ _ hmW (arith_f k')) _ htd2 hzW
      obtain ⟨d, hd⟩ := ig_sum N _ _ hIh
      obtain ⟨c, hc⟩ := ps_change K F N U (w0 :: un :: Vs) (by rw [hl]; show Vs.length + 1 + 1 = m + 1 + 1; rw [hVsl]) hWsp
      refine ⟨A.mul (d 1) c, ?_⟩
      have k3 : A.mul (sumL K N (fun i => d (i + 2)) Vs) (A.mul (A.mul (lin K un N) (A.mul (lin K w0 N) (lin K w0 N))) (PS K N Vs)) = A.zero :=
        sum_kill N _ Vs _ (kill_tail F N Vs _)
      have k4 : A.mul (A.mul (lin K w0 N) (lin K w0 N)) (lin K w0 N) = A.zero := lin_cube K F w0 N
      rw [hft2, hd]
      show A.mul (A.add (A.mul (d 0) (lin K w0 N)) (A.add (A.mul (d 1) (lin K un N)) (sumL K N (fun i => d (i + 2)) Vs)))
        (A.mul (lin K un N) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (PS K N Vs))) = A.mul (A.mul (d 1) c) (PS K N U)
      have hPW : PS K N (w0 :: un :: Vs) = A.mul (A.mul (lin K w0 N) (lin K w0 N)) (A.mul (A.mul (lin K un N) (lin K un N)) (PS K N Vs)) := rfl
      rw [show A.mul (A.mul (d 1) c) (PS K N U) = A.mul (d 1) (A.mul c (PS K N U)) by lib_ring, ← hc, hPW]
      rw [show A.mul (A.add (A.mul (d 0) (lin K w0 N)) (A.add (A.mul (d 1) (lin K un N)) (sumL K N (fun i => d (i + 2)) Vs)))
          (A.mul (lin K un N) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (PS K N Vs)))
          = A.add (A.add (A.mul (A.mul (d 0) (A.mul (lin K un N) (PS K N Vs))) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (lin K w0 N)))
              (A.mul (d 1) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (A.mul (A.mul (lin K un N) (lin K un N)) (PS K N Vs)))))
              (A.mul (sumL K N (fun i => d (i + 2)) Vs) (A.mul (A.mul (lin K un N) (A.mul (lin K w0 N) (lin K w0 N))) (PS K N Vs))) by lib_ring,
        k4, k3]
      lib_ring

end LibAccAtoB

#print axioms LibAccAtoB.mono_a
#print axioms LibAccAtoB.arith_v
#print axioms LibAccAtoB.arith_b
#print axioms LibAccAtoB.arith_c
#print axioms LibAccAtoB.arith_f
#print axioms LibAccAtoB.deg_conv
#print axioms LibAccAtoB.a_to_b
