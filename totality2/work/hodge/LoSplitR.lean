/-
  hodge/LoSplitR.lean — HODGE goal HC-T1c-e5 (the lower case in one form): hodge/LoSplit.lo_split with the point
  written as P(r) = [(fn(r) d1, -fn(r) d2), (fd(r), 0)] for a unit direction d and a parameter 0 <= r <= 1/c,
  c = |d1| + |d2| (with c * (1/c) = 1), the form that hodge/LoLink.lo_onto_n turns into a lower face point:
    |u|^2 = 0     r = 0 (hodge/LoRForm.lo_r0, d = (1, 0))
    c^2 <= |u|^2  r = 1/c (hodge/LoRForm.lo_rclamp)
    otherwise     r = upper end of the bisection started on [0, 1/c] (hodge/BisIn.bis_in, bis_ord)
    c_inv       c >= 1 gives c * (1/c) = 1
    go_endR     hodge/LoSplit.go_end with the parameter and its range
    lo_splitR   the statement
  Lean 4 core plus hodge/LoSplit, hodge/LoRForm, hodge/BisIn. Proofs by hand.
-/
import hodge.LoSplit
import hodge.LoRForm
import hodge.BisIn

namespace LoSplitR
open Open.HodgeF LibRat Open.RQ P1OctBox Bisect QBle OctBis OctBisSq LoMod LoWedge AngleW AngleWedge AngApprox
  LoAngle LoPNorm LoSplit

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one
local notation "T32" => M T2 (M T2 (M T2 (M T2 T2)))

theorem c_inv (c : Q) (hc1 : ratPos.nn (A c (N ratR.one))) : M c (invQ c) = ratR.one := by
  have c0 : c ≠ zeroQ := by
    intro h0
    have h2 : ratPos.nn (A ratR.zero (N ratR.one)) := by
      have h3 := hc1
      rw [h0] at h3
      exact h3
    have e : A ratR.zero (N ratR.one) = N ratR.one := by lib_ring
    rw [e] at h2
    exact OneLe.one_ne_zero (rat_antisymm _ P1OctBox.one_nn h2)
  exact mul_invQ c c0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The sub-case |u|² ≤ c² with the starting bracket [0, 1/c]. -/
theorem go_endR (z0 z1 b u d : GQ) (c e : Q) (k : Nat) (hc : ratPos.nn c) (hc1 : ratPos.nn (A c (N ratR.one)))
    (hc2 : ratPos.nn (A T2 (N (M c c))))
    (hU0 : bleQ (A (M u.1 u.1) (M u.2 u.2)) ratR.zero = false)
    (hUc : ratPos.nn (A (M c c) (N (A (M u.1 u.1) (M u.2 u.2)))))
    (hz : ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
      (N (M (M (M T2 T2) (M T2 T2)) (A (gnorm2 (gsub z0 (gmul b u))) (gnorm2 (gsub z1 b)))))))
    (hE : ratPos.nn (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))))
    (hP1 : ratPos.nn (A (pw k) (N ratR.one)))
    (hk : ratPos.nn (A (M (pw k) (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))))
      (N (A (M (M T2 T2) (M (M T2 (M T2 T2)) (M (gnorm2 b)
        (A (M T32 ratR.one) (M T32 (A (M u.1 u.1) (M u.2 u.2)))))))
        (M (M T2 (M T2 T2)) (M (gnorm2 b) (M (M T2 (M T2 T2)) (A (M u.1 u.1) (M u.2 u.2)))))))))
    (hB : ratPos.nn (M (M T2 (M T2 T2)) (M (gnorm2 b) (M (M T2 (M T2 T2)) (A (M u.1 u.1) (M u.2 u.2))))))
    (hb : ratPos.nn (gnorm2 b))
    (hd : nd d = ratR.one) (hρ : ratPos.nn (rho u d))
    (hι : ratPos.nn (A (M (LibRing.castN ratR 4) (A (M u.1 u.1) (M u.2 u.2)))
      (N (M (M (pw k) (pw k)) (M (iota u d) (iota u d)))))) :
    ∃ r : Q, ratPos.nn r ∧ ratPos.nn (A (invQ c) (N r)) ∧
      AngleLeN [z0, z1] [(M (fn c r) d.1, N (M (fn c r) d.2)), (fd c r, ratR.zero)] e := by
  have c0 : c ≠ zeroQ := by
    intro h0
    have h2 : ratPos.nn (A ratR.zero (N ratR.one)) := by
      have h3 := hc1
      rw [h0] at h3
      exact h3
    have e : A ratR.zero (N ratR.one) = N ratR.one := by lib_ring
    rw [e] at h2
    exact OneLe.one_ne_zero (rat_antisymm _ P1OctBox.one_nn h2)
  have hci : M c (invQ c) = ratR.one := mul_invQ c c0
  have hi : ratPos.nn (invQ c) := LoDir2.nn_inv c hc
  have h0 : tst2 c (A (M u.1 u.1) (M u.2 u.2)) ratR.zero = false := by
    have e1 : M (A (M u.1 u.1) (M u.2 u.2)) (M (fd c ratR.zero) (fd c ratR.zero)) = A (M u.1 u.1) (M u.2 u.2) := by
      unfold fd
      lib_ring
    have e2 : M (fn c ratR.zero) (fn c ratR.zero) = ratR.zero := by
      unfold fn
      lib_ring
    show bleQ (M (A (M u.1 u.1) (M u.2 u.2)) (M (fd c ratR.zero) (fd c ratR.zero)))
      (M (fn c ratR.zero) (fn c ratR.zero)) = false
    rw [e1, e2]
    exact hU0
  have h1 := LoEnd.tst_end c (invQ c) (A (M u.1 u.1) (M u.2 u.2)) hi hci hUc
  have eh0 := LoEnd.end_ok c (invQ c) hc1 hi hci
  have hw0 : ratPos.nn (wid (ratR.zero, invQ c)) := by
    have e : A (invQ c) (N ratR.zero) = invQ c := by lib_ring
    show ratPos.nn (A (invQ c) (N ratR.zero))
    rw [e]
    exact hi
  have hw1 : ratPos.nn (A ratR.one (N (wid (ratR.zero, invQ c)))) := by
    have ew : A (M c (invQ c)) (N (A (invQ c) (N ratR.zero))) = M (invQ c) (A c (N ratR.one)) := by lib_ring
    show ratPos.nn (A ratR.one (N (A (invQ c) (N ratR.zero))))
    rw [← hci, ew]
    exact ratPos.nn_mul _ _ hi hc1
  have t2 : ratPos.nn T2 := ratPos.nn_add _ _ P1OctBox.one_nn P1OctBox.one_nn
  have hk' : ratPos.nn (A (M (pw k) (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))))
      (N (M (M T2 T2) (M (M T2 (M T2 T2)) (M (gnorm2 b)
        (A (M T32 (wid (ratR.zero, invQ c))) (M T32 (A (M u.1 u.1) (M u.2 u.2))))))))) := by
    have hg : ratPos.nn (M (M T2 T2) (M (M T2 (M T2 T2)) (M (gnorm2 b) (M T32 (A ratR.one (N (wid (ratR.zero, invQ c)))))))) :=
      ratPos.nn_mul _ _ (ratPos.nn_mul _ _ t2 t2) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ t2 t2))
        (ratPos.nn_mul _ _ hb (ratPos.nn_mul _ _
          (ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ t2 t2)))) hw1)))
    revert hk hB hg
    generalize wid (ratR.zero, invQ c) = w
    generalize M (pw k) (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))) = PE
    generalize gnorm2 b = B
    generalize A (M u.1 u.1) (M u.2 u.2) = U
    intro hk hB hg
    have e : A PE (N (M (M T2 T2) (M (M T2 (M T2 T2)) (M B (A (M T32 w) (M T32 U))))))
        = A (A (A PE (N (A (M (M T2 T2) (M (M T2 (M T2 T2)) (M B (A (M T32 ratR.one) (M T32 U)))))
            (M (M T2 (M T2 T2)) (M B (M (M T2 (M T2 T2)) U)))))) (M (M T2 (M T2 T2)) (M B (M (M T2 (M T2 T2)) U))))
          (M (M T2 T2) (M (M T2 (M T2 T2)) (M B (M T32 (A ratR.one (N w)))))) := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ hk hB) hg
  have hin := BisIn.bis_in (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k (ratR.zero, invQ c) hw0
  have hord := BisIn.bis_ord (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k (ratR.zero, invQ c) hw0
  refine ⟨(bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k (ratR.zero, invQ c)).2, ?_, hin.2,
    lo_go_at z0 z1 b u d c e (ratR.zero, invQ c) k hc hc2 ratPos.nn_zero hw0 eh0 h0 h1 hz hE hP1 hk' hd hρ hι⟩
  have e0 : (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k (ratR.zero, invQ c)).2
      = A (A (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k (ratR.zero, invQ c)).2
          (N (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k (ratR.zero, invQ c)).1))
        (A (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k (ratR.zero, invQ c)).1 (N ratR.zero)) := by
    generalize bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k (ratR.zero, invQ c) = iv
    lib_ring
  rw [e0]
  exact ratPos.nn_add _ _ hord hin.1

set_option maxRecDepth 20000 in
/-- **The lower case: some lower-chart point is within the angle bound.** -/
theorem lo_splitR (z0 z1 b u : GQ) (e : Q) (hL : ratPos.nn (A (A (absQ u.1) (absQ u.2)) (N (nd u))))
    (hz : ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
      (N (M (M (M T2 T2) (M T2 T2)) (A (gnorm2 (gsub z0 (gmul b u))) (gnorm2 (gsub z1 b)))))))
    (hE : ratPos.nn (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))))
    (hE0 : M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) ≠ zeroQ) :
    ∃ (d : GQ) (r : Q), nd d = ratR.one ∧ ratPos.nn r ∧ ratPos.nn (A (invQ (A (absQ d.1) (absQ d.2))) (N r)) ∧
      M (A (absQ d.1) (absQ d.2)) (invQ (A (absQ d.1) (absQ d.2))) = ratR.one ∧
      AngleLeN [z0, z1] [(M (fn (A (absQ d.1) (absQ d.2)) r) d.1, N (M (fn (A (absQ d.1) (absQ d.2)) r) d.2)),
        (fd (A (absQ d.1) (absQ d.2)) r, ratR.zero)] e := by
  have hU : ratPos.nn (A (M u.1 u.1) (M u.2 u.2)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have hb : ratPos.nn (gnorm2 b) := ratPos.nn_add _ _ (ratPos.nn_sq b.1) (ratPos.nn_sq b.2)
  have t2 : ratPos.nn T2 := ratPos.nn_add _ _ P1OctBox.one_nn P1OctBox.one_nn
  have t8 : ratPos.nn (M T2 (M T2 T2)) := ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ t2 t2)
  have t32 : ratPos.nn T32 :=
    ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ t2 (ratPos.nn_mul _ _ t2 t2)))
  cases BleOf.ble_cases (A (M u.1 u.1) (M u.2 u.2)) ratR.zero with
  | inl h =>
    have hn : ratPos.nn (N (A (M u.1 u.1) (M u.2 u.2))) := by
      have e1 : A ratR.zero (N (A (M u.1 u.1) (M u.2 u.2))) = N (A (M u.1 u.1) (M u.2 u.2)) := by lib_ring
      rw [← e1]
      exact h.2
    have hU0 := rat_antisymm _ hU hn
    have hd1 : nd (ratR.one, ratR.zero) = ratR.one := by
      show A (M ratR.one ratR.one) (M ratR.zero ratR.zero) = ratR.one
      lib_ring
    have hci1 : M (A (absQ (ratR.one, ratR.zero).1) (absQ (ratR.one, ratR.zero).2))
        (invQ (A (absQ (ratR.one, ratR.zero).1) (absQ (ratR.one, ratR.zero).2))) = ratR.one := rfl
    have hi1 : ratPos.nn (A (invQ (A (absQ (ratR.one, ratR.zero).1) (absQ (ratR.one, ratR.zero).2))) (N ratR.zero)) :=
      ⟨1, rfl⟩
    exact ⟨(ratR.one, ratR.zero), ratR.zero, hd1, ratPos.nn_zero, hi1, hci1,
      LoRForm.lo_r0 z0 z1 _ _ e (LoZero.lo_zero z0 z1 b u (ratR.one, ratR.zero) e hz hE hU0)⟩
  | inr h =>
    have hBg : ratPos.nn (M (M T2 T2) (M (M T2 (M T2 T2)) (M (gnorm2 b)
        (A (M T32 ratR.one) (M T32 (A (M u.1 u.1) (M u.2 u.2))))))) :=
      ratPos.nn_mul _ _ (ratPos.nn_mul _ _ t2 t2) (ratPos.nn_mul _ _ t8 (ratPos.nn_mul _ _ hb
        (ratPos.nn_add _ _ (ratPos.nn_mul _ _ t32 P1OctBox.one_nn) (ratPos.nn_mul _ _ t32 hU))))
    have hBc : ratPos.nn (M (M T2 (M T2 T2)) (M (gnorm2 b) (M (M T2 (M T2 T2)) (A (M u.1 u.1) (M u.2 u.2))))) :=
      ratPos.nn_mul _ _ t8 (ratPos.nn_mul _ _ hb (ratPos.nn_mul _ _ t8 hU))
    obtain ⟨k, hP1, hk⟩ := LoPick.lo_pick (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
      (A (M (M T2 T2) (M (M T2 (M T2 T2)) (M (gnorm2 b) (A (M T32 ratR.one) (M T32 (A (M u.1 u.1) (M u.2 u.2)))))))
        (M (M T2 (M T2 T2)) (M (gnorm2 b) (M (M T2 (M T2 T2)) (A (M u.1 u.1) (M u.2 u.2))))))
      hE hE0
    obtain ⟨d, hd, hρ, hι⟩ := LoDir6.lo_dir u k
    have hc := LoCst.c_nn d
    have hcge := LoCst.c_ge d hd
    have hc2 := LoCst.c_le2 d hd
    have hc1 := OneLe.one_le _ hc hcge
    have hci := c_inv _ hc1
    have hi := LoDir2.nn_inv _ hc
    have hPn : ratPos.nn (pw k) := by
      have e1 : pw k = A (A (pw k) (N ratR.one)) ratR.one := by
        generalize pw k = P
        lib_ring
      rw [e1]
      exact ratPos.nn_add _ _ hP1 P1OctBox.one_nn
    cases BleOf.ble_cases (M (A (absQ d.1) (absQ d.2)) (A (absQ d.1) (absQ d.2))) (A (M u.1 u.1) (M u.2 u.2)) with
    | inl hcU =>
      have hι' : ratPos.nn (A (M (M T2 T2) (nd u)) (N (M (M (pw k) (pw k)) (M (iota u d) (iota u d))))) := by
        have e4 : LibRing.castN ratR 4 = M T2 T2 := by
          show A ratR.one (A ratR.one (A ratR.one (A ratR.one ratR.zero))) = M T2 T2
          lib_ring
        have h' : ratPos.nn (A (M (LibRing.castN ratR 4) (nd u)) (N (M (M (pw k) (pw k)) (M (iota u d) (iota u d))))) :=
          hι
        rw [e4] at h'
        exact h'
      have eg : gnorm2 (ratR.one, ratR.zero) = ratR.one := by
        show A (M ratR.one ratR.one) (M ratR.zero ratR.zero) = ratR.one
        lib_ring
      have hg : ratPos.nn (gnorm2 (M (A (absQ d.1) (absQ d.2)) d.1, N (M (A (absQ d.1) (absQ d.2)) d.2))) :=
        ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
      have hPE := ratPos.nn_mul _ _ hPn hE
      have hk' : ratPos.nn (A (M (pw k) (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))
          (A (A ratR.zero (gnorm2 (M (A (absQ d.1) (absQ d.2)) d.1, N (M (A (absQ d.1) (absQ d.2)) d.2))))
            (gnorm2 (ratR.one, ratR.zero))))))
          (N (M (M T2 (M T2 T2)) (M (gnorm2 b) (M (M T2 (M T2 T2)) (nd u)))))) := by
        have en : nd u = A (M u.1 u.1) (M u.2 u.2) := rfl
        rw [eg, en]
        revert hk hBg hg hPE
        generalize gnorm2 (M (A (absQ d.1) (absQ d.2)) d.1, N (M (A (absQ d.1) (absQ d.2)) d.2)) = G
        generalize A (A ratR.zero (gnorm2 z0)) (gnorm2 z1) = Z
        generalize M (M T2 T2) (M (M T2 (M T2 T2)) (M (gnorm2 b) (A (M T32 ratR.one) (M T32 (A (M u.1 u.1) (M u.2 u.2))))))
          = Bg
        generalize M (M T2 (M T2 T2)) (M (gnorm2 b) (M (M T2 (M T2 T2)) (A (M u.1 u.1) (M u.2 u.2)))) = Bc
        generalize pw k = P
        intro hk hBg hg hPE
        have e : A (M P (M (M e e) (M Z (A (A ratR.zero G) ratR.one)))) (N Bc)
            = A (A (A (M P (M (M e e) Z)) (N (A Bg Bc))) Bg) (M (M P (M (M e e) Z)) G) := by lib_ring
        rw [e]
        exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (by assumption) (by assumption))
          (ratPos.nn_mul _ _ (by assumption) (by assumption))
      have hs : ratPos.nn (A (invQ (A (absQ d.1) (absQ d.2))) (N (invQ (A (absQ d.1) (absQ d.2))))) := by
        have e5 : A (invQ (A (absQ d.1) (absQ d.2))) (N (invQ (A (absQ d.1) (absQ d.2)))) = ratR.zero := by
          generalize invQ (A (absQ d.1) (absQ d.2)) = x
          lib_ring
        rw [e5]
        exact ratPos.nn_zero
      exact ⟨d, invQ (A (absQ d.1) (absQ d.2)), hd, hi, hs, hci,
        LoRForm.lo_rclamp z0 z1 d _ _ e hci (LoClampHit.clamp_hit z0 z1 b u d e (pw k) hd hρ hL hcU.2 hP1 hι' hz hk')⟩
    | inr hUc =>
      obtain ⟨r, hr, hri, hst⟩ := go_endR z0 z1 b u d (A (absQ d.1) (absQ d.2)) e k hc hc1 hc2 h.1 hUc.2 hz hE hP1 hk
        hBc hb hd hρ hι
      exact ⟨d, r, hd, hr, hri, hci, hst⟩

end LoSplitR

#print axioms LoSplitR.c_inv
#print axioms LoSplitR.go_endR
#print axioms LoSplitR.lo_splitR
