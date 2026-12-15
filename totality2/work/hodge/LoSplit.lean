/-
  hodge/LoSplit.lean — HODGE goal HC-T1c-e5 (the lower case, all sub-cases): for u in the lower region
  (|u₁| + |u₂| ≥ |u|²) and z close to g = (b·u, b) with E = e²|z|² > 0, some lower-chart point
  [(s·d₁, −s·d₂), (t, 0)] satisfies AngleLeN z p e. The depth k is picked once (hodge/LoPick) with a constant that
  serves every sub-case, then the direction d (hodge/LoDir6), then c = |d₁| + |d₂|:
    |u|² = 0          hodge/LoZero (s = 0, t = 1)
    c² ≤ |u|²         hodge/LoClampHit.clamp_hit (s = c, t = 1)
    |u|² ≤ c²         the starting bracket [0, 1/c] (hodge/LoEnd, c ≥ 1 by hodge/OneLe), bisection and
                      hodge/LoAngle as in hodge/LoGo (s = fn, t = fd at the upper end).
    lo_go_at    the body of hodge/LoGo.lo_go with the depth k given
    go_end      the third sub-case for any c with 1 ≤ c, c² ≤ 2, |u|² ≤ c², |u|² > 0
    lo_split    the statement
  Lean 4 core plus hodge/LoGo, hodge/LoClampHit, hodge/LoZero, hodge/LoEnd, hodge/LoCst, hodge/OneLe.
  Proofs by hand.
-/
import hodge.LoGo
import hodge.LoClampHit
import hodge.LoZero
import hodge.LoEnd
import hodge.LoCst
import hodge.OneLe

namespace LoSplit
open Open.HodgeF LibRat Open.RQ P1OctBox Bisect QBle OctBis OctBisSq LoMod LoWedge AngleW AngleWedge AngApprox
  LoAngle LoPNorm

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one
local notation "T32" => M T2 (M T2 (M T2 (M T2 T2)))

/-- The body of hodge/LoGo.lo_go with the depth k and the direction d given. -/
theorem lo_go_at (z0 z1 b u d : GQ) (c e : Q) (iv : Q × Q) (k : Nat) (hc : ratPos.nn c)
    (hc2 : ratPos.nn (A T2 (N (M c c))))
    (hiv : ratPos.nn iv.1) (hw0 : ratPos.nn (wid iv)) (eh0 : EndOk c iv.2)
    (h0 : tst2 c (A (M u.1 u.1) (M u.2 u.2)) iv.1 = false) (h1 : tst2 c (A (M u.1 u.1) (M u.2 u.2)) iv.2 = true)
    (hz : ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
      (N (M (M (M T2 T2) (M T2 T2)) (A (gnorm2 (gsub z0 (gmul b u))) (gnorm2 (gsub z1 b)))))))
    (hE : ratPos.nn (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))))
    (hP1 : ratPos.nn (A (pw k) (N ratR.one)))
    (hk : ratPos.nn (A (M (pw k) (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))))
      (N (M (M T2 T2) (M (M T2 (M T2 T2)) (M (gnorm2 b)
        (A (M T32 (wid iv)) (M T32 (A (M u.1 u.1) (M u.2 u.2))))))))))
    (hd : nd d = ratR.one) (hρ : ratPos.nn (rho u d))
    (hι : ratPos.nn (A (M (LibRing.castN ratR 4) (A (M u.1 u.1) (M u.2 u.2)))
      (N (M (M (pw k) (pw k)) (M (iota u d) (iota u d)))))) :
    AngleLeN [z0, z1]
      [(M (fn c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2) d.1,
        N (M (fn c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2) d.2)),
       (fd c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2, ratR.zero)] e := by
  have hX := LoFill.lo_fill u d c iv k hc hc2 hiv hw0 eh0 h0 h1 hd hρ hι
  have hp := p_norm c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2 d hc2
  refine lo_angle z0 z1 b u d (fd c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2)
    (fn c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2) e (pw k)
    (A (M T32 (wid iv)) (M T32 (A (M u.1 u.1) (M u.2 u.2))))
    hz hP1 hX ?_
  have hPn : ratPos.nn (pw k) := by
    have e1 : pw k = A (A (pw k) (N ratR.one)) ratR.one := by
      generalize pw k = P
      lib_ring
    rw [e1]
    exact ratPos.nn_add _ _ hP1 P1OctBox.one_nn
  have hrest := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hPn hE) hp
  apply half_nn
  apply half_nn
  generalize A (M T32 (wid iv)) (M T32 (A (M u.1 u.1) (M u.2 u.2))) = K at hk ⊢
  generalize A (A ratR.zero (gnorm2 (M (fn c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2) d.1,
      N (M (fn c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2) d.2))))
      (gnorm2 (fd c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2, ratR.zero)) = W at hrest ⊢
  generalize pw k = P at hk hrest ⊢
  generalize A (A ratR.zero (gnorm2 z0)) (gnorm2 z1) = Z at hk hrest ⊢
  generalize gnorm2 b = B at hk ⊢
  have e2 : M T2 (M T2 (A (M P (M (M e e) (M Z W))) (N (M (M T2 (M T2 T2)) (M B K)))))
      = A (A (M P (M (M e e) Z)) (N (M (M T2 T2) (M (M T2 (M T2 T2)) (M B K)))))
        (M (M P (M (M e e) Z)) (A (M (M T2 T2) W) (N ratR.one))) := by lib_ring
  rw [e2]
  exact ratPos.nn_add _ _ hk hrest

set_option maxRecDepth 20000 in
/-- The left end 0 of the starting bracket fails the test when |u|² > 0. -/
theorem go_h0 (u : GQ) (c : Q) (hU0 : bleQ (A (M u.1 u.1) (M u.2 u.2)) ratR.zero = false) :
    tst2 c (A (M u.1 u.1) (M u.2 u.2)) ratR.zero = false := by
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


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- The sub-case |u|² ≤ c² with the starting bracket [0, 1/c]. -/
theorem go_end (z0 z1 b u d : GQ) (c e : Q) (k : Nat) (hc : ratPos.nn c) (hc1 : ratPos.nn (A c (N ratR.one)))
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
    ∃ s t : Q, AngleLeN [z0, z1] [(M s d.1, N (M s d.2)), (t, ratR.zero)] e := by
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
  have h0 := go_h0 u c hU0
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
  exact ⟨_, _, lo_go_at z0 z1 b u d c e (ratR.zero, invQ c) k hc hc2 ratPos.nn_zero hw0 eh0 h0 h1 hz hE hP1 hk'
    hd hρ hι⟩

set_option maxRecDepth 20000 in
/-- **The lower case: some lower-chart point is within the angle bound.** -/
theorem lo_split (z0 z1 b u : GQ) (e : Q) (hL : ratPos.nn (A (A (absQ u.1) (absQ u.2)) (N (nd u))))
    (hz : ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
      (N (M (M (M T2 T2) (M T2 T2)) (A (gnorm2 (gsub z0 (gmul b u))) (gnorm2 (gsub z1 b)))))))
    (hE : ratPos.nn (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))))
    (hE0 : M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) ≠ zeroQ) :
    ∃ (d : GQ) (s t : Q), AngleLeN [z0, z1] [(M s d.1, N (M s d.2)), (t, ratR.zero)] e := by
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
    exact ⟨(ratR.one, ratR.zero), ratR.zero, ratR.one,
      LoZero.lo_zero z0 z1 b u (ratR.one, ratR.zero) e hz hE hU0⟩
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
        exact ratPos.nn_add _ _ (ratPos.nn_add _ _ hBg hk) (ratPos.nn_mul _ _ hPE hg)
      exact ⟨d, _, _, LoClampHit.clamp_hit z0 z1 b u d e (pw k) hd hρ hL hcU.2 hP1 hι' hz hk'⟩
    | inr hUc =>
      obtain ⟨s, t, hst⟩ := go_end z0 z1 b u d (A (absQ d.1) (absQ d.2)) e k hc hc1 hc2 h.1 hUc.2 hz hE hP1 hk
        hBc hb hd hρ hι
      exact ⟨d, s, t, hst⟩

end LoSplit

#print axioms LoSplit.lo_go_at
#print axioms LoSplit.go_h0
#print axioms LoSplit.go_end
#print axioms LoSplit.lo_split
