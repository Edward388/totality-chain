/-
  hodge/OctOntoA.lean — HODGE goal HC-T1c-e5 (the onto clause for one point of P^1): for a Cauchy, nonzero
  pair z = (z0, z1) and e > 0, some simplex s of the octahedron and barycentric t give a point whose line makes
  an angle at most e with the line of z in the limit. The index N0 comes from hodge/UpPick.pick with e/2; the
  chart is decided exactly at the fixed point g = (a, b) = z(N0):
    |a|^2 = 0                        lower case with u = 0           (hodge/LoCaseS.lo_case_s)
    |a|^2 > 0, |b/a|_1 <= 1           upper case                     (hodge/LoDiam.diam4, hodge/UpCase.up_case)
    |a|^2 > 0, |b/a|_1 >= 1           lower case with u = a/b         (hodge/LoCond.lo_cond, hodge/LoCaseS.lo_case_s)
  and the lower bound E0 = e^2 eps^2 of e^2 |z(n)|^2 comes from hodge/UpPick.z_low.
    t2_ne, inv2_pos, half_ex   e = 2q with q > 0
    ble_ne                     QBle.bleQ x y = false  =>  x <> y
    up_H, lo_H1, lo_H2         the closeness hypotheses in the forms of up_case and lo_case_s
    zero_case                  the case a = 0
    onto_pair                  the statement
  Lean 4 core plus hodge/UpCase, hodge/UpPick, hodge/LoCaseS, hodge/LoCond, hodge/LoDiam, hodge/BleOf.
  Proofs by hand.
-/
import hodge.UpCase
import hodge.UpPick
import hodge.LoCaseS
import hodge.LoCond
import hodge.LoDiam
import hodge.BleOf

namespace OctOntoA
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox QAbs LoWedge

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

theorem t2_ne : T2 ≠ ratR.zero := by
  intro h
  have e : (A ratR.one ratR.one).num = ratR.zero.num := congrArg Q.num h
  have e1 : Int.ofNat 2 = Int.ofNat 0 := e
  exact Int.noConfusion e1 (fun h2 => Nat.noConfusion h2)

theorem inv2_pos : PosQ (invQ T2) := by
  have hn : ratPos.nn T2 := ratPos.nn_add _ _ one_nn one_nn
  apply pos_of _ (LoDir2.nn_inv _ hn)
  intro h
  have m := mul_invQ T2 t2_ne
  have m' : M T2 (invQ T2) = ratR.one := m
  rw [h] at m'
  have z : M T2 zeroQ = ratR.zero := by
    show M T2 ratR.zero = ratR.zero
    lib_ring
  rw [z] at m'
  exact OneLe.one_ne_zero m'.symm

/-- **e = 2q with q > 0.** -/
theorem half_ex (e : Q) (he : PosQ e) : ∃ q, PosQ q ∧ M T2 q = e := by
  refine ⟨M (invQ T2) e, UpPick.pos_mul2 _ _ inv2_pos he, ?_⟩
  have m : M T2 (invQ T2) = ratR.one := mul_invQ T2 t2_ne
  have r : M T2 (M (invQ T2) e) = M (M T2 (invQ T2)) e := by lib_ring
  rw [r, m]
  lib_ring

theorem ble_ne (x y : Q) (h : QBle.bleQ x y = false) : x ≠ y := by
  intro e
  rw [e, BleOf.ble_refl] at h
  exact Bool.noConfusion h

theorem up_H (q Z D : Q) (hZ : ratPos.nn Z) (h : ratPos.nn (A (M (M q q) Z) (N (M (A T2 T2) D)))) :
    ratPos.nn (A (M (M (M T2 q) (M T2 q)) Z) (N (M (A T2 T2) D))) := by
  have e : A (M (M (M T2 q) (M T2 q)) Z) (N (M (A T2 T2) D))
      = A (A (M (M q q) Z) (N (M (A T2 T2) D))) (M (A T2 ratR.one) (M (M q q) Z)) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ h
    (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ one_nn one_nn) one_nn) (ratPos.nn_mul _ _ (ratPos.nn_sq q) hZ))

theorem lo_H1 (q Z D : Q) (h : ratPos.nn (A (M (M q q) Z) (N (M (A T2 T2) D)))) :
    ratPos.nn (A (M (M (M T2 q) (M T2 q)) Z) (N (M (M (M T2 T2) (M T2 T2)) D))) := by
  have e : A (M (M (M T2 q) (M T2 q)) Z) (N (M (M (M T2 T2) (M T2 T2)) D))
      = M (M T2 T2) (A (M (M q q) Z) (N (M (A T2 T2) D))) := by lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_add _ _ one_nn one_nn) (ratPos.nn_add _ _ one_nn one_nn)) h

theorem lo_H2 (f Z ε : Q) (h : ratPos.nn (A Z (N (M ε ε)))) :
    ratPos.nn (A (M (M f f) Z) (N (M (M f f) (M ε ε)))) := by
  have e : A (M (M f f) Z) (N (M (M f f) (M ε ε))) = M (M f f) (A Z (N (M ε ε))) := by lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ (ratPos.nn_sq f) h

theorem z_nn (z0 z1 : GQ) : ratPos.nn (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ ⟨0, rfl⟩ (UpPick.g2nn z0)) (UpPick.g2nn z1)

theorem u0_bu (a b : GQ) (h1 : a.1 = ratR.zero) (h2 : a.2 = ratR.zero) : gmul b (ratR.zero, ratR.zero) = a := by
  apply AngleW.pext
  · show A (M b.1 ratR.zero) (N (M b.2 ratR.zero)) = a.1
    rw [h1]
    lib_ring
  · show A (M b.1 ratR.zero) (M b.2 ratR.zero) = a.2
    rw [h2]
    lib_ring

theorem u0_L : ratPos.nn (A (A (absQ (ratR.zero, ratR.zero).1) (absQ (ratR.zero, ratR.zero).2))
    (N (nd ((ratR.zero, ratR.zero) : GQ)))) := by
  have a0 : absQ ratR.zero = ratR.zero := rfl
  show ratPos.nn (A (A (absQ ratR.zero) (absQ ratR.zero)) (N (A (M ratR.zero ratR.zero) (M ratR.zero ratR.zero))))
  rw [a0]
  have e : A (A ratR.zero ratR.zero) (N (A (M ratR.zero ratR.zero) (M ratR.zero ratR.zero))) = ratR.zero := by lib_ring
  rw [e]
  exact ratPos.nn_zero

/-- **The onto clause for a nonzero Cauchy pair.** -/
theorem onto_pair (z0 z1 : CR) (h0 : CauchyC z0) (h1 : CauchyC z1) (hnz : NeZeroC z0 ∨ NeZeroC z1) (e : Q)
    (he : PosQ e) :
    ∃ s t, s ∈ octK ∧ InSimplex (octSig s).d t ∧ AngleLe [z0, z1] ((octSig s).map t) e := by
  obtain ⟨q, hq, hqe⟩ := half_ex e he
  rw [← hqe]
  have hq2 : ratPos.nn (M T2 q) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ one_nn one_nn) (TriangPt0.nn_of_pos q hq)
  obtain ⟨N0, HP⟩ := UpPick.pick z0 z1 h0 h1 hnz q hq
  obtain ⟨ε, hε, N2, HZ⟩ := UpPick.z_low z0 z1 hnz
  have hE0n : ratPos.nn (M (M (M T2 q) (M T2 q)) (M ε ε)) := ratPos.nn_mul _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have hE0 : M (M (M T2 q) (M T2 q)) (M ε ε) ≠ zeroQ := by
    have p2 : PosQ (M T2 q) := UpPick.pos_mul2 _ _ (pos_of _ (ratPos.nn_add _ _ one_nn one_nn) t2_ne) hq
    exact ne_of_pos _ (UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ p2 p2) (UpPick.pos_mul2 _ _ hε hε))
  have H2 : ∀ n, N0 + N2 ≤ n → ratPos.nn (A (M (M (M T2 q) (M T2 q)) (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))))
      (N (M (M (M T2 q) (M T2 q)) (M ε ε)))) :=
    fun n hn => lo_H2 _ _ ε (HZ n (Nat.le_trans (Nat.le_add_left N2 N0) hn))
  have HN : ∀ n, N0 + N2 ≤ n → N0 ≤ n := fun n hn => Nat.le_trans (Nat.le_add_right N0 N2) hn
  cases BleOf.ble_cases (gnorm2 (z0 N0)) zeroQ with
  | inl hc =>
    -- a = 0: lower case with u = 0
    have hz : gnorm2 (z0 N0) = ratR.zero := by
      apply rat_antisymm _ (UpPick.g2nn _)
      have e0 : N (gnorm2 (z0 N0)) = A ratR.zero (N (gnorm2 (z0 N0))) := by lib_ring
      rw [e0]
      exact hc.2
    have hz' : A (M (z0 N0).1 (z0 N0).1) (M (z0 N0).2 (z0 N0).2) = ratR.zero := hz
    have a1 := LoCond.sq_zero_of _ _ hz'
    have a2 := LoCond.sq_zero_of _ _ ((ratR.add_comm _ _).trans hz')
    have hbu := u0_bu (z0 N0) (z1 N0) a1 a2
    refine LoCaseS.lo_case_s (z1 N0) (ratR.zero, ratR.zero) (M T2 q) _ hq2 u0_L hE0n hE0 z0 z1 (N0 + N2) ?_ H2
    intro n hn
    rw [hbu]
    exact lo_H1 q _ _ (HP n (HN n hn))
  | inr hc =>
    have ha : gnorm2 (z0 N0) ≠ zeroQ := ble_ne _ _ hc.1
    cases BleOf.ble_cases (A (absQ (gmul (UpCase.ginv (z0 N0)) (z1 N0)).1) (absQ (gmul (UpCase.ginv (z0 N0)) (z1 N0)).2))
      ratR.one with
    | inl hw =>
      -- |b/a|_1 <= 1: upper case
      obtain ⟨d1, d2, d3, d4⟩ := LoDiam.diam4 (gmul (UpCase.ginv (z0 N0)) (z1 N0)) hw.2
      exact UpCase.up_case z0 z1 (z0 N0) (z1 N0) (M T2 q) hq2 ha N0
        (fun n hn => up_H q _ _ (z_nn _ _) (HP n hn)) d1 d2 d3 d4
    | inr hw =>
      -- |b/a|_1 >= 1: lower case with u = a/b
      have hwn := LoCond.w_ne _ hw.2
      obtain ⟨hbu, hL⟩ := LoCond.lo_cond (z0 N0) (z1 N0) ha hwn hw.2
      refine LoCaseS.lo_case_s (z1 N0) _ (M T2 q) _ hq2 hL hE0n hE0 z0 z1 (N0 + N2) ?_ H2
      intro n hn
      rw [hbu]
      exact lo_H1 q _ _ (HP n (HN n hn))

end OctOntoA

#print axioms OctOntoA.t2_ne
#print axioms OctOntoA.inv2_pos
#print axioms OctOntoA.half_ex
#print axioms OctOntoA.ble_ne
#print axioms OctOntoA.up_H
#print axioms OctOntoA.lo_H1
#print axioms OctOntoA.lo_H2
#print axioms OctOntoA.z_nn
#print axioms OctOntoA.u0_bu
#print axioms OctOntoA.u0_L
#print axioms OctOntoA.onto_pair
