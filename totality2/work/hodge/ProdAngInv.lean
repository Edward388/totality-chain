/-
  hodge/ProdAngInv.lean — HODGE goal HC-T1d-2c-8b (the injective clause of the product triangulation, both factors):
  for values of the product simplex maps, an angle e between the Segre points prodSig c t and prodSig c' t' gives the
  angle e between the first factors and between the second factors (prod_ang_inv). The factor of the other side,
  |q|^2 |s|^2, stays away from 0: every octahedral value has a coordinate bounded away from 0
  (hodge/ProdMap.pt_ok), so the sum of the two squared moduli is at least e^2 > 0 (lb2), and the product of two such
  sums is at least (e1 e2)^2 (prod_ne). The second factor uses the mirror identity of hodge/SegAngInv
  (seg_angN_inv2: |p|^2|r|^2 (e^2 |q|^2|s|^2 - 2 v) = (e^2 |P|^2|R|^2 - wedge4) + 2 (c^2 + d^2) u).
    andL, andR, okP_mem      the check of a product simplex
    S2, s2_nn, lb2, prod_ne  the factor norms
    seg_angN_inv2, seg_ang_inv2   the second factor
    prod_ang_inv             the statement
  Lean 4 core plus hodge/ProdOntoC, hodge/SegAngInv. Proofs by hand.
-/
import hodge.ProdOntoC
import hodge.SegAngInv
import lib.CauchySeq

namespace ProdAngInv
open Open.HodgeF LibRat Open.RQ LibRing P1Oct P1OctMap ProdOct ProdMap SegreP SegAngle SegAngInv

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem andL {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem andR {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

/-- Every simplex of the product complex passes the check. -/
theorem okP_mem (c : Simp) (hc : c ∈ prodK) : okP c = true :=
  match mem_fm F hc with
  | ⟨y, hy, hx⟩ => mem_of_all okP (chunkP y hy) hx

/-- The sum of the two squared moduli at index n. -/
def S2 (z0 z1 : CR) (n : Nat) : Q := A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))

theorem s2_nn (z0 z1 : CR) (n : Nat) : ratPos.nn (S2 z0 z1 n) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ ratPos.nn_zero (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
    (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))

/-- **A pair with a coordinate bounded away from 0 has its squared norm bounded below.** -/
theorem lb2 (z0 z1 : CR) (h : ∃ c, c ∈ [z0, z1] ∧ NeZeroC c) :
    ∃ ε, PosQ ε ∧ ∃ N0, ∀ n, N0 ≤ n → ratPos.nn (A (S2 z0 z1 n) (N (M ε ε))) := by
  obtain ⟨c, hc, ε, pε, N0, hN⟩ := h
  refine ⟨ε, pε, N0, fun n hn => ?_⟩
  have k : ratPos.nn (A (gnorm2 (c n)) (N (M ε ε))) := QLe.nn_sub_of_le (hN n hn)
  have g0 : ratPos.nn (gnorm2 (z0 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have g1 : ratPos.nn (gnorm2 (z1 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  cases hc with
  | head =>
    show ratPos.nn (A (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))) (N (M ε ε)))
    revert k g1
    generalize gnorm2 (z0 n) = a
    generalize gnorm2 (z1 n) = b
    intro k g1
    exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ k g1)
  | tail _ h2 =>
    cases h2 with
    | head =>
      show ratPos.nn (A (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))) (N (M ε ε)))
      revert k g0
      generalize gnorm2 (z1 n) = a
      generalize gnorm2 (z0 n) = b
      intro k g0
      exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ k g0)
    | tail _ h3 => cases h3

/-- **The product of the factor norms is not 0 from some index on.** -/
theorem prod_ne (z0 z1 w0 w1 : CR) (h1 : ∃ c, c ∈ [z0, z1] ∧ NeZeroC c) (h2 : ∃ c, c ∈ [w0, w1] ∧ NeZeroC c) :
    ∃ N0, ∀ n, N0 ≤ n → M (S2 z0 z1 n) (S2 w0 w1 n) ≠ zeroQ := by
  obtain ⟨ε1, p1, N1, k1⟩ := lb2 z0 z1 h1
  obtain ⟨ε2, p2, N2, k2⟩ := lb2 w0 w1 h2
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have a := k1 n (LibCauchy.le_l hn)
  have b := k2 n (LibCauchy.le_r hn)
  have y := s2_nn w0 w1 n
  have e1n : ratPos.nn (M ε1 ε1) := ratPos.nn_sq ε1
  apply ProdOntoC.ne_lb _ (M ε1 ε2) (UpPick.pos_mul2 _ _ p1 p2)
  apply QLe.le_of_nn_sub
  revert a b y
  generalize S2 z0 z1 n = X
  generalize S2 w0 w1 n = Y
  intro a b y
  exact PpLip.nn_eq (show A (M X Y) (N (M (M ε1 ε2) (M ε1 ε2))) = A (M (A X (N (M ε1 ε1))) Y) (M (M ε1 ε1) (A Y (N (M ε2 ε2)))) by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ a y) (ratPos.nn_mul _ _ e1n b))

/-- **The Segre angle controls the second factor angle, at one index.** -/
theorem seg_angN_inv2 (p0 p1 q0 q1 r0 r1 s0 s1 : GQ) (e : Q)
    (hP : M (A (A ratR.zero (gnorm2 p0)) (gnorm2 p1)) (A (A ratR.zero (gnorm2 r0)) (gnorm2 r1)) ≠ zeroQ)
    (h : AngleLeN [gmul p0 q0, gmul p0 q1, gmul p1 q0, gmul p1 q1] [gmul r0 s0, gmul r0 s1, gmul r1 s0, gmul r1 s1] e) :
    AngleLeN [q0, q1] [s0, s1] e := by
  have k : ratPos.nn (A (M (M e e) (M (A (A (A (A ratR.zero (gnorm2 (gmul p0 q0))) (gnorm2 (gmul p0 q1))) (gnorm2 (gmul p1 q0))) (gnorm2 (gmul p1 q1))) (A (A (A (A ratR.zero (gnorm2 (gmul r0 s0))) (gnorm2 (gmul r0 s1))) (gnorm2 (gmul r1 s0))) (gnorm2 (gmul r1 s1))))) (N (A (A (A (A (A (A (A (A (A (A (A (A (A (A (A (A ratR.zero (gnorm2 (gsub (gmul (gmul p0 q0) (gmul r0 s0)) (gmul (gmul p0 q0) (gmul r0 s0))))) (gnorm2 (gsub (gmul (gmul p0 q0) (gmul r0 s1)) (gmul (gmul p0 q1) (gmul r0 s0))))) (gnorm2 (gsub (gmul (gmul p0 q0) (gmul r1 s0)) (gmul (gmul p1 q0) (gmul r0 s0))))) (gnorm2 (gsub (gmul (gmul p0 q0) (gmul r1 s1)) (gmul (gmul p1 q1) (gmul r0 s0))))) (gnorm2 (gsub (gmul (gmul p0 q1) (gmul r0 s0)) (gmul (gmul p0 q0) (gmul r0 s1))))) (gnorm2 (gsub (gmul (gmul p0 q1) (gmul r0 s1)) (gmul (gmul p0 q1) (gmul r0 s1))))) (gnorm2 (gsub (gmul (gmul p0 q1) (gmul r1 s0)) (gmul (gmul p1 q0) (gmul r0 s1))))) (gnorm2 (gsub (gmul (gmul p0 q1) (gmul r1 s1)) (gmul (gmul p1 q1) (gmul r0 s1))))) (gnorm2 (gsub (gmul (gmul p1 q0) (gmul r0 s0)) (gmul (gmul p0 q0) (gmul r1 s0))))) (gnorm2 (gsub (gmul (gmul p1 q0) (gmul r0 s1)) (gmul (gmul p0 q1) (gmul r1 s0))))) (gnorm2 (gsub (gmul (gmul p1 q0) (gmul r1 s0)) (gmul (gmul p1 q0) (gmul r1 s0))))) (gnorm2 (gsub (gmul (gmul p1 q0) (gmul r1 s1)) (gmul (gmul p1 q1) (gmul r1 s0))))) (gnorm2 (gsub (gmul (gmul p1 q1) (gmul r0 s0)) (gmul (gmul p0 q0) (gmul r1 s1))))) (gnorm2 (gsub (gmul (gmul p1 q1) (gmul r0 s1)) (gmul (gmul p0 q1) (gmul r1 s1))))) (gnorm2 (gsub (gmul (gmul p1 q1) (gmul r1 s0)) (gmul (gmul p1 q0) (gmul r1 s1))))) (gnorm2 (gsub (gmul (gmul p1 q1) (gmul r1 s1)) (gmul (gmul p1 q1) (gmul r1 s1))))))) := QLe.nn_sub_of_le h
  rw [lag4 (gmul p0 q0) (gmul p0 q1) (gmul p1 q0) (gmul p1 q1) (gmul r0 s0) (gmul r0 s1) (gmul r1 s0) (gmul r1 s1),
    dot4R p0 p1 q0 q1 r0 r1 s0 s1, dot4I p0 p1 q0 q1 r0 r1 s0 s1] at k
  have e5 : M (A (A (A (A ratR.zero (gnorm2 (gmul p0 q0))) (gnorm2 (gmul p0 q1))) (gnorm2 (gmul p1 q0))) (gnorm2 (gmul p1 q1))) (A (A (A (A ratR.zero (gnorm2 (gmul r0 s0))) (gnorm2 (gmul r0 s1))) (gnorm2 (gmul r1 s0))) (gnorm2 (gmul r1 s1))) = M (M (A (A ratR.zero (gnorm2 p0)) (gnorm2 p1)) (A (A ratR.zero (gnorm2 r0)) (gnorm2 r1))) (M (A (A ratR.zero (gnorm2 q0)) (gnorm2 q1)) (A (A ratR.zero (gnorm2 s0)) (gnorm2 s1))) := by
    rw [SegreP.gnorm2_mul p0 q0, SegreP.gnorm2_mul p0 q1, SegreP.gnorm2_mul p1 q0, SegreP.gnorm2_mul p1 q1,
      SegreP.gnorm2_mul r0 s0, SegreP.gnorm2_mul r0 s1, SegreP.gnorm2_mul r1 s0, SegreP.gnorm2_mul r1 s1]
    generalize gnorm2 p0 = a0
    generalize gnorm2 p1 = a1
    generalize gnorm2 q0 = b0
    generalize gnorm2 q1 = b1
    generalize gnorm2 r0 = c0
    generalize gnorm2 r1 = c1
    generalize gnorm2 s0 = d0
    generalize gnorm2 s1 = d1
    lib_ring
  rw [e5, lag2n p0 p1 r0 r1, lag2n q0 q1 s0 s1] at k
  apply QLe.le_of_nn_sub
  show ratPos.nn (A (M (M e e) (M (A (A ratR.zero (gnorm2 q0)) (gnorm2 q1)) (A (A ratR.zero (gnorm2 s0)) (gnorm2 s1)))) (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul q0 s0) (gmul q0 s0)))) (gnorm2 (gsub (gmul q0 s1) (gmul q1 s0)))) (gnorm2 (gsub (gmul q1 s0) (gmul q0 s1)))) (gnorm2 (gsub (gmul q1 s1) (gmul q1 s1))))))
  have gp : ratPos.nn (M (A (A ratR.zero (gnorm2 p0)) (gnorm2 p1)) (A (A ratR.zero (gnorm2 r0)) (gnorm2 r1))) :=
    ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ratPos.nn_zero (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
        (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ ratPos.nn_zero (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
        (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
  apply PicardSize.nn_cancel _ _ gp hP
  rw [lag2 q0 q1 s0 s1, lag2n q0 q1 s0 s1, lag2n p0 p1 r0 r1]
  have hu : ratPos.nn (gnorm2 (gsub (gmul p0 r1) (gmul p1 r0))) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  revert k hu
  generalize (A (dotR p0 r0) (dotR p1 r1)) = a
  generalize (A (dotI p0 r0) (dotI p1 r1)) = b
  generalize (A (dotR q0 s0) (dotR q1 s1)) = c
  generalize (A (dotI q0 s0) (dotI q1 s1)) = d
  generalize (gnorm2 (gsub (gmul p0 r1) (gmul p1 r0))) = u
  generalize (gnorm2 (gsub (gmul q0 s1) (gmul q1 s0))) = v
  intro k hu
  have t := ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_sq c) (ratPos.nn_sq d)) hu
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ k (ratPos.nn_add _ _ t t))

/-- **The Segre angle controls the second factor angle, in the limit.** -/
theorem seg_ang_inv2 (p0 p1 q0 q1 r0 r1 s0 s1 : CR) (e : Q)
    (hP : ∃ N0, ∀ n, N0 ≤ n → M (A (A ratR.zero (gnorm2 (p0 n))) (gnorm2 (p1 n)))
      (A (A ratR.zero (gnorm2 (r0 n))) (gnorm2 (r1 n))) ≠ zeroQ)
    (h : AngleLe (SegreP.segre p0 p1 q0 q1) (SegreP.segre r0 r1 s0 s1) e) : AngleLe [q0, q1] [s0, s1] e := fun η hη => by
  obtain ⟨N0, hp⟩ := hP
  obtain ⟨N1, k⟩ := h η hη
  refine ⟨N0 + N1, fun n hn => ?_⟩
  exact seg_angN_inv2 (p0 n) (p1 n) (q0 n) (q1 n) (r0 n) (r1 n) (s0 n) (s1 n) (addQ e η) (hp n (LibCauchy.le_l hn))
    (k n (LibCauchy.le_r hn))

/-- The nonzero coordinate of an octahedral value, in the two-entry form. -/
theorem nz_sig (s : Simp) (hs : okS s = true) (t : List Q) :
    ∃ c, c ∈ [hdC (sigMap s t), hdC (tlC (sigMap s t))] ∧ NeZeroC c := by
  have h := (pt_ok s hs t).2.2.1
  rw [ProdOntoC.sig_two s t] at h
  exact h

/-- **Close values of the product maps have close factors.** -/
theorem prod_ang_inv (c c' : Simp) (hc : c ∈ prodK) (hc' : c' ∈ prodK) (t t' : List Q) (e : Q)
    (h : AngleLe (prodSig c t) (prodSig c' t') e) :
    AngleLe (sigMap (c.map p1) t) (sigMap (c'.map p1) t') e ∧ AngleLe (sigMap (c.map p2) t) (sigMap (c'.map p2) t') e := by
  have k := okP_mem c hc
  have k' := okP_mem c' hc'
  have n1 := nz_sig _ (andL k) t
  have n2 := nz_sig _ (andR k) t
  have n1' := nz_sig _ (andL k') t'
  have n2' := nz_sig _ (andR k') t'
  obtain ⟨M2, hM2⟩ := prod_ne _ _ _ _ n2 n2'
  obtain ⟨M1, hM1⟩ := prod_ne _ _ _ _ n1 n1'
  have r1 := seg_ang_inv _ _ _ _ _ _ _ _ e ⟨M2, hM2⟩ h
  have r2 := seg_ang_inv2 _ _ _ _ _ _ _ _ e ⟨M1, hM1⟩ h
  rw [← ProdOntoC.sig_two (c.map p1) t, ← ProdOntoC.sig_two (c'.map p1) t'] at r1
  rw [← ProdOntoC.sig_two (c.map p2) t, ← ProdOntoC.sig_two (c'.map p2) t'] at r2
  exact ⟨r1, r2⟩

end ProdAngInv

#print axioms ProdAngInv.andL
#print axioms ProdAngInv.andR
#print axioms ProdAngInv.okP_mem
#print axioms ProdAngInv.S2
#print axioms ProdAngInv.s2_nn
#print axioms ProdAngInv.lb2
#print axioms ProdAngInv.prod_ne
#print axioms ProdAngInv.seg_angN_inv2
#print axioms ProdAngInv.seg_ang_inv2
#print axioms ProdAngInv.nz_sig
#print axioms ProdAngInv.prod_ang_inv
