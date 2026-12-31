/-
  hodge/ProdOntoD.lean — HODGE goal HC-T1d-2c-7c3 (the onto clause of the product triangulation, the charts
  z1, z2, z3 /= 0): the argument of hodge/ProdOntoC.onto_c0 for a general chart. For a scalar c bounded away from 0
  and two P^1 points p = (a : b), q = (a' : b') such that c z is close to the Segre point of p, q (hd), the point z
  makes angle at most 4 (e1 + e1) with a value of the product map (onto_gen). The charts:
      z1 /= 0:  p = (z1 : z3), q = (z0 : z1)        z2 /= 0:  p = (z0 : z2), q = (z2 : z3)
      z3 /= 0:  p = (z1 : z3), q = (z2 : z3)
  In each chart c z and the Segre point agree in two coordinates, agree up to the order of a product in a third,
  and differ by the quadric value z2 z1 - z0 z3 (up to order and sign) in the fourth.
    ptxB        a pair with a nonzero second entry is a point of P^1
    scale_c     the angle bound for c z gives the bound for z
    gn_comm0    |x y - y x|^2 = 0
    gn_q1, gn_q3  the quadric coordinate of the charts z1 and z3
    lb1, lb2, lb3 the lower bound for the scaled point in the charts
    onto_gen, onto_c1, onto_c2, onto_c3
  Lean 4 core plus hodge/ProdOntoC. Proofs by hand.
-/
import hodge.ProdOntoC

namespace ProdOntoD
open Open.HodgeF LibRat Open.RQ LibRing P1Oct P1OctMap StairC StairGrp StairWt ProdOct ProdMap SegreP ProdHit ProdOntoC

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **A pair with a nonzero Cauchy second entry is a point of P^1.** -/
theorem ptxB (a b : CR) (ha : CauchyC a) (hb : CauchyC b) (hn : NeZeroC b) : PtX 1 [] [a, b] :=
  ⟨rfl, (fun c hc => by
    cases hc with
    | head => exact ha
    | tail _ h =>
      cases h with
      | head => exact hb
      | tail _ h2 => cases h2),
   ⟨b, List.Mem.tail _ (List.Mem.head _), hn⟩, (fun f hf => by cases hf)⟩

/-- **The angle bound for c z gives the bound for z.** -/
theorem scale_c (c z0 z1 z2 z3 p0 p1 p2 p3 : CR) (E : Q) (N0 : Nat) (hc : ∀ n, N0 ≤ n → gnorm2 (c n) ≠ zeroQ)
    (h : AngleLe [pm c z0, pm c z1, pm c z2, pm c z3] [p0, p1, p2, p3] E) :
    AngleLe [z0, z1, z2, z3] [p0, p1, p2, p3] E := fun η hη => by
  obtain ⟨N2, h2⟩ := h η hη
  refine ⟨N0 + N2, fun n hn => ?_⟩
  exact AngScaleC4.ang_scale (c n) (z0 n) (z1 n) (z2 n) (z3 n) (p0 n) (p1 n) (p2 n) (p3 n) (addQ E η)
    (hc n (Nat.le_trans (Nat.le_add_right N0 N2) hn))
    (h2 n (Nat.le_trans (Nat.le_add_left N2 N0) hn))

/-- |x y - y x|^2 = 0. -/
theorem gn_comm0 (x y : GQ) : gnorm2 (gsub (gmul x y) (gmul y x)) = ratR.zero := by
  rw [ProdOntoC.gm_comm x y]
  exact ProdOntoC.gn_self _

/-- The quadric coordinate of the chart z1. -/
theorem gn_q1 (z0 z1 z2 z3 : GQ) : gnorm2 (gsub (gmul z1 z2) (gmul z3 z0)) = gnorm2 (gsub (gmul z2 z1) (gmul z0 z3)) := by
  rw [ProdOntoC.gm_comm z1 z2, ProdOntoC.gm_comm z3 z0]

/-- The quadric coordinate of the chart z3. -/
theorem gn_q3 (z0 z1 z2 z3 : GQ) : gnorm2 (gsub (gmul z3 z0) (gmul z1 z2)) = gnorm2 (gsub (gmul z2 z1) (gmul z0 z3)) := by
  rw [ProdOntoC.gm_comm z3 z0, ProdOntoC.gm_comm z1 z2]
  exact ProdOntoC.gn_swap _ _

theorem lb1 (a x0 x2 x3 e2 : Q) (ha : ratPos.nn (A a (N e2))) (he : ratPos.nn e2) (na : ratPos.nn a)
    (nx0 : ratPos.nn x0) (nx2 : ratPos.nn x2) (nx3 : ratPos.nn x3) :
    ratPos.nn (A (A (A (A (A ratR.zero (M a x0)) (M a a)) (M a x2)) (M a x3)) (N (M e2 e2))) :=
  PpLip.nn_eq (show A (A (A (A (A ratR.zero (M a x0)) (M a a)) (M a x2)) (M a x3)) (N (M e2 e2))
      = A (A (A (A (M (A a (N e2)) a) (M e2 (A a (N e2)))) (M a x0)) (M a x2)) (M a x3) by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ha na)
      (ratPos.nn_mul _ _ he ha)) (ratPos.nn_mul _ _ na nx0)) (ratPos.nn_mul _ _ na nx2)) (ratPos.nn_mul _ _ na nx3))

theorem lb2 (a x0 x1 x3 e2 : Q) (ha : ratPos.nn (A a (N e2))) (he : ratPos.nn e2) (na : ratPos.nn a)
    (nx0 : ratPos.nn x0) (nx1 : ratPos.nn x1) (nx3 : ratPos.nn x3) :
    ratPos.nn (A (A (A (A (A ratR.zero (M a x0)) (M a x1)) (M a a)) (M a x3)) (N (M e2 e2))) :=
  PpLip.nn_eq (show A (A (A (A (A ratR.zero (M a x0)) (M a x1)) (M a a)) (M a x3)) (N (M e2 e2))
      = A (A (A (A (M (A a (N e2)) a) (M e2 (A a (N e2)))) (M a x0)) (M a x1)) (M a x3) by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ha na)
      (ratPos.nn_mul _ _ he ha)) (ratPos.nn_mul _ _ na nx0)) (ratPos.nn_mul _ _ na nx1)) (ratPos.nn_mul _ _ na nx3))

theorem lb3 (a x0 x1 x2 e2 : Q) (ha : ratPos.nn (A a (N e2))) (he : ratPos.nn e2) (na : ratPos.nn a)
    (nx0 : ratPos.nn x0) (nx1 : ratPos.nn x1) (nx2 : ratPos.nn x2) :
    ratPos.nn (A (A (A (A (A ratR.zero (M a x0)) (M a x1)) (M a x2)) (M a a)) (N (M e2 e2))) :=
  PpLip.nn_eq (show A (A (A (A (A ratR.zero (M a x0)) (M a x1)) (M a x2)) (M a a)) (N (M e2 e2))
      = A (A (A (A (M (A a (N e2)) a) (M e2 (A a (N e2)))) (M a x0)) (M a x1)) (M a x2) by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ha na)
      (ratPos.nn_mul _ _ he ha)) (ratPos.nn_mul _ _ na nx0)) (ratPos.nn_mul _ _ na nx1)) (ratPos.nn_mul _ _ na nx2))

/-- **The onto clause for a general chart.** -/
theorem onto_gen (z0 z1 z2 z3 c a b a2 b2 : CR) (hP : PtX 1 [] [a, b]) (hQ : PtX 1 [] [a2, b2]) (K : Q) (hK : PosQ K)
    (N0 : Nat) (hc : ∀ n, N0 ≤ n → gnorm2 (c n) ≠ zeroQ)
    (hz : ∀ n, N0 ≤ n → ratPos.nn (A (A (A (A (A ratR.zero (gnorm2 (pm c z0 n))) (gnorm2 (pm c z1 n)))
      (gnorm2 (pm c z2 n))) (gnorm2 (pm c z3 n))) (N K)))
    (hd : ∀ δ, PosQ δ → ∃ Nd, ∀ n, Nd ≤ n → ratPos.nn (A δ (N (A (A (A (A ratR.zero
      (gnorm2 (gsub (pm c z0 n) (pm a a2 n)))) (gnorm2 (gsub (pm c z1 n) (pm a b2 n))))
      (gnorm2 (gsub (pm c z2 n) (pm b a2 n)))) (gnorm2 (gsub (pm c z3 n) (pm b b2 n)))))))
    (e1 : Q) (pe1 : PosQ e1) :
    ∃ (cc : Simp) (u : List Q), cc ∈ prodK ∧ allNN u ∧ ratPos.nn (A ratR.one (N (sumL u))) ∧
      AngleLe [z0, z1, z2, z3] (prodSig cc u) (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (addQ e1 e1)) := by
  obtain ⟨s1, t1, hs1, ht1, ha1⟩ := OctOntoP.oct_onto [a, b] hP e1 pe1
  obtain ⟨s2, t2, hs2, ht2, ha2⟩ := OctOntoP.oct_onto [a2, b2] hQ e1 pe1
  have hb1 : AngleLe [a, b] [hdC (sigMap s1 t1), hdC (tlC (sigMap s1 t1))] e1 := by
    rw [← sig_two s1 t1]
    exact ha1
  have hb2 : AngleLe [a2, b2] [hdC (sigMap s2 t2), hdC (tlC (sigMap s2 t2))] e1 := by
    rw [← sig_two s2 t2]
    exact ha2
  have ne1 : ratPos.nn e1 := CauchyBr.nn_of_posQ e1 pe1
  have hs := SegAngle.seg_angle a b a2 b2 _ _ _ _ e1 e1 ne1 ne1 hb1 hb2
  obtain ⟨cc, u, hcc, _, hnn, hsum, heq⟩ := ProdOntoB.prod_hit s1 s2 t1 t2 hs1 hs2 ht1 ht2
  refine ⟨cc, u, hcc, hnn, hsum, ?_⟩
  rw [heq]
  exact scale_c c z0 z1 z2 z3 _ _ _ _ _ N0 hc
    (AngNearSeq.ang_near_seq _ _ _ _ _ _ _ _ _ _ _ _ (addQ e1 e1) K (ratPos.nn_add _ _ ne1 ne1) hK N0 hz hd hs)

/-- **The onto clause in the chart z1 /= 0.** -/
theorem onto_c1 (z0 z1 z2 z3 : CR) (c0 : CauchyC z0) (c1 : CauchyC z1) (_c2 : CauchyC z2) (c3 : CauchyC z3) (ε : Q)
    (pε : PosQ ε) (N0 : Nat) (h0 : ∀ n, N0 ≤ n → leQ (mulQ ε ε) (gnorm2 (z1 n)))
    (hq : EqC (fun n => gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) zeroC) (e1 : Q) (pe1 : PosQ e1) :
    ∃ (cc : Simp) (u : List Q), cc ∈ prodK ∧ allNN u ∧ ratPos.nn (A ratR.one (N (sumL u))) ∧
      AngleLe [z0, z1, z2, z3] (prodSig cc u) (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (addQ e1 e1)) := by
  have nz : NeZeroC z1 := ⟨ε, pε, N0, h0⟩
  refine onto_gen z0 z1 z2 z3 z1 z1 z3 z0 z1 (ptx2 z1 z3 c1 c3 nz) (ptxB z0 z1 c0 c1 nz) (M (M ε ε) (M ε ε))
    (UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ pε pε) (UpPick.pos_mul2 _ _ pε pε)) N0
    (fun n hn => ProdOntoC.ne_lb _ ε pε (h0 n hn)) (fun n hn => ?_) (fun δ hδ => ?_) e1 pe1
  · show ratPos.nn (A (A (A (A (A ratR.zero (gnorm2 (gmul (z1 n) (z0 n)))) (gnorm2 (gmul (z1 n) (z1 n)))) (gnorm2 (gmul (z1 n) (z2 n)))) (gnorm2 (gmul (z1 n) (z3 n)))) (N (M (M ε ε) (M ε ε))))
    rw [SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul]
    exact lb1 _ _ _ _ _ (QLe.nn_sub_of_le (h0 n hn)) (ratPos.nn_sq ε) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
      (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
  · obtain ⟨η, hη, hηδ⟩ := ProdOntoC.sq_pick δ hδ
    obtain ⟨N1, h1⟩ := hq η hη
    refine ⟨N1, fun n hn => ?_⟩
    have hdd : ratPos.nn (A (M (A ratR.zero η) (A ratR.zero η))
        (N (gnorm2 (gsub (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) gzero)))) :=
      QLe.nn_sub_of_le (h1 n hn)
    rw [SegInv0.gn_sub0] at hdd
    show ratPos.nn (A δ (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul (z1 n) (z0 n)) (gmul (z1 n) (z0 n))))) (gnorm2 (gsub (gmul (z1 n) (z1 n)) (gmul (z1 n) (z1 n))))) (gnorm2 (gsub (gmul (z1 n) (z2 n)) (gmul (z3 n) (z0 n))))) (gnorm2 (gsub (gmul (z1 n) (z3 n)) (gmul (z3 n) (z1 n)))))))
    rw [gn_self (gmul (z1 n) (z0 n)), gn_self (gmul (z1 n) (z1 n)), gn_q1 (z0 n) (z1 n) (z2 n) (z3 n), gn_comm0 (z1 n) (z3 n)]
    generalize gnorm2 (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) = X at hdd ⊢
    exact PpLip.nn_eq (show A δ (N (A (A (A (A ratR.zero ratR.zero) ratR.zero) X) ratR.zero))
        = A (A δ (N (M η η))) (A (M (A ratR.zero η) (A ratR.zero η)) (N X)) by lib_ring)
      (ratPos.nn_add _ _ hηδ hdd)

/-- **The onto clause in the chart z2 /= 0.** -/
theorem onto_c2 (z0 z1 z2 z3 : CR) (c0 : CauchyC z0) (_c1 : CauchyC z1) (c2 : CauchyC z2) (c3 : CauchyC z3) (ε : Q)
    (pε : PosQ ε) (N0 : Nat) (h0 : ∀ n, N0 ≤ n → leQ (mulQ ε ε) (gnorm2 (z2 n)))
    (hq : EqC (fun n => gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) zeroC) (e1 : Q) (pe1 : PosQ e1) :
    ∃ (cc : Simp) (u : List Q), cc ∈ prodK ∧ allNN u ∧ ratPos.nn (A ratR.one (N (sumL u))) ∧
      AngleLe [z0, z1, z2, z3] (prodSig cc u) (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (addQ e1 e1)) := by
  have nz : NeZeroC z2 := ⟨ε, pε, N0, h0⟩
  refine onto_gen z0 z1 z2 z3 z2 z0 z2 z2 z3 (ptxB z0 z2 c0 c2 nz) (ptx2 z2 z3 c2 c3 nz) (M (M ε ε) (M ε ε))
    (UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ pε pε) (UpPick.pos_mul2 _ _ pε pε)) N0
    (fun n hn => ProdOntoC.ne_lb _ ε pε (h0 n hn)) (fun n hn => ?_) (fun δ hδ => ?_) e1 pe1
  · show ratPos.nn (A (A (A (A (A ratR.zero (gnorm2 (gmul (z2 n) (z0 n)))) (gnorm2 (gmul (z2 n) (z1 n)))) (gnorm2 (gmul (z2 n) (z2 n)))) (gnorm2 (gmul (z2 n) (z3 n)))) (N (M (M ε ε) (M ε ε))))
    rw [SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul]
    exact lb2 _ _ _ _ _ (QLe.nn_sub_of_le (h0 n hn)) (ratPos.nn_sq ε) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
      (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
  · obtain ⟨η, hη, hηδ⟩ := ProdOntoC.sq_pick δ hδ
    obtain ⟨N1, h1⟩ := hq η hη
    refine ⟨N1, fun n hn => ?_⟩
    have hdd : ratPos.nn (A (M (A ratR.zero η) (A ratR.zero η))
        (N (gnorm2 (gsub (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) gzero)))) :=
      QLe.nn_sub_of_le (h1 n hn)
    rw [SegInv0.gn_sub0] at hdd
    show ratPos.nn (A δ (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul (z2 n) (z0 n)) (gmul (z0 n) (z2 n))))) (gnorm2 (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))))) (gnorm2 (gsub (gmul (z2 n) (z2 n)) (gmul (z2 n) (z2 n))))) (gnorm2 (gsub (gmul (z2 n) (z3 n)) (gmul (z2 n) (z3 n)))))))
    rw [gn_comm0 (z2 n) (z0 n), gn_self (gmul (z2 n) (z2 n)), gn_self (gmul (z2 n) (z3 n))]
    generalize gnorm2 (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) = X at hdd ⊢
    exact PpLip.nn_eq (show A δ (N (A (A (A (A ratR.zero ratR.zero) X) ratR.zero) ratR.zero))
        = A (A δ (N (M η η))) (A (M (A ratR.zero η) (A ratR.zero η)) (N X)) by lib_ring)
      (ratPos.nn_add _ _ hηδ hdd)

/-- **The onto clause in the chart z3 /= 0.** -/
theorem onto_c3 (z0 z1 z2 z3 : CR) (_c0 : CauchyC z0) (c1 : CauchyC z1) (c2 : CauchyC z2) (c3 : CauchyC z3) (ε : Q)
    (pε : PosQ ε) (N0 : Nat) (h0 : ∀ n, N0 ≤ n → leQ (mulQ ε ε) (gnorm2 (z3 n)))
    (hq : EqC (fun n => gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) zeroC) (e1 : Q) (pe1 : PosQ e1) :
    ∃ (cc : Simp) (u : List Q), cc ∈ prodK ∧ allNN u ∧ ratPos.nn (A ratR.one (N (sumL u))) ∧
      AngleLe [z0, z1, z2, z3] (prodSig cc u) (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (addQ e1 e1)) := by
  have nz : NeZeroC z3 := ⟨ε, pε, N0, h0⟩
  refine onto_gen z0 z1 z2 z3 z3 z1 z3 z2 z3 (ptxB z1 z3 c1 c3 nz) (ptxB z2 z3 c2 c3 nz) (M (M ε ε) (M ε ε))
    (UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ pε pε) (UpPick.pos_mul2 _ _ pε pε)) N0
    (fun n hn => ProdOntoC.ne_lb _ ε pε (h0 n hn)) (fun n hn => ?_) (fun δ hδ => ?_) e1 pe1
  · show ratPos.nn (A (A (A (A (A ratR.zero (gnorm2 (gmul (z3 n) (z0 n)))) (gnorm2 (gmul (z3 n) (z1 n)))) (gnorm2 (gmul (z3 n) (z2 n)))) (gnorm2 (gmul (z3 n) (z3 n)))) (N (M (M ε ε) (M ε ε))))
    rw [SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul]
    exact lb3 _ _ _ _ _ (QLe.nn_sub_of_le (h0 n hn)) (ratPos.nn_sq ε) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
      (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
  · obtain ⟨η, hη, hηδ⟩ := ProdOntoC.sq_pick δ hδ
    obtain ⟨N1, h1⟩ := hq η hη
    refine ⟨N1, fun n hn => ?_⟩
    have hdd : ratPos.nn (A (M (A ratR.zero η) (A ratR.zero η))
        (N (gnorm2 (gsub (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) gzero)))) :=
      QLe.nn_sub_of_le (h1 n hn)
    rw [SegInv0.gn_sub0] at hdd
    show ratPos.nn (A δ (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul (z3 n) (z0 n)) (gmul (z1 n) (z2 n))))) (gnorm2 (gsub (gmul (z3 n) (z1 n)) (gmul (z1 n) (z3 n))))) (gnorm2 (gsub (gmul (z3 n) (z2 n)) (gmul (z3 n) (z2 n))))) (gnorm2 (gsub (gmul (z3 n) (z3 n)) (gmul (z3 n) (z3 n)))))))
    rw [gn_q3 (z0 n) (z1 n) (z2 n) (z3 n), gn_comm0 (z3 n) (z1 n), gn_self (gmul (z3 n) (z2 n)), gn_self (gmul (z3 n) (z3 n))]
    generalize gnorm2 (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) = X at hdd ⊢
    exact PpLip.nn_eq (show A δ (N (A (A (A (A ratR.zero X) ratR.zero) ratR.zero) ratR.zero))
        = A (A δ (N (M η η))) (A (M (A ratR.zero η) (A ratR.zero η)) (N X)) by lib_ring)
      (ratPos.nn_add _ _ hηδ hdd)

end ProdOntoD

#print axioms ProdOntoD.ptxB
#print axioms ProdOntoD.scale_c
#print axioms ProdOntoD.gn_comm0
#print axioms ProdOntoD.gn_q1
#print axioms ProdOntoD.gn_q3
#print axioms ProdOntoD.lb1
#print axioms ProdOntoD.lb2
#print axioms ProdOntoD.lb3
#print axioms ProdOntoD.onto_gen
#print axioms ProdOntoD.onto_c1
#print axioms ProdOntoD.onto_c2
#print axioms ProdOntoD.onto_c3
