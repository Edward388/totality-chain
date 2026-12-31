/-
  hodge/SegInvB.lean — HODGE goal HC-T1d-2c-7b-3 (the Segre inverse in the other three charts): as hodge/SegInv0, a
  point z of C^4 (Cauchy coordinates) on the quadric (in the limit) whose coordinate z1, z2 or z3 stays away from 0 spans
  the same line as the Segre point of the two P^1 points read off in that chart: (z1, z3) x (z0, z1), (z0, z2) x (z2, z3),
  (z1, z3) x (z2, z3) (hodge/SegWedgeB.seg_angN1--3). The inequality is one chart-free identity (core): with a the
  norm of the special coordinate and S = a + u + v, eta^2 (a + u + v + x)(a + u)(a + v) - 2 d S is four nonnegative
  terms plus a multiple of 1 - 2 (1/2) once d <= (eta e e / 2)^2 and a >= e^2.
    core                 the chart-free inequality
    seg_inv1, 2, 3       SameLine z (Segre point) in the charts z1, z2, z3 /= 0
  Lean 4 core plus hodge/SegInv0, hodge/SegWedgeB. Proofs by hand.
-/
import hodge.SegInv0
import hodge.SegWedgeB

namespace SegInvB
open Open.HodgeF LibRat Open.RQ LibRing DetChain

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The chart-free inequality.** -/
theorem core (a u v x d η e g : Q) (na : ratPos.nn a) (nu : ratPos.nn u) (nv : ratPos.nn v) (nx : ratPos.nn x)
    (ha : ratPos.nn (A a (N (M e e))))
    (hdd : ratPos.nn (A (M (A ratR.zero (M (M (M η e) e) g)) (A ratR.zero (M (M (M η e) e) g))) (N d)))
    (hg : M (A ratR.one ratR.one) g = ratR.one) (pg : PosQ g) :
    ratPos.nn (A (M (M (A ratR.zero η) (A ratR.zero η)) (M (A (A (A a u) v) x) (M (A a u) (A a v))))
      (N (A (M d (A (A a u) v)) (M d (A (A a u) v))))) := by
  have nS : ratPos.nn (A (A a u) v) := ratPos.nn_add _ _ (ratPos.nn_add _ _ na nu) nv
  have t1 : ratPos.nn (M (M η η) (A (M (A (A u v) x) (M (A a u) (A a v))) (M (M a u) v))) :=
    ratPos.nn_mul _ _ (ratPos.nn_sq η) (ratPos.nn_add _ _
      (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ nu nv) nx)
        (ratPos.nn_mul _ _ (ratPos.nn_add _ _ na nu) (ratPos.nn_add _ _ na nv)))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ na nu) nv))
  have t2 : ratPos.nn (M (M η η) (M (A (A a u) v) (A (M (A a (N (M e e))) a) (M (M e e) (A a (N (M e e))))))) :=
    ratPos.nn_mul _ _ (ratPos.nn_sq η) (ratPos.nn_mul _ _ nS
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ha na) (ratPos.nn_mul _ _ (ratPos.nn_sq e) ha)))
  have t3 : ratPos.nn (M (A (A a u) v) (M (M (M η η) (M (M e e) (M e e))) g)) :=
    ratPos.nn_mul _ _ nS (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq η)
      (ratPos.nn_mul _ _ (ratPos.nn_sq e) (ratPos.nn_sq e))) (CauchyBr.nn_of_posQ g pg))
  have t4 : ratPos.nn (M (A (A (A a u) v) (A (A a u) v)) (A (M (A ratR.zero (M (M (M η e) e) g)) (A ratR.zero (M (M (M η e) e) g))) (N d))) :=
    ratPos.nn_mul _ _ (ratPos.nn_add _ _ nS nS) hdd
  have key : A (M (M (A ratR.zero η) (A ratR.zero η)) (M (A (A (A a u) v) x) (M (A a u) (A a v))))
      (N (A (M d (A (A a u) v)) (M d (A (A a u) v))))
    = A (A (A (A (M (M η η) (A (M (A (A u v) x) (M (A a u) (A a v))) (M (M a u) v)))
        (M (M η η) (M (A (A a u) v) (A (M (A a (N (M e e))) a) (M (M e e) (A a (N (M e e))))))))
        (M (A (A a u) v) (M (M (M η η) (M (M e e) (M e e))) g)))
        (M (A (A (A a u) v) (A (A a u) v)) (A (M (A ratR.zero (M (M (M η e) e) g)) (A ratR.zero (M (M (M η e) e) g))) (N d))))
      (M (M (A (A a u) v) (M (M (M η η) (M (M e e) (M e e))) (A ratR.one g))) (A ratR.one (N (M (A ratR.one ratR.one) g)))) := by
    lib_ring
  rw [key, hg]
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ t1 t2) t3) t4)

/-- **The Segre inverse in the chart z1 /= 0.** -/
theorem seg_inv1 (z0 z1 z2 z3 : CR) (e : Q) (pe : PosQ e) (N0 : Nat)
    (h0 : ∀ n, N0 ≤ n → leQ (mulQ e e) (gnorm2 (z1 n)))
    (hd : EqC (fun n => (gsub (gmul (z3 n) (z0 n)) (gmul (z1 n) (z2 n)))) zeroC) :
    SameLine [z0, z1, z2, z3] (SegreP.segre z1 z3 z0 z1) := by
  intro η pη
  have pg : PosQ (invQ (A ratR.one ratR.one)) := OctOntoA.inv2_pos
  have hg : M (A ratR.one ratR.one) (invQ (A ratR.one ratR.one)) = ratR.one := mul_invQ _ OctOntoA.t2_ne
  have pδ : PosQ (M (M (M η e) e) (invQ (A ratR.one ratR.one))) :=
    UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ pη pe) pe) pg
  obtain ⟨N1, h1⟩ := hd _ pδ
  refine ⟨N0 + N1, fun n hn => ?_⟩
  have ha : ratPos.nn (A (gnorm2 (z1 n)) (N (M e e))) := QLe.nn_sub_of_le (h0 n (Nat.le_trans (Nat.le_add_right N0 N1) hn))
  have hdd : ratPos.nn (A (M (A ratR.zero (M (M (M η e) e) (invQ (A ratR.one ratR.one))))
      (A ratR.zero (M (M (M η e) e) (invQ (A ratR.one ratR.one)))))
      (N (gnorm2 (gsub (gsub (gmul (z3 n) (z0 n)) (gmul (z1 n) (z2 n))) gzero)))) :=
    QLe.nn_sub_of_le (h1 n (Nat.le_trans (Nat.le_add_left N1 N0) hn))
  rw [SegInv0.gn_sub0] at hdd
  show AngleLeN [z0 n, z1 n, z2 n, z3 n] [gmul (z1 n) (z0 n), gmul (z1 n) (z1 n), gmul (z3 n) (z0 n), gmul (z3 n) (z1 n)] (addQ zeroQ η)
  apply SegWedgeB.seg_angN1
  apply QLe.le_of_nn_sub
  show ratPos.nn (A (M (M (A ratR.zero η) (A ratR.zero η)) (M (A (A (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))) (gnorm2 (z2 n))) (gnorm2 (z3 n))) (A (A (A (A ratR.zero (gnorm2 (gmul (z1 n) (z0 n)))) (gnorm2 (gmul (z1 n) (z1 n)))) (gnorm2 (gmul (z3 n) (z0 n)))) (gnorm2 (gmul (z3 n) (z1 n))))))
    (N (A (M (gnorm2 (gsub (gmul (z3 n) (z0 n)) (gmul (z1 n) (z2 n)))) (A (A (gnorm2 (z0 n)) (gnorm2 (z1 n))) (gnorm2 (z3 n)))) (M (gnorm2 (gsub (gmul (z3 n) (z0 n)) (gmul (z1 n) (z2 n)))) (A (A (gnorm2 (z0 n)) (gnorm2 (z1 n))) (gnorm2 (z3 n)))))))
  rw [SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul]
  have n0 : ratPos.nn (gnorm2 (z0 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have n1 : ratPos.nn (gnorm2 (z1 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have n2 : ratPos.nn (gnorm2 (z2 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have n3 : ratPos.nn (gnorm2 (z3 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  generalize (gnorm2 (gsub (gmul (z3 n) (z0 n)) (gmul (z1 n) (z2 n)))) = d at hdd ⊢
  generalize gnorm2 (z0 n) = q0 at n0 ⊢
  generalize gnorm2 (z1 n) = q1 at n1 ha ⊢
  generalize gnorm2 (z2 n) = q2 at n2 ⊢
  generalize gnorm2 (z3 n) = q3 at n3 ⊢
  generalize invQ (A ratR.one ratR.one) = g at hg pg hdd
  exact PpLip.nn_eq (by lib_ring) (core q1 q3 q0 q2 d η e g n1 n3 n0 n2 ha hdd hg pg)

/-- **The Segre inverse in the chart z2 /= 0.** -/
theorem seg_inv2 (z0 z1 z2 z3 : CR) (e : Q) (pe : PosQ e) (N0 : Nat)
    (h0 : ∀ n, N0 ≤ n → leQ (mulQ e e) (gnorm2 (z2 n)))
    (hd : EqC (fun n => (gsub (gmul (z0 n) (z3 n)) (gmul (z2 n) (z1 n)))) zeroC) :
    SameLine [z0, z1, z2, z3] (SegreP.segre z0 z2 z2 z3) := by
  intro η pη
  have pg : PosQ (invQ (A ratR.one ratR.one)) := OctOntoA.inv2_pos
  have hg : M (A ratR.one ratR.one) (invQ (A ratR.one ratR.one)) = ratR.one := mul_invQ _ OctOntoA.t2_ne
  have pδ : PosQ (M (M (M η e) e) (invQ (A ratR.one ratR.one))) :=
    UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ pη pe) pe) pg
  obtain ⟨N1, h1⟩ := hd _ pδ
  refine ⟨N0 + N1, fun n hn => ?_⟩
  have ha : ratPos.nn (A (gnorm2 (z2 n)) (N (M e e))) := QLe.nn_sub_of_le (h0 n (Nat.le_trans (Nat.le_add_right N0 N1) hn))
  have hdd : ratPos.nn (A (M (A ratR.zero (M (M (M η e) e) (invQ (A ratR.one ratR.one))))
      (A ratR.zero (M (M (M η e) e) (invQ (A ratR.one ratR.one)))))
      (N (gnorm2 (gsub (gsub (gmul (z0 n) (z3 n)) (gmul (z2 n) (z1 n))) gzero)))) :=
    QLe.nn_sub_of_le (h1 n (Nat.le_trans (Nat.le_add_left N1 N0) hn))
  rw [SegInv0.gn_sub0] at hdd
  show AngleLeN [z0 n, z1 n, z2 n, z3 n] [gmul (z0 n) (z2 n), gmul (z0 n) (z3 n), gmul (z2 n) (z2 n), gmul (z2 n) (z3 n)] (addQ zeroQ η)
  apply SegWedgeB.seg_angN2
  apply QLe.le_of_nn_sub
  show ratPos.nn (A (M (M (A ratR.zero η) (A ratR.zero η)) (M (A (A (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))) (gnorm2 (z2 n))) (gnorm2 (z3 n))) (A (A (A (A ratR.zero (gnorm2 (gmul (z0 n) (z2 n)))) (gnorm2 (gmul (z0 n) (z3 n)))) (gnorm2 (gmul (z2 n) (z2 n)))) (gnorm2 (gmul (z2 n) (z3 n))))))
    (N (A (M (gnorm2 (gsub (gmul (z0 n) (z3 n)) (gmul (z2 n) (z1 n)))) (A (A (gnorm2 (z0 n)) (gnorm2 (z2 n))) (gnorm2 (z3 n)))) (M (gnorm2 (gsub (gmul (z0 n) (z3 n)) (gmul (z2 n) (z1 n)))) (A (A (gnorm2 (z0 n)) (gnorm2 (z2 n))) (gnorm2 (z3 n)))))))
  rw [SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul]
  have n0 : ratPos.nn (gnorm2 (z0 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have n1 : ratPos.nn (gnorm2 (z1 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have n2 : ratPos.nn (gnorm2 (z2 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have n3 : ratPos.nn (gnorm2 (z3 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  generalize (gnorm2 (gsub (gmul (z0 n) (z3 n)) (gmul (z2 n) (z1 n)))) = d at hdd ⊢
  generalize gnorm2 (z0 n) = q0 at n0 ⊢
  generalize gnorm2 (z1 n) = q1 at n1 ⊢
  generalize gnorm2 (z2 n) = q2 at n2 ha ⊢
  generalize gnorm2 (z3 n) = q3 at n3 ⊢
  generalize invQ (A ratR.one ratR.one) = g at hg pg hdd
  exact PpLip.nn_eq (by lib_ring) (core q2 q0 q3 q1 d η e g n2 n0 n3 n1 ha hdd hg pg)

/-- **The Segre inverse in the chart z3 /= 0.** -/
theorem seg_inv3 (z0 z1 z2 z3 : CR) (e : Q) (pe : PosQ e) (N0 : Nat)
    (h0 : ∀ n, N0 ≤ n → leQ (mulQ e e) (gnorm2 (z3 n)))
    (hd : EqC (fun n => (gsub (gmul (z1 n) (z2 n)) (gmul (z3 n) (z0 n)))) zeroC) :
    SameLine [z0, z1, z2, z3] (SegreP.segre z1 z3 z2 z3) := by
  intro η pη
  have pg : PosQ (invQ (A ratR.one ratR.one)) := OctOntoA.inv2_pos
  have hg : M (A ratR.one ratR.one) (invQ (A ratR.one ratR.one)) = ratR.one := mul_invQ _ OctOntoA.t2_ne
  have pδ : PosQ (M (M (M η e) e) (invQ (A ratR.one ratR.one))) :=
    UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ pη pe) pe) pg
  obtain ⟨N1, h1⟩ := hd _ pδ
  refine ⟨N0 + N1, fun n hn => ?_⟩
  have ha : ratPos.nn (A (gnorm2 (z3 n)) (N (M e e))) := QLe.nn_sub_of_le (h0 n (Nat.le_trans (Nat.le_add_right N0 N1) hn))
  have hdd : ratPos.nn (A (M (A ratR.zero (M (M (M η e) e) (invQ (A ratR.one ratR.one))))
      (A ratR.zero (M (M (M η e) e) (invQ (A ratR.one ratR.one)))))
      (N (gnorm2 (gsub (gsub (gmul (z1 n) (z2 n)) (gmul (z3 n) (z0 n))) gzero)))) :=
    QLe.nn_sub_of_le (h1 n (Nat.le_trans (Nat.le_add_left N1 N0) hn))
  rw [SegInv0.gn_sub0] at hdd
  show AngleLeN [z0 n, z1 n, z2 n, z3 n] [gmul (z1 n) (z2 n), gmul (z1 n) (z3 n), gmul (z3 n) (z2 n), gmul (z3 n) (z3 n)] (addQ zeroQ η)
  apply SegWedgeB.seg_angN3
  apply QLe.le_of_nn_sub
  show ratPos.nn (A (M (M (A ratR.zero η) (A ratR.zero η)) (M (A (A (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))) (gnorm2 (z2 n))) (gnorm2 (z3 n))) (A (A (A (A ratR.zero (gnorm2 (gmul (z1 n) (z2 n)))) (gnorm2 (gmul (z1 n) (z3 n)))) (gnorm2 (gmul (z3 n) (z2 n)))) (gnorm2 (gmul (z3 n) (z3 n))))))
    (N (A (M (gnorm2 (gsub (gmul (z1 n) (z2 n)) (gmul (z3 n) (z0 n)))) (A (A (gnorm2 (z1 n)) (gnorm2 (z2 n))) (gnorm2 (z3 n)))) (M (gnorm2 (gsub (gmul (z1 n) (z2 n)) (gmul (z3 n) (z0 n)))) (A (A (gnorm2 (z1 n)) (gnorm2 (z2 n))) (gnorm2 (z3 n)))))))
  rw [SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul]
  have n0 : ratPos.nn (gnorm2 (z0 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have n1 : ratPos.nn (gnorm2 (z1 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have n2 : ratPos.nn (gnorm2 (z2 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have n3 : ratPos.nn (gnorm2 (z3 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  generalize (gnorm2 (gsub (gmul (z1 n) (z2 n)) (gmul (z3 n) (z0 n)))) = d at hdd ⊢
  generalize gnorm2 (z0 n) = q0 at n0 ⊢
  generalize gnorm2 (z1 n) = q1 at n1 ⊢
  generalize gnorm2 (z2 n) = q2 at n2 ⊢
  generalize gnorm2 (z3 n) = q3 at n3 ha ⊢
  generalize invQ (A ratR.one ratR.one) = g at hg pg hdd
  exact PpLip.nn_eq (by lib_ring) (core q3 q1 q2 q0 d η e g n3 n1 n2 n0 ha hdd hg pg)

end SegInvB

#print axioms SegInvB.core
#print axioms SegInvB.seg_inv1
#print axioms SegInvB.seg_inv2
#print axioms SegInvB.seg_inv3
