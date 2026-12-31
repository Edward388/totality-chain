/-
  hodge/SegInv0.lean — HODGE goal HC-T1d-2c-7b-2 (the Segre inverse, chart z0 /= 0): a point z = (z0, z1, z2, z3)
  of C^4 (Cauchy coordinates) on the quadric z2 z1 = z0 z3 (in the limit) with z0 bounded away from 0 spans the
  same line as the Segre point of p = (z0, z2), q = (z0, z1). At each index the wedge sum is 2 |delta|^2 S with
  S = |z0|^2 + |z1|^2 + |z2|^2 (hodge/SegWedge.fold_eq); |z|^2 >= |z0|^2 >= e^2 and
  |w|^2 = (|z0|^2 + |z2|^2)(|z0|^2 + |z1|^2) >= |z0|^2 S, so 2 |delta|^2 <= eta^2 e^4 / 2 gives the bound. The
  inequality is one exact identity: eta^2 |z|^2 |w|^2 - 2 |delta|^2 S is a sum of four nonnegative terms plus a
  multiple of 1 - 2 (1/2).
    gn_sub0   |x - 0|^2 = |x|^2
    seg_inv0  SameLine z (segre (z0, z2) (z0, z1))
  Lean 4 core plus hodge/SegWedge, hodge/OctOntoA, hodge/CauchyBr. Proofs by hand.
-/
import hodge.SegWedge
import hodge.OctOntoA
import hodge.CauchyBr

namespace SegInv0
open Open.HodgeF LibRat Open.RQ LibRing DetChain

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **|x - 0|^2 = |x|^2.** -/
theorem gn_sub0 (x : GQ) : gnorm2 (gsub x gzero) = gnorm2 x := by
  show A (M (A x.1 (N ratR.zero)) (A x.1 (N ratR.zero))) (M (A x.2 (N ratR.zero)) (A x.2 (N ratR.zero)))
    = A (M x.1 x.1) (M x.2 x.2)
  lib_ring

/-- **The Segre inverse in the chart z0 /= 0.** -/
theorem seg_inv0 (z0 z1 z2 z3 : CR) (e : Q) (pe : PosQ e) (N0 : Nat)
    (h0 : ∀ n, N0 ≤ n → leQ (mulQ e e) (gnorm2 (z0 n)))
    (hd : EqC (fun n => gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) zeroC) :
    SameLine [z0, z1, z2, z3] (SegreP.segre z0 z2 z0 z1) := by
  intro η pη
  have pg : PosQ (invQ (A ratR.one ratR.one)) := OctOntoA.inv2_pos
  have hg : M (A ratR.one ratR.one) (invQ (A ratR.one ratR.one)) = ratR.one := mul_invQ _ OctOntoA.t2_ne
  have pδ : PosQ (M (M (M η e) e) (invQ (A ratR.one ratR.one))) :=
    UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ pη pe) pe) pg
  obtain ⟨N1, h1⟩ := hd _ pδ
  refine ⟨N0 + N1, fun n hn => ?_⟩
  have ha : ratPos.nn (A (gnorm2 (z0 n)) (N (M e e))) := QLe.nn_sub_of_le (h0 n (Nat.le_trans (Nat.le_add_right N0 N1) hn))
  have hdd : ratPos.nn (A (M (A ratR.zero (M (M (M η e) e) (invQ (A ratR.one ratR.one))))
      (A ratR.zero (M (M (M η e) e) (invQ (A ratR.one ratR.one)))))
      (N (gnorm2 (gsub (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) gzero)))) :=
    QLe.nn_sub_of_le (h1 n (Nat.le_trans (Nat.le_add_left N1 N0) hn))
  rw [gn_sub0] at hdd
  show AngleLeN [z0 n, z1 n, z2 n, z3 n] [gmul (z0 n) (z0 n), gmul (z0 n) (z1 n), gmul (z2 n) (z0 n), gmul (z2 n) (z1 n)]
    (addQ zeroQ η)
  apply SegWedge.seg_angN
  apply QLe.le_of_nn_sub
  show ratPos.nn (A (M (M (A ratR.zero η) (A ratR.zero η)) (M (A (A (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n)))
      (gnorm2 (z2 n))) (gnorm2 (z3 n))) (A (A (A (A ratR.zero (gnorm2 (gmul (z0 n) (z0 n)))) (gnorm2 (gmul (z0 n) (z1 n))))
      (gnorm2 (gmul (z2 n) (z0 n)))) (gnorm2 (gmul (z2 n) (z1 n))))))
    (N (A (M (gnorm2 (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n)))) (A (A (gnorm2 (z0 n)) (gnorm2 (z1 n))) (gnorm2 (z2 n))))
      (M (gnorm2 (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n)))) (A (A (gnorm2 (z0 n)) (gnorm2 (z1 n))) (gnorm2 (z2 n)))))))
  rw [SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul, SegreP.gnorm2_mul]
  have na : ratPos.nn (gnorm2 (z0 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have nb : ratPos.nn (gnorm2 (z1 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have nc : ratPos.nn (gnorm2 (z2 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have nf : ratPos.nn (gnorm2 (z3 n)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  generalize gnorm2 (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) = d at hdd ⊢
  generalize gnorm2 (z0 n) = a at na ha ⊢
  generalize gnorm2 (z1 n) = b at nb ⊢
  generalize gnorm2 (z2 n) = c at nc ⊢
  generalize gnorm2 (z3 n) = f at nf ⊢
  generalize invQ (A ratR.one ratR.one) = g at hg pg hdd
  have nS : ratPos.nn (A (A a b) c) := ratPos.nn_add _ _ (ratPos.nn_add _ _ na nb) nc
  have t1 : ratPos.nn (M (M η η) (A (M (A (A b c) f) (A (A (A (M a a) (M a b)) (M c a)) (M c b))) (M (M a c) b))) :=
    ratPos.nn_mul _ _ (ratPos.nn_sq η) (ratPos.nn_add _ _
      (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ nb nc) nf)
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ na na) (ratPos.nn_mul _ _ na nb))
          (ratPos.nn_mul _ _ nc na)) (ratPos.nn_mul _ _ nc nb)))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ na nc) nb))
  have t2 : ratPos.nn (M (M η η) (M (A (A a b) c) (A (M (A a (N (M e e))) a) (M (M e e) (A a (N (M e e))))))) :=
    ratPos.nn_mul _ _ (ratPos.nn_sq η) (ratPos.nn_mul _ _ nS
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ha na) (ratPos.nn_mul _ _ (ratPos.nn_sq e) ha)))
  have t3 : ratPos.nn (M (A (A a b) c) (M (M (M η η) (M (M e e) (M e e))) g)) :=
    ratPos.nn_mul _ _ nS (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq η)
      (ratPos.nn_mul _ _ (ratPos.nn_sq e) (ratPos.nn_sq e))) (CauchyBr.nn_of_posQ g pg))
  have t4 : ratPos.nn (M (A (A (A a b) c) (A (A a b) c)) (A (M (A ratR.zero (M (M (M η e) e) g)) (A ratR.zero (M (M (M η e) e) g))) (N d))) :=
    ratPos.nn_mul _ _ (ratPos.nn_add _ _ nS nS) hdd
  have key : A (M (M (A ratR.zero η) (A ratR.zero η)) (M (A (A (A (A ratR.zero a) b) c) f)
      (A (A (A (A ratR.zero (M a a)) (M a b)) (M c a)) (M c b))))
      (N (A (M d (A (A a b) c)) (M d (A (A a b) c))))
    = A (A (A (A (M (M η η) (A (M (A (A b c) f) (A (A (A (M a a) (M a b)) (M c a)) (M c b))) (M (M a c) b)))
        (M (M η η) (M (A (A a b) c) (A (M (A a (N (M e e))) a) (M (M e e) (A a (N (M e e))))))))
        (M (A (A a b) c) (M (M (M η η) (M (M e e) (M e e))) g)))
        (M (A (A (A a b) c) (A (A a b) c)) (A (M (A ratR.zero (M (M (M η e) e) g)) (A ratR.zero (M (M (M η e) e) g))) (N d))))
      (M (M (A (A a b) c) (M (M (M η η) (M (M e e) (M e e))) (A ratR.one g))) (A ratR.one (N (M (A ratR.one ratR.one) g)))) := by
    lib_ring
  rw [key, hg]
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ t1 t2) t3) t4)

end SegInv0

#print axioms SegInv0.gn_sub0
#print axioms SegInv0.seg_inv0
