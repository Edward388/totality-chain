/-
  ym/LatPow — T45, CL1-b3 (Band0, region of BandP, step 47m-15fk): **the lengths of the grids and the constant of the Haar sum cancel**.
    cnl    a positive factor is cancelled
    alg    from the inequality of ym/LatGau.lat: with b₂ + 1 = 2 b, the powers of S₁ and of the Haar constant leave one factor V / S₁ ≤ 2 / G³,
           and 1 / D ≤ G³ u c, so (mean over box 1)² e₂ a ≤ 32 (2 K)² q² u c (mean over box 2), without G, V, S₁ and D
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LatWt
import ym.GridTwo
import ym.LatNum

namespace LatPow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open YMChain (Pos)
open LinkIntegral (pwR)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm pl pl_nn)

/-- a positive factor is cancelled -/
theorem cnl (a x y : Q) (ha : Pos ratR ratO a) (h : ratO.le (ratR.mul a x) (ratR.mul a y)) : ratO.le x y := by
  have e : ratR.mul a (invQ a) = ratR.one := LibRat.mul_invQ a ha.2
  generalize invQ a = i at e
  have i0 : ratO.le ratR.zero i := by
    refine ratO.le_trans _ _ _ (mn ha.1 (TwistGap.sq0 ratR ratO i)) (R2aAbs.leq ratR ratO _ _ ?_)
    rw [← ratR.mul_assoc, e, ratR.one_mul]
  exact LatNum.can a i x y e i0 h

theorem pp_mul (a b : Q) (ha : Pos ratR ratO a) (hb : Pos ratR ratO b) : Pos ratR ratO (ratR.mul a b) := HomPos.pos_mul a b ha hb

theorem pl_ad (c : Q) (m : Nat) : ∀ n, pl c (n + m) = ratR.mul (pl c n) (pl c m)
  | 0 => by
    rw [Nat.zero_add]
    exact (ratR.one_mul _).symm
  | n + 1 => by
    rw [show n + 1 + m = (n + m) + 1 by lib_nat]
    show ratR.mul c (pl c (n + m)) = ratR.mul (ratR.mul c (pl c n)) (pl c m)
    rw [pl_ad c m n, ratR.mul_assoc]

theorem pl_two (c : Q) (b b2 : Nat) (h : b2 + 1 = b + b) : ratR.mul (pl c b) (pl c b) = ratR.mul c (pl c b2) := by
  rw [← pl_ad, ← h]
  rfl

theorem pl_pos (c : Q) (hc : Pos ratR ratO c) : ∀ n, Pos ratR ratO (pl c n)
  | 0 => ⟨o1, HaarGenS.one_ne⟩
  | n + 1 => pp_mul _ _ hc (pl_pos c hc n)

/-- the identities of the cancellation -/
theorem id1 (P F D e2 a w KK q W1 s F' R1 : Q) (h : ratR.add R1 R1 = P) :
    ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul (ratR.mul R1 F) (ratR.mul R1 F)) (ratR.mul (ratR.mul D (ratR.mul e2 a)) w)) = ratR.mul (ratR.mul P P) (ratR.mul (ratR.mul (ratR.mul F F) (ratR.mul D (ratR.mul e2 a))) w) := by
  rw [← h]
  lib_ring

theorem alg (F F' R1 D e2 a V S1 q KK g A c u : Q) (b b2 : Nat) (hb : b2 + 1 = b + b) (Vp : Pos ratR ratO V) (Sp : Pos ratR ratO S1) (gp : Pos ratR ratO g)
    (hR : ratR.add R1 R1 = pl S1 b) (f0 : ratO.le ratR.zero F') (c0 : ratO.le ratR.zero c) (q0 : ratO.le ratR.zero q) (A0 : ratO.le ratR.zero A)
    (hG : ratO.le (ratR.mul g (ratR.mul g (ratR.mul g V))) (ratR.mul (ratR.add ratR.one ratR.one) S1)) (hD : ratR.mul D (ratR.mul A (ratR.mul c ratR.one)) = ratR.one)
    (hA : ratO.le A (ratR.mul (ratR.mul g (ratR.mul g g)) u))
    (h : ratO.le (ratR.mul (ratR.mul (ratR.mul R1 F) (ratR.mul R1 F)) (ratR.mul (ratR.mul D (ratR.mul e2 a)) (pwR ratR V b2)))
      (ratR.mul (ratR.mul (ratR.mul (ratR.add KK KK) (ratR.add KK KK)) (ratR.mul (ratR.mul q (pwR ratR V b)) (ratR.mul q (pwR ratR V b))))
        (ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (pl S1 b2)) F') (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (pl S1 b2)) F')))) :
    ratO.le (ratR.mul (ratR.mul F F) (ratR.mul e2 a)) (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))))) (ratR.mul (ratR.mul (ratR.add KK KK) (ratR.add KK KK)) (ratR.mul q q))) (ratR.mul u c)) F') := by
  have t0 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := an o1 o1
  have x0 : ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.add KK KK) (ratR.add KK KK)) (ratR.mul q q)) := mn (TwistGap.sq0 ratR ratO _) (mn q0 q0)
  rw [← CellRat.pl_pw V b, ← CellRat.pl_pw V b2] at h
  have p1 := pl_two S1 b b2 hb
  have p2 := pl_two V b b2 hb
  have sp := pl_pos S1 Sp b2
  have wp := pl_pos V Vp b2
  generalize hs : pl S1 b2 = s at h p1 sp
  generalize hw : pl V b2 = w at h p2 wp
  generalize pl S1 b = P at hR p1
  generalize pl V b = P2 at h p2
  generalize hX : ratR.mul (ratR.mul (ratR.add KK KK) (ratR.add KK KK)) (ratR.mul q q) = X at x0
  -- the powers
  have h1 : ratO.le (ratR.mul (ratR.mul s w) (ratR.mul S1 (ratR.mul (ratR.mul F F) (ratR.mul D (ratR.mul e2 a))))) (ratR.mul (ratR.mul s w) (ratR.mul V (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)))) (ratR.mul X F')))) := by
    refine of_cert ratR ratO _ _ _ (mn (mn t0 t0) (sb h)) (Eq.symm ?_)
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul (ratR.mul (ratR.add KK KK) (ratR.add KK KK)) (ratR.mul q q)) (ratR.mul (ratR.mul P2 P2) (ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) s) F') (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) s) F'))))) (ratR.neg (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul (ratR.mul R1 F) (ratR.mul R1 F)) (ratR.mul (ratR.mul D (ratR.mul e2 a)) w))))) (by lib_ring) ?_
    rw [id1 P F D e2 a w KK q w s F' R1 hR, hX, p1, p2]
    lib_ring
  have h2 := cnl _ _ _ (pp_mul _ _ sp wp) h1
  -- the constant of the Haar sum
  have h3 : ratO.le (ratR.mul S1 (ratR.mul (ratR.mul g (ratR.mul g g)) (ratR.mul (ratR.mul F F) (ratR.mul D (ratR.mul e2 a))))) (ratR.mul S1 (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))))) (ratR.mul X F'))) := by
    refine of_cert ratR ratO _ _ _ (an (mn (mn gp.1 (mn gp.1 gp.1)) (sb h2)) (mn (mn (mn t0 (mn t0 (mn t0 t0))) (mn x0 f0)) (sb hG))) ?_
    lib_ring
  have h4 := cnl _ _ _ Sp h3
  have y0 : ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))))) (ratR.mul X F')) := mn (mn t0 (mn t0 (mn t0 (mn t0 t0)))) (mn x0 f0)
  generalize hY : ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))))) (ratR.mul X F') = Y at h4 y0
  -- the number D
  refine cnl _ _ _ (pp_mul _ _ gp (pp_mul _ _ gp gp)) ?_
  refine of_cert ratR ratO _ _ _ (an (mn (mn A0 c0) (sb h4)) (mn (mn y0 c0) (sb hA))) (Eq.symm ?_)
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul Y c) (ratR.mul (ratR.mul g (ratR.mul g g)) u)) (ratR.neg (ratR.mul (ratR.mul D (ratR.mul A (ratR.mul c ratR.one))) (ratR.mul (ratR.mul g (ratR.mul g g)) (ratR.mul (ratR.mul F F) (ratR.mul e2 a)))))) (by lib_ring) ?_
  rw [hD, ← hY]
  lib_ring

end LatPow
#print axioms LatPow.cnl
#print axioms LatPow.pp_mul
#print axioms LatPow.pl_ad
#print axioms LatPow.pl_two
#print axioms LatPow.pl_pos
#print axioms LatPow.id1
#print axioms LatPow.alg
