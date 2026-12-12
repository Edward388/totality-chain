/-
  ym/R2a7Tot — T45, G56e-4b5 [T1] (R2a-7h): the total Boole-7 inequality for G = gq(Pc(2S)) (w, q = 1 − x),
  collecting the head (R2a7Asm8.head8), the end term (R2a7EndB.endlow, R2a7Qb.qsplit) and the remainder
  (R2a7Sum.bi_d through R2aDiff.d8, R2a7Asm8.lk_ds, R2a7Exch.exch) into R2a7Asm7.t7:
      bnd   |Δ⁸G_i| ≤ b_i = c·wt_i·Bd1_i + wt_i·Bd2_i                           (c = 2S)
      sumb  Σ_{i<m} b_i ≤ c·R1 + R2,   R_d = Σ_k C_dk(1 − w, x)·M_k,  M_k = Σ_{i<m} i^k q^{i²}
      tot   m odd, head box, 0 ≤ ρ = w·q^{2m} ≤ 1  ⇒
            S·α + β + 32000(2S + 1)·wq ≤ 128000·Alt_m(ΔG),
            α = 64000·wq − 2000·R1 − z·Qs,  β = −32128·wq − 1000·R2 − z·Q0,  z = w^m q^{m²}
  Lean 4 core only, no axioms.
-/
import ym.R2a7Asm8

namespace R2a7Tot

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- |c·A + 1·B| ≤ c·a + b -/
theorem comb (c A B a b : R) (hc : O.le K.zero c) (hA : O.le (K.neg a) A ∧ O.le A a) (hB : O.le (K.neg b) B ∧ O.le B b) :
    O.le (K.neg (K.add (K.mul c a) b)) (K.add (K.mul c A) (K.mul K.one B)) ∧
    O.le (K.add (K.mul c A) (K.mul K.one B)) (K.add (K.mul c a) b) := by
  have u := O.add_le_add _ _ _ _ (PolyMono.mul_le_left K O c _ _ hc hA.2) hB.2
  have l := O.add_le_add _ _ _ _ (PolyMono.mul_le_left K O c _ _ hc hA.1) hB.1
  exact ⟨O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ l (N0Close.le_eq K O _ _ (by lib_ring))),
    O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) u⟩

/-- G_e = c·g1_e + 1·g2_e -/
theorem gsplit (c w q : R) (e : Nat) :
    R2aDiff.gq K (R2a7EndB.Pc K c) w q e
      = K.add (K.mul c (R2aDiff.gq K (fun e => cN K e) w q e)) (K.mul K.one (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w q e)) := by
  change K.mul (K.add (K.mul c (cN K e)) (K.mul (cN K e) (cN K e))) (K.mul (pwR K w e) (pwR K q (e * e)))
    = K.add (K.mul c (K.mul (cN K e) (K.mul (pwR K w e) (pwR K q (e * e)))))
        (K.mul K.one (K.mul (K.mul (cN K e) (cN K e)) (K.mul (pwR K w e) (pwR K q (e * e)))))
  generalize pwR K w e = W
  generalize pwR K q (e * e) = Q
  generalize cN K e = E
  lib_ring

/-- the pointwise bound b_i -/
def bb (c w x : R) (i : Nat) : R :=
  K.add (K.mul c (K.mul (R2a7Rem.wt K w (K.add K.one (K.neg x)) i)
      (R2a7Coef.Bd1 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x)))
    (K.mul (R2a7Rem.wt K w (K.add K.one (K.neg x)) i)
      (R2a7Coef.Bd2 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x))

theorem bnd (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (c w x : R) (hc : O.le K.zero c)
    (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hx0 : O.le K.zero x) (hx1 : O.le (K.mul (cN K 100) x) K.one) (i : Nat) :
    O.le (K.neg (bb K c w x i)) (BooleAlt.dltK K (R2aDiff.gq K (R2a7EndB.Pc K c) w (K.add K.one (K.neg x))) 8 i) ∧
    O.le (BooleAlt.dltK K (R2aDiff.gq K (R2a7EndB.Pc K c) w (K.add K.one (K.neg x))) 8 i) (bb K c w x i) := by
  have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ (R2a7Sum.x_le1 K O h1 x hx0 hx1)
  rw [R2aLin.dltK_congr K _ _ (gsplit K c w (K.add K.one (K.neg x))) 8 i, R2aLin.dltK_lin K c K.one (R2aDiff.gq K (fun e => cN K e) w (K.add K.one (K.neg x)))
      (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x))) 8 i,
    R2aDiff.d8 K (fun e => cN K e) w (K.add K.one (K.neg x)) i,
    R2aDiff.d8 K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x)) i]
  have hz := O.mul_nonneg _ _ (AreaLower.pw_nn K O w hw0 h1 i) (AreaLower.pw_nn K O _ hq0 h1 (i * i))
  exact comb K O c _ _ _ _ hc (R2a7Coef.mabs K O _ _ _ hz (R2a7Sum.bi1 K O h1 h10 w x hw0 hw1 hx0 hx1 i))
    (R2a7Coef.mabs K O _ _ _ hz (R2a7Sum.bi2 K O h1 h10 w x hw0 hw1 hx0 hx1 i))

/-- the moment remainders R_d = Σ_k C_dk·M_k -/
def R1 (w x : R) (m : Nat) : R :=
  sumN K (fun k => K.mul (R2a7Asm8.nth K (R2a7Asm8.C1L K (K.add K.one (K.neg w)) x) k)
    (sumN K (fun i => K.mul (pwR K (cN K i) k) (pwR K (K.add K.one (K.neg x)) (i * i))) m)) 10
def R2 (w x : R) (m : Nat) : R :=
  sumN K (fun k => K.mul (R2a7Asm8.nth K (R2a7Asm8.C2L K (K.add K.one (K.neg w)) x) k)
    (sumN K (fun i => K.mul (pwR K (cN K i) k) (pwR K (K.add K.one (K.neg x)) (i * i))) m)) 11

theorem sum1 (h1 : O.le K.zero K.one) (w x : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hx0 : O.le K.zero x)
    (hx1 : O.le (K.mul (cN K 100) x) K.one) (m : Nat) :
    O.le (sumN K (fun i => K.mul (R2a7Rem.wt K w (K.add K.one (K.neg x)) i)
      (R2a7Coef.Bd1 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x)) m) (R1 K w x m) := by
  have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ (R2a7Sum.x_le1 K O h1 x hx0 hx1)
  have hu : O.le K.zero (K.add K.one (K.neg w)) := BDom.subNN K O _ _ hw1
  have e : ∀ i, K.mul (R2a7Rem.wt K w (K.add K.one (K.neg x)) i)
        (R2a7Coef.Bd1 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x)
      = K.mul (R2a7Rem.wt K w (K.add K.one (K.neg x)) i)
        (sumN K (fun k => K.mul (pwR K (cN K i) k) (R2a7Asm8.nth K (R2a7Asm8.C1L K (K.add K.one (K.neg w)) x) k)) 10) := fun i => by
    rw [R2a7Rem.bdu1 K w x i, R2a7Asm8.lk1s K (cN K i) (K.add K.one (K.neg w)) x]
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (sumN_ext K _ _ e m))
    (R2a7Exch.exch K O h1 w _ hw0 hw1 hq0 (fun k => R2a7Asm8.nth K (R2a7Asm8.C1L K (K.add K.one (K.neg w)) x) k)
      (R2a7Asm8.C1_nn K O h1 _ x hu hx0) 10 m)

theorem sum2 (h1 : O.le K.zero K.one) (w x : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hx0 : O.le K.zero x)
    (hx1 : O.le (K.mul (cN K 100) x) K.one) (m : Nat) :
    O.le (sumN K (fun i => K.mul (R2a7Rem.wt K w (K.add K.one (K.neg x)) i)
      (R2a7Coef.Bd2 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x)) m) (R2 K w x m) := by
  have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ (R2a7Sum.x_le1 K O h1 x hx0 hx1)
  have hu : O.le K.zero (K.add K.one (K.neg w)) := BDom.subNN K O _ _ hw1
  have e : ∀ i, K.mul (R2a7Rem.wt K w (K.add K.one (K.neg x)) i)
        (R2a7Coef.Bd2 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x)
      = K.mul (R2a7Rem.wt K w (K.add K.one (K.neg x)) i)
        (sumN K (fun k => K.mul (pwR K (cN K i) k) (R2a7Asm8.nth K (R2a7Asm8.C2L K (K.add K.one (K.neg w)) x) k)) 11) := fun i => by
    rw [R2a7Rem.bdu2 K w x i, R2a7Asm8.lk2s K (cN K i) (K.add K.one (K.neg w)) x]
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (sumN_ext K _ _ e m))
    (R2a7Exch.exch K O h1 w _ hw0 hw1 hq0 (fun k => R2a7Asm8.nth K (R2a7Asm8.C2L K (K.add K.one (K.neg w)) x) k)
      (R2a7Asm8.C2_nn K O h1 _ x hu hx0) 11 m)

theorem sumb (h1 : O.le K.zero K.one) (c w x : R) (hc : O.le K.zero c) (hw0 : O.le K.zero w) (hw1 : O.le w K.one)
    (hx0 : O.le K.zero x) (hx1 : O.le (K.mul (cN K 100) x) K.one) (m : Nat) :
    O.le (sumN K (bb K c w x) m) (K.add (K.mul c (R1 K w x m)) (R2 K w x m)) := by
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ (sumN_add K (fun i => K.mul c (K.mul (R2a7Rem.wt K w (K.add K.one (K.neg x)) i)
      (R2a7Coef.Bd1 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x)))
    (fun i => K.mul (R2a7Rem.wt K w (K.add K.one (K.neg x)) i)
      (R2a7Coef.Bd2 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x)) m)) (O.add_le_add _ _ _ _ ?_ (sum2 K O h1 w x hw0 hw1 hx0 hx1 m))
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (sumN_mul K c (fun i => K.mul (R2a7Rem.wt K w (K.add K.one (K.neg x)) i)
      (R2a7Coef.Bd1 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x)) m))
    (PolyMono.mul_le_left K O c _ _ hc (sum1 K O h1 w x hw0 hw1 hx0 hx1 m))

/-- the end term in the S-split form -/
theorem endq (S z w q : R) (m : Nat) :
    K.mul z (K.add (K.mul (cN K 1000) (K.add (K.mul (K.mul (cN K 64) (R2a7EndB.am K (K.mul (cN K 2) S) m))
        (K.mul (K.mul w (pwR K q (2 * m))) (K.mul w (pwR K q (2 * m)))))
      (K.neg (K.mul (R2a7EndB.Pm K (K.mul (cN K 2) S) m) (R2a7EndB.X0 K (K.mul w (pwR K q (2 * m))) q))))) (K.neg (cN K 1)))
    = K.neg (K.add (K.mul S (K.mul z (R2a7Qb.Qs K (cN K m) (R2a7EndB.X0 K (K.mul w (pwR K q (2 * m))) q) (K.mul w (pwR K q (2 * m))))))
        (K.mul z (R2a7Qb.Q0 K (cN K m) (R2a7EndB.X0 K (K.mul w (pwR K q (2 * m))) q) (K.mul w (pwR K q (2 * m)))))) := by
  unfold R2a7EndB.am R2a7EndB.Pm R2a7Qb.Qs R2a7Qb.Q0
  generalize R2a7EndB.X0 K (K.mul w (pwR K q (2 * m))) q = X
  generalize K.mul w (pwR K q (2 * m)) = ρ
  generalize cN K m = M
  unfold SU2Char.cN
  ring_z

set_option maxHeartbeats 0 in
theorem tot (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (S w x : R) (m : Nat) (hS : O.le K.zero S)
    (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hx0 : O.le K.zero x) (hx1 : O.le (K.mul (cN K 100) x) K.one)
    (hs : AltSplit.sgn K m = K.neg K.one)
    (a0 : O.le (K.mul (cN K 68) K.one) (K.mul (cN K 80) w)) (a1 : O.le (K.mul (cN K 80) w) (K.mul (cN K (68 + (11 + 1))) K.one))
    (b0 : O.le (K.mul (cN K 99) K.one) (K.mul (cN K 100) (K.add K.one (K.neg x))))
    (b1 : O.le (K.mul (cN K 100) (K.add K.one (K.neg x))) (K.mul (cN K (99 + (0 + 1))) K.one))
    (r0 : O.le (K.mul (cN K 0) K.one) (K.mul (cN K 1) (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m)))))
    (r1 : O.le (K.mul (cN K 1) (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m)))) (K.mul (cN K (0 + (0 + 1))) K.one)) :
    O.le (K.add (K.add
        (K.mul S (K.add (K.add (K.mul (cN K 64000) (K.mul w (K.add K.one (K.neg x))))
            (K.neg (K.mul (cN K 2000) (R1 K w x m))))
          (K.neg (K.mul (K.mul (pwR K w m) (pwR K (K.add K.one (K.neg x)) (m * m)))
            (R2a7Qb.Qs K (cN K m) (R2a7EndB.X0 K (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) (K.add K.one (K.neg x)))
              (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))))))))
        (K.add (K.add (K.neg (K.mul (cN K 32128) (K.mul w (K.add K.one (K.neg x)))))
            (K.neg (K.mul (cN K 1000) (R2 K w x m))))
          (K.neg (K.mul (K.mul (pwR K w m) (pwR K (K.add K.one (K.neg x)) (m * m)))
            (R2a7Qb.Q0 K (cN K m) (R2a7EndB.X0 K (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) (K.add K.one (K.neg x)))
              (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))))))))
        (K.mul (cN K 32000) (K.mul (K.add (K.mul (cN K 2) S) K.one) (K.mul w (K.add K.one (K.neg x))))))
      (K.mul (cN K 128000) (BooleAlt.alt K (BooleAlt.dlt K (R2aDiff.gq K (R2a7EndB.Pc K (K.mul (cN K 2) S)) w (K.add K.one (K.neg x)))) m)) := by
  have hc : O.le K.zero (K.mul (cN K 2) S) := O.mul_nonneg _ _ (BDom.cnn K O h1 2) hS
  have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ (R2a7Sum.x_le1 K O h1 x hx0 hx1)
  have hz := O.mul_nonneg _ _ (AreaLower.pw_nn K O w hw0 h1 m) (AreaLower.pw_nn K O _ hq0 h1 (m * m))
  have el := R2a7EndB.endlow K O h1 h10 (K.mul (cN K 2) S) w (K.add K.one (K.neg x)) m hc hz r0 r1 b0 b1
  rw [endq K S _ w (K.add K.one (K.neg x)) m] at el
  have t := R2a7Asm7.t7 K O h1 (R2aDiff.gq K (R2a7EndB.Pc K (K.mul (cN K 2) S)) w (K.add K.one (K.neg x)))
    (bb K (K.mul (cN K 2) S) w x) m hs _ _ _ (O.le_refl _) el
    (bnd K O h1 h10 (K.mul (cN K 2) S) w x hc hw0 hw1 hx0 hx1) (sumb K O h1 (K.mul (cN K 2) S) w x hc hw0 hw1 hx0 hx1 m)
  have hd := R2a7Asm8.head8 K O h1 h10 (K.mul (cN K 2) S) w (K.add K.one (K.neg x)) hc a0 a1 b0 b1
  have s := O.add_le_add _ _ _ _ hd (O.le_refl (K.add (K.neg (K.add (K.mul S (K.mul (K.mul (pwR K w m) (pwR K (K.add K.one (K.neg x)) (m * m)))
            (R2a7Qb.Qs K (cN K m) (R2a7EndB.X0 K (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) (K.add K.one (K.neg x)))
              (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))))))
          (K.mul (K.mul (pwR K w m) (pwR K (K.add K.one (K.neg x)) (m * m)))
            (R2a7Qb.Q0 K (cN K m) (R2a7EndB.X0 K (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) (K.add K.one (K.neg x)))
              (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m)))))))
      (K.neg (K.mul (cN K 1000) (K.add (K.mul (K.mul (cN K 2) S) (R1 K w x m)) (R2 K w x m))))))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) t))
  · generalize R1 K w x m = A
    generalize R2 K w x m = B
    generalize K.mul (pwR K w m) (pwR K (K.add K.one (K.neg x)) (m * m)) = z
    generalize R2a7Qb.Qs K (cN K m) (R2a7EndB.X0 K (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) (K.add K.one (K.neg x)))
      (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) = P
    generalize R2a7Qb.Q0 K (cN K m) (R2a7EndB.X0 K (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) (K.add K.one (K.neg x)))
      (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) = P0
    generalize K.add K.one (K.neg x) = q
    unfold SU2Char.cN
    ring_z
  · generalize R2a7Asm7.start K (R2aDiff.gq K (R2a7EndB.Pc K (K.mul (cN K 2) S)) w (K.add K.one (K.neg x))) = St
    lib_ring

end R2a7Tot

#print axioms R2a7Tot.comb
#print axioms R2a7Tot.gsplit
#print axioms R2a7Tot.bnd
#print axioms R2a7Tot.sum1
#print axioms R2a7Tot.sum2
#print axioms R2a7Tot.sumb
#print axioms R2a7Tot.endq
#print axioms R2a7Tot.tot
