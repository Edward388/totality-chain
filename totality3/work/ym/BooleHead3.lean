/-
  ym/BooleHead3 — T45, G56e-4b5 (T1a): the K = 3 Boole step for the j = 0 tail Alt_n(ΔG), written in the values
  G_1, G_2, G_3 (with G_0 = 0):
      head3   8·Alt_n(ΔG) = 11G_1 − 5G_2 + G_3 − (−1)^n (4H_n − 2ΔH_n + Δ²H_n) − Alt_n(Δ³H),   H = ΔG
  Lean 4 core only, no axioms.
-/
import ym.BooleAlt
import ym.RingZ

namespace BooleHead3

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R)

/-- the end terms 4H_n − 2ΔH_n + Δ²H_n -/
def endT (G : Nat → R) (n : Nat) : R :=
  K.add (K.add (K.mul (cN K 4) (BooleAlt.dltK K (BooleAlt.dlt K G) 0 n))
    (K.neg (K.mul (cN K 2) (BooleAlt.dltK K (BooleAlt.dlt K G) 1 n))))
    (BooleAlt.dltK K (BooleAlt.dlt K G) 2 n)

theorem head3 (G : Nat → R) (hG0 : G 0 = K.zero) (n : Nat) :
    K.mul (cN K 8) (BooleAlt.alt K (BooleAlt.dlt K G) n)
      = K.add (K.add (K.add (K.add (K.mul (cN K 11) (G 1)) (K.neg (K.mul (cN K 5) (G 2)))) (G 3))
          (K.neg (K.mul (AltSplit.sgn K n) (endT K G n))))
          (K.neg (BooleAlt.alt K (BooleAlt.dltK K (BooleAlt.dlt K G) 3) n)) := by
  have b := BooleAlt.boole K (BooleAlt.dlt K G) n 3
  have eh : BooleAlt.head K (BooleAlt.dlt K G) n 3
      = K.add (K.mul (K.add K.one K.one) (K.add (K.mul (K.add K.one K.one)
          (K.add (K.mul (K.add K.one K.one) K.zero)
            (K.mul (AltSplit.sgn K 0) (K.add (K.add (G 1) (K.neg (G 0)))
              (K.neg (K.mul (AltSplit.sgn K n) (BooleAlt.dltK K (BooleAlt.dlt K G) 0 n)))))))
          (K.mul (AltSplit.sgn K 1) (K.add (K.add (K.add (G 2) (K.neg (G 1))) (K.neg (K.add (G 1) (K.neg (G 0)))))
              (K.neg (K.mul (AltSplit.sgn K n) (BooleAlt.dltK K (BooleAlt.dlt K G) 1 n)))))))
        (K.mul (AltSplit.sgn K 2) (K.add
          (K.add (K.add (K.add (G 3) (K.neg (G 2))) (K.neg (K.add (G 2) (K.neg (G 1)))))
            (K.neg (K.add (K.add (G 2) (K.neg (G 1))) (K.neg (K.add (G 1) (K.neg (G 0)))))))
          (K.neg (K.mul (AltSplit.sgn K n) (BooleAlt.dltK K (BooleAlt.dlt K G) 2 n))))) := rfl
  have s0 : AltSplit.sgn K 0 = K.one := rfl
  have s1 : AltSplit.sgn K 1 = K.neg K.one := AltSplit.sgn_one K
  have s2 : AltSplit.sgn K 2 = K.one := by rw [AltSplit.sgn_succ, s1]; lib_ring
  have s3 : AltSplit.sgn K 3 = K.neg K.one := by rw [AltSplit.sgn_succ, s2]
  have t3 : BooleAlt.two K 3 = K.mul (K.mul (K.mul K.one (K.add K.one K.one)) (K.add K.one K.one)) (K.add K.one K.one) := rfl
  rw [eh, s0, s1, s2, s3, t3, hG0] at b
  unfold endT
  generalize BooleAlt.alt K (BooleAlt.dlt K G) n = A at b ⊢
  generalize BooleAlt.alt K (BooleAlt.dltK K (BooleAlt.dlt K G) 3) n = B at b ⊢
  generalize AltSplit.sgn K n = t at b ⊢
  generalize BooleAlt.dltK K (BooleAlt.dlt K G) 0 n = a0 at b ⊢
  generalize BooleAlt.dltK K (BooleAlt.dlt K G) 1 n = a1 at b ⊢
  generalize BooleAlt.dltK K (BooleAlt.dlt K G) 2 n = a2 at b ⊢
  generalize G 1 = g1 at b ⊢
  generalize G 2 = g2 at b ⊢
  generalize G 3 = g3 at b ⊢
  have hz : K.add (K.mul (K.mul (K.mul (K.mul K.one (K.add K.one K.one)) (K.add K.one K.one)) (K.add K.one K.one)) A)
      (K.neg (K.add (K.add (K.mul (K.add K.one K.one) (K.add (K.mul (K.add K.one K.one)
          (K.add (K.mul (K.add K.one K.one) K.zero)
            (K.mul K.one (K.add (K.add g1 (K.neg K.zero)) (K.neg (K.mul t a0))))))
          (K.mul (K.neg K.one) (K.add (K.add (K.add g2 (K.neg g1)) (K.neg (K.add g1 (K.neg K.zero))))
              (K.neg (K.mul t a1))))))
        (K.mul K.one (K.add
          (K.add (K.add (K.add g3 (K.neg g2)) (K.neg (K.add g2 (K.neg g1))))
            (K.neg (K.add (K.add g2 (K.neg g1)) (K.neg (K.add g1 (K.neg K.zero))))))
          (K.neg (K.mul t a2)))))
        (K.mul (K.neg K.one) B))) = K.zero := by
    rw [b]; lib_ring
  have e : K.mul (cN K 8) A
      = K.add (K.add (K.add (K.add (K.add (K.mul (cN K 11) g1) (K.neg (K.mul (cN K 5) g2))) g3)
          (K.neg (K.mul t (K.add (K.add (K.mul (cN K 4) a0) (K.neg (K.mul (cN K 2) a1))) a2))))
          (K.neg B))
        (K.add (K.mul (K.mul (K.mul (K.mul K.one (K.add K.one K.one)) (K.add K.one K.one)) (K.add K.one K.one)) A)
          (K.neg (K.add (K.add (K.mul (K.add K.one K.one) (K.add (K.mul (K.add K.one K.one)
              (K.add (K.mul (K.add K.one K.one) K.zero)
                (K.mul K.one (K.add (K.add g1 (K.neg K.zero)) (K.neg (K.mul t a0))))))
              (K.mul (K.neg K.one) (K.add (K.add (K.add g2 (K.neg g1)) (K.neg (K.add g1 (K.neg K.zero))))
                  (K.neg (K.mul t a1))))))
            (K.mul K.one (K.add
              (K.add (K.add (K.add g3 (K.neg g2)) (K.neg (K.add g2 (K.neg g1))))
                (K.neg (K.add (K.add g2 (K.neg g1)) (K.neg (K.add g1 (K.neg K.zero))))))
              (K.neg (K.mul t a2)))))
            (K.mul (K.neg K.one) B)))) := by
    unfold SU2Char.cN; ring_z
  rw [e, hz]
  lib_ring

end BooleHead3

#print axioms BooleHead3.head3
