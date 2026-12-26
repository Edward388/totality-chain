/-
  lang/LegendreJ3 — LGL Shimura step, piece E10 (the third generator of the level-2 S_3 action). For
  μ = λ/(λ − 1), i.e. μ (λ − 1) = λ, the numerator and denominator of j of lang/LegendreJ scale by (λ − 1)^6:
      (λ − 1)^2 Q(μ) = Q(λ)                                                    (q_third)
      (λ − 1)^6 Nj(μ) = Nj(λ),  (λ − 1)^6 Dj(μ) = Dj(λ)                         (nj_third, dj_third)
      Nj(μ) Dj(λ) = Nj(λ) Dj(μ)                                                (j_third: j(λ/(λ − 1)) = j(λ))
  completing the invariance of j under the six level-2 structures (with j_flip, j_inv of lang/LegendreJ).
    q_third, nj_third, dj_third, j_third
  Lean 4 core plus lang/LegendreJ; proofs by hand (lib_ring), no axioms.
-/
import lang.LegendreJ

namespace LegendreJ3

open DetChain LibRing LegendreJ

section
variable {R : Type} (K : CRing R)

theorem q_third (l m : R) (h : K.mul m (K.add l (K.neg K.one)) = l) :
    K.mul (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one))) (Q K m) = Q K l := by
  show K.mul (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one))) (K.add (K.add (K.mul m m) (K.neg m)) K.one)
    = K.add (K.add (K.mul l l) (K.neg l)) K.one
  have e : K.mul (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one))) (K.add (K.add (K.mul m m) (K.neg m)) K.one)
      = K.add (K.add (K.mul (K.mul m (K.add l (K.neg K.one))) (K.mul m (K.add l (K.neg K.one))))
          (K.neg (K.mul (K.mul m (K.add l (K.neg K.one))) (K.add l (K.neg K.one)))))
          (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one))) := by lib_ring
  rw [e, h]
  lib_ring

theorem nj_third (l m : R) (h : K.mul m (K.add l (K.neg K.one)) = l) :
    K.mul (K.mul (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))
      (K.mul (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one))) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))))
      (Nj K m) = Nj K l := by
  show K.mul (K.mul (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))
      (K.mul (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one))) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))))
      (K.mul (c256 K) (K.mul (Q K m) (K.mul (Q K m) (Q K m))))
    = K.mul (c256 K) (K.mul (Q K l) (K.mul (Q K l) (Q K l)))
  rw [← q_third K l m h]
  lib_ring

theorem dj_third (l m : R) (h : K.mul m (K.add l (K.neg K.one)) = l) :
    K.mul (K.mul (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))
      (K.mul (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one))) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))))
      (Dj K m) = Dj K l := by
  show K.mul (K.mul (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))
      (K.mul (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one))) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))))
      (K.mul (K.mul m m) (K.mul (K.add m (K.neg K.one)) (K.add m (K.neg K.one))))
    = K.mul (K.mul l l) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))
  have e : K.mul (K.mul (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))
      (K.mul (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one))) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))))
      (K.mul (K.mul m m) (K.mul (K.add m (K.neg K.one)) (K.add m (K.neg K.one))))
      = K.mul (K.mul (K.mul m (K.add l (K.neg K.one))) (K.mul m (K.add l (K.neg K.one))))
          (K.mul (K.mul (K.add (K.mul m (K.add l (K.neg K.one))) (K.neg (K.add l (K.neg K.one))))
              (K.add (K.mul m (K.add l (K.neg K.one))) (K.neg (K.add l (K.neg K.one)))))
            (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one)))) := by lib_ring
  rw [e, h]
  lib_ring

/-- **j(λ/(λ − 1)) = j(λ)** (cross-multiplied). -/
theorem j_third (l m : R) (h : K.mul m (K.add l (K.neg K.one)) = l) :
    K.mul (Nj K m) (Dj K l) = K.mul (Nj K l) (Dj K m) := by
  rw [← nj_third K l m h, ← dj_third K l m h]
  lib_ring

end

end LegendreJ3

#print axioms LegendreJ3.q_third
#print axioms LegendreJ3.nj_third
#print axioms LegendreJ3.dj_third
#print axioms LegendreJ3.j_third
