/-
  ym/HeatFac — T45, G78m route (f), part 6d(b): the heat-product coefficient factorises into outer Gaussian tails
  and inner window sums:
    Σ_e μ_e Σ_{t<K} (x_t − y_e) u_t v_e = (Σ_t x_t u_t)(Σ_e μ_e v_e) − (Σ_t u_t)(Σ_e μ_e y_e v_e),
  and wgt(M, D) = (M² − D²) Q^{M²} Q^{D²}.  With x_t = M_t², u_t = Q^{M_t²}, y_e = D_e², v_e = Q^{D_e²}:
    4q² c_n = A_n W₀(n) − B_n W₂(n),   A_n = Σ_t M_t² Q^{M_t²}, B_n = Σ_t Q^{M_t²}, W_k = Σ_{|d|≤n, d≡n} d^k Q^{d²}.
  Lean 4 core only, no axioms.
-/
import ym.HeatWin
import ym.GKS

namespace HeatFac

open YMChain LinkIntegral SU2Char HeatR

variable {R : Type} (K : DetChain.CRing R)

theorem sumN_neg (f : Nat → R) : ∀ n, QBinom.sumN K (fun i => K.neg (f i)) n = K.neg (QBinom.sumN K f n)
  | 0 => by show K.zero = K.neg K.zero; lib_ring
  | n + 1 => by
    show K.add (QBinom.sumN K (fun i => K.neg (f i)) n) (K.neg (f n)) = K.neg (K.add (QBinom.sumN K f n) (f n))
    rw [sumN_neg f n]
    generalize QBinom.sumN K f n = S; generalize f n = a
    lib_ring

/-- **factorisation of a separable double sum** -/
theorem fac (m y v x u : Nat → R) (E T : Nat) :
    QBinom.sumN K (fun e => K.mul (m e)
        (QBinom.sumN K (fun t => K.mul (K.add (x t) (K.neg (y e))) (K.mul (u t) (v e))) T)) E
      = K.add (K.mul (QBinom.sumN K (fun t => K.mul (x t) (u t)) T) (QBinom.sumN K (fun e => K.mul (m e) (v e)) E))
          (K.neg (K.mul (QBinom.sumN K u T) (QBinom.sumN K (fun e => K.mul (m e) (K.mul (y e) (v e))) E))) := by
  have inner : ∀ e, QBinom.sumN K (fun t => K.mul (K.add (x t) (K.neg (y e))) (K.mul (u t) (v e))) T
      = K.add (K.mul (QBinom.sumN K (fun t => K.mul (x t) (u t)) T) (v e))
          (K.neg (K.mul (QBinom.sumN K u T) (K.mul (y e) (v e)))) := by
    intro e
    rw [QBinom.sumN_ext K _ (fun t => K.add (K.mul (K.mul (x t) (u t)) (v e)) (K.neg (K.mul (u t) (K.mul (y e) (v e)))))
        (fun t => by generalize x t = a; generalize u t = b; generalize y e = c; generalize v e = d; lib_ring) T,
      QBinom.sumN_add, sumN_neg, ThetaDup5.sumN_mulc, ThetaDup5.sumN_mulc]
  rw [QBinom.sumN_ext K _ (fun e => K.add (K.mul (QBinom.sumN K (fun t => K.mul (x t) (u t)) T) (K.mul (m e) (v e)))
      (K.neg (K.mul (QBinom.sumN K u T) (K.mul (m e) (K.mul (y e) (v e))))))
      (fun e => by
        rw [inner e]
        generalize QBinom.sumN K (fun t => K.mul (x t) (u t)) T = X; generalize QBinom.sumN K u T = U
        generalize m e = a; generalize y e = c; generalize v e = d; lib_ring) E,
    QBinom.sumN_add, sumN_neg, QBinom.sumN_mul, QBinom.sumN_mul]

/-- the pair weight separates -/
theorem wgt_sep (Q : R) (M D : Nat) :
    wgt K Q M D = K.mul (K.add (cN K (M * M)) (K.neg (cN K (D * D)))) (K.mul (pwR K Q (M * M)) (pwR K Q (D * D))) := by
  show K.mul _ (pwR K Q (M * M + D * D)) = _
  rw [GKS.pwR_add]

end HeatFac

#print axioms HeatFac.sumN_neg
#print axioms HeatFac.fac
#print axioms HeatFac.wgt_sep
