/-
  lib/PaLogDer.lean — T46 shared library: the logarithmic derivative of local factors, i.e. series of the Adams sums
  p_k = a^k + b^k (lib/ChiStepJ.pa; local von Mangoldt coefficients).
    pa_stepj      p_(m+2j) = p_j p_(m+j) − d^j p_m
    logder        (1 − tX + dX^2) Σ_(k<n+2) p_(k+1) X^k = t − 2dX − p_(n+3) X^(n+2) + d p_(n+2) X^(n+3)
    logder_j      Q_j(X) Σ_(k<n+2) p_(j(k+1)) X^k = p_j − 2 d^j X − (tail),  Q_j = 1 − p_j X + d^j X^2
    logder_dl     |t| ≤ 2σ, X ≥ 0, r = σX  ⇒  |E(X) Σ_(k<n+2) p_(k+1) X^k − (t − 2σ^2 X)| ≤ 2σ r^(n+2) + 2σ r^(n+3)
    qlogder_dl    over Q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymEulerLow

namespace LibPaLogDer
open DetChain YMChain LibORingBnd LibORingGeo LibRing LibChiStepJ LibChiRamLin LibChiEvenOdd

section
variable {R : Type} (K : DetChain.CRing R)

theorem pa_stepj2 (t d : R) : ∀ j, And
    (∀ m, pa K t d (m + 2 * j) = K.add (K.mul (pa K t d j) (pa K t d (m + j))) (K.neg (K.mul (LibRing.pw K d j) (pa K t d m))))
    (∀ m, pa K t d (m + 2 * (j + 1)) = K.add (K.mul (pa K t d (j + 1)) (pa K t d (m + (j + 1)))) (K.neg (K.mul (LibRing.pw K d (j + 1)) (pa K t d m))))
  | 0 => ⟨fun m => by
      show pa K t d m = K.add (K.mul (K.add K.one K.one) (pa K t d m)) (K.neg (K.mul K.one (pa K t d m)))
      lib_ring,
    fun m => by
      show pa K t d (m + 2) = K.add (K.mul t (pa K t d (m + 1))) (K.neg (K.mul (K.mul K.one d) (pa K t d m)))
      rw [pa_rec]; lib_ring⟩
  | j + 1 => by
    have ih := pa_stepj2 t d j
    refine ⟨ih.2, fun m => ?_⟩
    have a1 := ih.2 (m + 1)
    have a0 := ih.1 (m + 2)
    rw [show m + 1 + 2 * (j + 1) = m + 2 * j + 2 + 1 by lib_nat, show m + 1 + (j + 1) = m + (j + 1 + 1) by lib_nat] at a1
    rw [show m + 2 + 2 * j = m + 2 * j + 2 by lib_nat, show m + 2 + j = m + (j + 1 + 1) by lib_nat] at a0
    rw [show m + 2 * (j + 1 + 1) = (m + 2 * j + 2) + 2 by lib_nat, pa_rec, a1, a0, pa_rec K t d j, pa_rec K t d m]
    show K.add (K.mul t (K.add (K.mul (pa K t d (j + 1)) (pa K t d (m + (j + 1 + 1))))
        (K.neg (K.mul (K.mul (LibRing.pw K d j) d) (pa K t d (m + 1))))))
      (K.neg (K.mul d (K.add (K.mul (pa K t d j) (pa K t d (m + (j + 1 + 1))))
        (K.neg (K.mul (LibRing.pw K d j) (K.add (K.mul t (pa K t d (m + 1))) (K.neg (K.mul d (pa K t d m)))))))))
      = K.add (K.mul (K.add (K.mul t (pa K t d (j + 1))) (K.neg (K.mul d (pa K t d j)))) (pa K t d (m + (j + 1 + 1))))
        (K.neg (K.mul (K.mul (K.mul (LibRing.pw K d j) d) d) (pa K t d m)))
    generalize pa K t d (m + (j + 1 + 1)) = c; generalize pa K t d (m + 1) = c1; generalize pa K t d m = c0
    generalize pa K t d (j + 1) = q1; generalize pa K t d j = q0; generalize LibRing.pw K d j = D
    lib_ring

/-- **The j-step recurrence for Adams sums.** -/
theorem pa_stepj (t d : R) (j m : Nat) : pa K t d (m + 2 * j)
    = K.add (K.mul (pa K t d j) (pa K t d (m + j))) (K.neg (K.mul (LibRing.pw K d j) (pa K t d m))) :=
  (pa_stepj2 K t d j).1 m

/-- **Logarithmic derivative of the local factor.** -/
theorem logder (t d X : R) (n : Nat) :
    K.mul (Q2 K t d X) (sN K (LibRSChiSq.ws K (fun k => pa K t d (k + 1)) X) (n + 2))
      = K.add (K.add (K.add t (K.neg (K.mul (K.add d d) X))) (K.neg (K.mul (pa K t d (n + 3)) (LibRing.pw K X (n + 2)))))
          (K.mul (K.mul d (pa K t d (n + 2))) (LibRing.pw K X (n + 3))) := by
  rw [rec2_sum K t d X (fun k => pa K t d (k + 1)) (fun m => pa_rec K t d (m + 1)) n]
  show K.add (K.add (K.add (pa K t d 1) (K.mul (K.add (pa K t d 2) (K.neg (K.mul t (pa K t d 1)))) X)) _) _ = _
  rw [pa_two]
  show K.add (K.add (K.add t (K.mul (K.add (K.add (K.mul t t) (K.neg (K.add d d))) (K.neg (K.mul t t))) X)) _) _ = _
  generalize pa K t d (n + 3) = a; generalize pa K t d (n + 2) = b
  lib_ring

/-- **Residue classes of the logarithmic derivative.** -/
theorem logder_j (t d X : R) (j n : Nat) :
    K.mul (Q2 K (pa K t d j) (LibRing.pw K d j) X) (sN K (LibRSChiSq.ws K (fun k => pa K t d (j * (k + 1))) X) (n + 2))
      = K.add (K.add (K.add (pa K t d j) (K.neg (K.mul (K.add (LibRing.pw K d j) (LibRing.pw K d j)) X)))
          (K.neg (K.mul (pa K t d (j * (n + 3))) (LibRing.pw K X (n + 2)))))
        (K.mul (K.mul (LibRing.pw K d j) (pa K t d (j * (n + 2)))) (LibRing.pw K X (n + 3))) := by
  have hw : ∀ m, pa K t d (j * (m + 2 + 1)) = K.add (K.mul (pa K t d j) (pa K t d (j * (m + 1 + 1))))
      (K.neg (K.mul (LibRing.pw K d j) (pa K t d (j * (m + 1))))) := by
    intro m
    rw [show j * (m + 2 + 1) = j * (m + 1) + 2 * j by lib_nat, show j * (m + 1 + 1) = j * (m + 1) + j by lib_nat]
    exact pa_stepj K t d j (j * (m + 1))
  rw [rec2_sum K _ _ X (fun k => pa K t d (j * (k + 1))) hw n]
  show K.add (K.add (K.add (pa K t d (j * (0 + 1))) (K.mul (K.add (pa K t d (j * (1 + 1))) (K.neg (K.mul (pa K t d j) (pa K t d (j * (0 + 1)))))) X)) _) _ = _
  have e1 : j * (0 + 1) = j := by lib_nat
  have e2 : pa K t d (j * (1 + 1)) = K.add (K.mul (pa K t d j) (pa K t d j)) (K.neg (K.add (LibRing.pw K d j) (LibRing.pw K d j))) := by
    rw [show j * (1 + 1) = 2 * j by lib_nat]; exact LibChiRamanujan.pa_dbl K t d j
  rw [e1, e2]
  show _ = K.add (K.add _ (K.neg (K.mul (pa K t d (j * (n + 2 + 1))) (LibRing.pw K X (n + 2))))) (K.mul (K.mul (LibRing.pw K d j) (pa K t d (j * (n + 1 + 1)))) (LibRing.pw K X (n + 3)))
  generalize pa K t d (j * (n + 2 + 1)) = a; generalize pa K t d (j * (n + 1 + 1)) = b
  generalize pa K t d j = P; generalize LibRing.pw K d j = D
  lib_ring
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **Tail of the logarithmic derivative under the Deligne bound.** -/
theorem logder_dl (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (σ t X : R) (hσ : O.le K.zero σ) (ht : Bnd K O (K.add σ σ) t)
    (hX : O.le K.zero X) (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O (K.add (K.mul (K.add σ σ) (LibRing.pw K (K.mul σ X) (n + 2))) (K.mul (K.add σ σ) (LibRing.pw K (K.mul σ X) (n + 3))))
      (K.add (K.mul (Q2 K t (K.mul σ σ) X) (sN K (LibRSChiSq.ws K (fun k => pa K t (K.mul σ σ) (k + 1)) X) (n + 2)))
        (K.neg (K.add t (K.neg (K.mul (K.add (K.mul σ σ) (K.mul σ σ)) X))))) := by
  rw [logder]
  have g1 := bnd_scale K O (pow_nn K O X hX h01 (n + 2)) (pa_lin K O hdec σ t hσ ht h01 (n + 2))
  have g0 := bnd_scale K O (O.mul_nonneg _ _ hσ hσ) (bnd_scale K O (pow_nn K O X hX h01 (n + 3)) (pa_lin K O hdec σ t hσ ht h01 (n + 1)))
  have h := bnd_add K O (bnd_neg K O g1) g0
  have e1 : K.add (K.mul (LibRing.pw K X (n + 2)) (K.add (LibRing.pw K σ (n + 2 + 1)) (LibRing.pw K σ (n + 2 + 1))))
      (K.mul (K.mul σ σ) (K.mul (LibRing.pw K X (n + 3)) (K.add (LibRing.pw K σ (n + 1 + 1)) (LibRing.pw K σ (n + 1 + 1)))))
      = K.add (K.mul (K.add σ σ) (LibRing.pw K (K.mul σ X) (n + 2))) (K.mul (K.add σ σ) (LibRing.pw K (K.mul σ X) (n + 3))) := by
    rw [LibORingRecGeo.pw_mul, LibORingRecGeo.pw_mul]
    show K.add (K.mul (LibRing.pw K X (n + 2)) (K.add (K.mul (LibRing.pw K σ (n + 2)) σ) (K.mul (LibRing.pw K σ (n + 2)) σ)))
      (K.mul (K.mul σ σ) (K.mul (K.mul (LibRing.pw K X (n + 2)) X) (K.add (LibRing.pw K σ (n + 2)) (LibRing.pw K σ (n + 2)))))
      = K.add (K.mul (K.add σ σ) (K.mul (LibRing.pw K σ (n + 2)) (LibRing.pw K X (n + 2))))
        (K.mul (K.add σ σ) (K.mul (K.mul (LibRing.pw K σ (n + 2)) σ) (K.mul (LibRing.pw K X (n + 2)) X)))
    generalize LibRing.pw K X (n + 2) = P; generalize LibRing.pw K σ (n + 2) = S
    lib_ring
  have e2 : K.add (K.neg (K.mul (LibRing.pw K X (n + 2)) (pa K t (K.mul σ σ) (n + 2 + 1))))
      (K.mul (K.mul σ σ) (K.mul (LibRing.pw K X (n + 3)) (pa K t (K.mul σ σ) (n + 1 + 1))))
      = K.add (K.add (K.add (K.add t (K.neg (K.mul (K.add (K.mul σ σ) (K.mul σ σ)) X)))
          (K.neg (K.mul (pa K t (K.mul σ σ) (n + 3)) (LibRing.pw K X (n + 2)))))
          (K.mul (K.mul (K.mul σ σ) (pa K t (K.mul σ σ) (n + 2))) (LibRing.pw K X (n + 3))))
        (K.neg (K.add t (K.neg (K.mul (K.add (K.mul σ σ) (K.mul σ σ)) X)))) := by
    show K.add (K.neg (K.mul (LibRing.pw K X (n + 2)) (pa K t (K.mul σ σ) (n + 3))))
      (K.mul (K.mul σ σ) (K.mul (LibRing.pw K X (n + 3)) (pa K t (K.mul σ σ) (n + 2)))) = _
    lib_ring
  rw [e1, e2] at h; exact h
end

open LibRat LibRatORing in
theorem qlogder_dl (σ t X : Q) (hσ : ratO.le ratR.zero σ) (ht : Bnd ratR ratO (ratR.add σ σ) t) (hX : ratO.le ratR.zero X) (n : Nat) :
    Bnd ratR ratO (ratR.add (ratR.mul (ratR.add σ σ) (LibRing.pw ratR (ratR.mul σ X) (n + 2))) (ratR.mul (ratR.add σ σ) (LibRing.pw ratR (ratR.mul σ X) (n + 3))))
      (ratR.add (ratR.mul (Q2 ratR t (ratR.mul σ σ) X) (sN ratR (LibRSChiSq.ws ratR (fun k => pa ratR t (ratR.mul σ σ) (k + 1)) X) (n + 2)))
        (ratR.neg (ratR.add t (ratR.neg (ratR.mul (ratR.add (ratR.mul σ σ) (ratR.mul σ σ)) X))))) :=
  logder_dl ratR ratO rat_dec σ t X hσ ht hX LibQBnd.q01 n

end LibPaLogDer

#print axioms LibPaLogDer.pa_stepj2
#print axioms LibPaLogDer.pa_stepj
#print axioms LibPaLogDer.logder
#print axioms LibPaLogDer.logder_j
#print axioms LibPaLogDer.logder_dl
#print axioms LibPaLogDer.qlogder_dl
