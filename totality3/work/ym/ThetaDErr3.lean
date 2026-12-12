/-
  ym/ThetaDErr3 — T45, G78m route (f), part 5f: the ε-part of the box error is small.
    derr_term  each box term: |(E_p (V_p − T_N))_ε| ≤ 2 Mn(N) y^{(N+1)²}
    derr       |Err′| ≤ (2N+1) · 2 Mn(N) y^{(N+1)²},  Err′ = (errD y N).2 of ThetaDeriv.dup_deriv
  The algebra runs over the dual numbers (V_low, V_high, tS_split hold in every CRing), then the ε-part is read off
  (sg_D, two_D, pw_eps, altT_D, snd_prod) and bounded by ThetaDErr2.dcore.
  Lean 4 core only, no axioms.
-/
import ym.ThetaDErr2

namespace ThetaDErr3

open YMChain LinkIntegral SU2Char HeatPair CgSplit ThetaDup2 ThetaDup3 ThetaDup4 ThetaDup5 DualNum ThetaDErr ThetaDErr2 ThetaDeriv

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem altT_ext (f g : Nat → R) (h : ∀ c, f c = g c) : ∀ n m, altT K f m n = altT K g m n
  | 0, _ => rfl
  | n + 1, m => by
    show K.add (f m) (K.neg (altT K f (m + 1) n)) = K.add (g m) (K.neg (altT K g (m + 1) n))
    rw [altT_ext f g h n (m + 1), h m]

theorem A1 (y : R) (m n : Nat) : altT K (fun c => (f2 (D K) (y, y) c).1) m n = altT K (f2 K y) m n :=
  altT_ext K _ _ (fun c => pw1 K y (2 * (c * c))) n m
theorem A2 (y : R) (m n : Nat) : altT K (fun c => (f2 (D K) (y, y) c).2) m n = altT K (f2d K y) m n :=
  altT_ext K _ _ (fun c => pw2 K y (2 * (c * c))) n m

/-- reading off the ε-part of E (−2σA) -/
theorem eps_form (y : R) (n0 W d : Nat) :
    ((D K).mul ((D K).mul (AltDiff.sg (D K) n0) (pwR (D K) (y, y) (2 * (d * d))))
      ((D K).neg ((D K).mul (AltDiff.two (D K)) ((D K).mul (AltDiff.sg (D K) (W + 1)) (altT (D K) (f2 (D K) (y, y)) (W + 1) d))))).2
    = K.neg (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (W + 1)) (K.mul (AltDiff.sg K n0)
        (K.add (K.mul (pwR K y (2 * (d * d))) (altT K (f2d K y) (W + 1) d))
          (K.mul (K.mul (cN K (2 * (d * d))) (pwR K y (2 * (d * d)))) (altT K (f2 K y) (W + 1) d)))))) := by
  rw [sg_D, sg_D, two_D, pw_eps, altT_D, A1, A2]
  refine (snd_prod K (K.mul (AltDiff.sg K n0) (pwR K y (2 * (d * d))))
    (K.add (K.mul (AltDiff.sg K n0) (K.mul (cN K (2 * (d * d))) (pwR K y (2 * (d * d))))) (K.mul K.zero (pwR K y (2 * (d * d)))))
    (AltDiff.two K) (AltDiff.sg K (W + 1)) (altT K (f2 K y) (W + 1) d) (altT K (f2d K y) (W + 1) d)).trans ?_
  generalize pwR K y (2 * (d * d)) = Y
  generalize cN K (2 * (d * d)) = c
  generalize altT K (f2 K y) (W + 1) d = a1
  generalize altT K (f2d K y) (W + 1) d = a2
  generalize AltDiff.sg K n0 = s0
  generalize AltDiff.sg K (W + 1) = s
  generalize AltDiff.two K = t
  lib_ring

/-- **one ε-part box term** -/
theorem derr_term (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (N p : Nat)
    (hp : p < 2 * N + 1) :
    O.le (K.neg (K.mul (AltDiff.two K) (K.mul (cN K (Mn N)) (pwR K y ((N + 1) * (N + 1))))))
      ((D K).mul (E (D K) (y, y) N p) ((D K).add (V (D K) (y, y) N p) ((D K).neg (AltDiff.tS (D K) (f2 (D K) (y, y)) N)))).2
    ∧ O.le ((D K).mul (E (D K) (y, y) N p) ((D K).add (V (D K) (y, y) N p) ((D K).neg (AltDiff.tS (D K) (f2 (D K) (y, y)) N)))).2
      (K.mul (AltDiff.two K) (K.mul (cN K (Mn N)) (pwR K y ((N + 1) * (N + 1))))) := by
  cases Nat.lt_or_ge p (N + 1) with
  | inl hlt =>
    match le_ex p N (Nat.le_of_lt_succ hlt) with
    | ⟨r, hr⟩ =>
      subst hr
      have hv : V (D K) (y, y) (p + r) p = AltDiff.tS (D K) (f2 (D K) (y, y)) p := V_low (D K) (y, y) p r
      have ht := tS_split (D K) (f2 (D K) (y, y)) p r
      have e : (D K).mul (E (D K) (y, y) (p + r) p)
            ((D K).add (V (D K) (y, y) (p + r) p) ((D K).neg (AltDiff.tS (D K) (f2 (D K) (y, y)) (p + r))))
          = (D K).mul ((D K).mul (AltDiff.sg (D K) (p + (p + r))) (pwR (D K) (y, y) (2 * (r * r))))
              ((D K).neg ((D K).mul (AltDiff.two (D K)) ((D K).mul (AltDiff.sg (D K) (p + 1)) (altT (D K) (f2 (D K) (y, y)) (p + 1) r)))) := by
        rw [hv, ht]
        show (D K).mul ((D K).mul (AltDiff.sg (D K) (p + (p + r))) (pwR (D K) (y, y) (2 * (dist p (p + r) * dist p (p + r))))) _ = _
        rw [dist_left]
        generalize AltDiff.tS (D K) (f2 (D K) (y, y)) p = T0
        generalize (D K).mul (AltDiff.sg (D K) (p + (p + r))) (pwR (D K) (y, y) (2 * (r * r))) = Ee
        generalize (D K).mul (AltDiff.two (D K)) ((D K).mul (AltDiff.sg (D K) (p + 1)) (altT (D K) (f2 (D K) (y, y)) (p + 1) r)) = Z
        lib_ring
      rw [e, eps_form, show p + r = r + p by lib_nat]
      exact dcore K O h1 y hy0 hy1 r p _
  | inr hge =>
    match le_ex (N + 1) p hge with
    | ⟨k, hk⟩ =>
      have hkN : k + 1 ≤ N := by
        have e1 : N + (k + 1) = p := by rw [hk]; lib_nat
        have e2 : N + (N + 1) = 2 * N + 1 := by lib_nat
        apply Nat.le_of_lt_succ
        apply Nat.lt_of_add_lt_add_left (n := N)
        rw [e1, e2]
        exact hp
      match le_ex (k + 1) N hkN with
      | ⟨W, hW⟩ =>
        subst hk
        subst hW
        have hp' : k + 1 + W + 1 + k = W + 2 * (k + 1) := by lib_nat
        have hN' : k + 1 + W = W + (k + 1) := by lib_nat
        rw [hp', hN']
        have hv : V (D K) (y, y) (W + (k + 1)) (W + 2 * (k + 1)) = AltDiff.tS (D K) (f2 (D K) (y, y)) W :=
          V_high (D K) (y, y) W (k + 1)
        have ht := tS_split (D K) (f2 (D K) (y, y)) W (k + 1)
        have e : (D K).mul (E (D K) (y, y) (W + (k + 1)) (W + 2 * (k + 1)))
              ((D K).add (V (D K) (y, y) (W + (k + 1)) (W + 2 * (k + 1)))
                ((D K).neg (AltDiff.tS (D K) (f2 (D K) (y, y)) (W + (k + 1)))))
            = (D K).mul ((D K).mul (AltDiff.sg (D K) (W + 2 * (k + 1) + (W + (k + 1)))) (pwR (D K) (y, y) (2 * ((k + 1) * (k + 1)))))
                ((D K).neg ((D K).mul (AltDiff.two (D K))
                  ((D K).mul (AltDiff.sg (D K) (W + 1)) (altT (D K) (f2 (D K) (y, y)) (W + 1) (k + 1))))) := by
          rw [hv, ht]
          show (D K).mul ((D K).mul (AltDiff.sg (D K) (W + 2 * (k + 1) + (W + (k + 1))))
            (pwR (D K) (y, y) (2 * (dist (W + 2 * (k + 1)) (W + (k + 1)) * dist (W + 2 * (k + 1)) (W + (k + 1)))))) _ = _
          have dd : dist (W + 2 * (k + 1)) (W + (k + 1)) = k + 1 := by
            rw [show W + 2 * (k + 1) = W + (k + 1) + (k + 1) by lib_nat, dist_right]
          rw [dd]
          generalize AltDiff.tS (D K) (f2 (D K) (y, y)) W = T0
          generalize (D K).mul (AltDiff.sg (D K) (W + 2 * (k + 1) + (W + (k + 1)))) (pwR (D K) (y, y) (2 * ((k + 1) * (k + 1)))) = Ee
          generalize (D K).mul (AltDiff.two (D K)) ((D K).mul (AltDiff.sg (D K) (W + 1)) (altT (D K) (f2 (D K) (y, y)) (W + 1) (k + 1))) = Z
          lib_ring
        rw [e, eps_form, show W + (k + 1) = k + 1 + W by lib_nat]
        exact dcore K O h1 y hy0 hy1 (k + 1) W _

/-- **the ε-part error is small**: |Err′| ≤ (2N+1)·2 Mn(N) y^{(N+1)²} -/
theorem derr (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (N : Nat) :
    O.le (K.neg (QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (K.mul (cN K (Mn N)) (pwR K y ((N + 1) * (N + 1))))) (2 * N + 1)))
      (errD K y N).2
    ∧ O.le (errD K y N).2
      (QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (K.mul (cN K (Mn N)) (pwR K y ((N + 1) * (N + 1))))) (2 * N + 1)) := by
  unfold errD
  rw [sumN_D]
  exact sumN_bnd K O _ _ (2 * N + 1) (fun p hp => derr_term K O h1 y hy0 hy1 N p hp)

end ThetaDErr3

#print axioms ThetaDErr3.altT_ext
#print axioms ThetaDErr3.A1
#print axioms ThetaDErr3.A2
#print axioms ThetaDErr3.eps_form
#print axioms ThetaDErr3.derr_term
#print axioms ThetaDErr3.derr
