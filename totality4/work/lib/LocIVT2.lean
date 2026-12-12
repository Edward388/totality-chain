/-
  lib/LocIVT2.lean — T46 shared library: the located intermediate value theorem (agent3 T45C-b5 (R3)).
  Archimedean ordered field with a sign test, 1 ≠ 0. A function is given by approximations fa n x with error
  eps n = c/2^n: across precisions |fa n x − fa m x| ≤ eps n + eps m, approximately L-Lipschitz and with slope at
  least k > 0 at each precision. If fa n a ≤ t + eps n and t − eps n ≤ fa n b (approximate f(a) ≤ t ≤ f(b)), then
  (all three only on [a, b]); θ_n := left end after n bisection steps on x ↦ fa n x − t is a Cauchy real in [a, b] with fa n θ_n → t.
    theta_close     k-estimate turned into |θ_m − θ_n| ≤ k⁻¹ Q (2⁻ⁿ + 2⁻ᵐ), Q = 7c + L(b − a)
    theta_cauchy    θ is Cauchy
    loc_ivt         ∃ θ Cauchy in [a, b] with fa n θ_n ≈ t
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LocIVT1

namespace LibLocIVT2
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibIVTRoot LibIVTBound LibGeomCauchy LibIVTFun LibLocIVT1

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)
  (sgn : R → Bool) (sgn_t : ∀ x, sgn x = true → P.nn x) (sgn_f : ∀ x, sgn x = false → P.nn (K.neg x))
  (fa : Nat → R → R) (t c L k a b : R)

/-- Precision-n error. -/
def epsC (n : Nat) : R := K.mul c (LibGeomCauchy.pw K (hv K P F) n)

/-- The approximate root at precision n. -/
def theta (n : Nat) : R := (stG K P F sgn (gt K fa t n) a b n).1

/-- The constant of the estimate. -/
def qC : R := K.add (K.mul (K.add (K.add c c) (K.add (K.add c c) (K.add (K.add c c) c))) K.one) (K.mul L (sub K b a))

section S
variable (hc0 : P.nn c) (hL0 : P.nn L) (hk0 : PosE K P k) (hab : le K P a b)
  (hk : ∀ n x y, le K P a x → le K P x y → le K P y b → le K P (K.mul k (sub K y x)) (K.add (sub K (fa n y) (fa n x)) (K.add (epsC K P F c n) (epsC K P F c n))))
  (hcr : ∀ n m x, le K P a x → le K P x b → le K P (fa n x) (K.add (fa m x) (K.add (epsC K P F c m) (epsC K P F c n))))
  (hlip : ∀ n x y, le K P a x → le K P x y → le K P y b →
    le K P (sub K (fa n y) (fa n x)) (K.add (K.mul L (sub K y x)) (K.add (epsC K P F c n) (epsC K P F c n))))
  (hA : ∀ n, le K P (fa n a) (K.add t (epsC K P F c n)))
  (hB : ∀ n, le K P (sub K t (epsC K P F c n)) (fa n b))

include h10 hc0 in
theorem eps_nn (n : Nat) : P.nn (epsC K P F c n) := P.nn_mul _ _ hc0 (pw_nn K P (hv_nn K P F h10) n)

include h10 hc0 hL0 hab in
theorem d_nn (n : Nat) : P.nn (K.add (K.add (epsC K P F c n) (K.add (epsC K P F c n) (epsC K P F c n)))
    (K.mul L (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n)))) :=
  P.nn_add _ _ (P.nn_add _ _ (eps_nn K P F h10 c hc0 n) (P.nn_add _ _ (eps_nn K P F h10 c hc0 n) (eps_nn K P F h10 c hc0 n)))
    (P.nn_mul _ _ hL0 (P.nn_mul _ _ hab (pw_nn K P (hv_nn K P F h10) n)))

theorem bnd_eq (n m : Nat) :
    bnd K (epsC K P F c n) (epsC K P F c m)
      (K.add (K.add (epsC K P F c n) (K.add (epsC K P F c n) (epsC K P F c n))) (K.mul L (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n))))
      (K.add (K.add (epsC K P F c m) (K.add (epsC K P F c m) (epsC K P F c m))) (K.mul L (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) m))))
      (epsC K P F c n) (epsC K P F c m)
    = K.mul (qC K c L a b) (K.add (LibGeomCauchy.pw K (hv K P F) n) (LibGeomCauchy.pw K (hv K P F) m)) := by
  unfold bnd epsC qC; lib_ring

include h10 sgn_t sgn_f hc0 hL0 hk0 hab hk hcr hlip hA hB in
/-- **|θ_m − θ_n| ≤ k⁻¹ Q (2⁻ⁿ + 2⁻ᵐ).** -/
theorem theta_close (n m : Nat) :
    le K P (sub K (theta K P F sgn fa t a b m) (theta K P F sgn fa t a b n))
      (K.mul (F.inv k) (K.mul (qC K c L a b) (K.add (LibGeomCauchy.pw K (hv K P F) n) (LibGeomCauchy.pw K (hv K P F) m)))) ∧
    le K P (sub K (theta K P F sgn fa t a b n) (theta K P F sgn fa t a b m))
      (K.mul (F.inv k) (K.mul (qC K c L a b) (K.add (LibGeomCauchy.pw K (hv K P F) n) (LibGeomCauchy.pw K (hv K P F) m)))) := by
  have inN := stG_in K P F h10 sgn (gt K fa t n) a b hab n
  have inM := stG_in K P F h10 sgn (gt K fa t m) a b hab m
  have two := loc_two K P sgn sgn_t sgn_f fa (epsC K P F c) t k a b hk0.1 n m (theta K P F sgn fa t a b n) (theta K P F sgn fa t a b m)
    (epsC K P F c n) (epsC K P F c m) _ _ hk hcr (eps_nn K P F h10 c hc0 n) (eps_nn K P F h10 c hc0 m)
    (d_nn K P F h10 c L a b hc0 hL0 hab n) (d_nn K P F h10 c L a b hc0 hL0 hab m) (eps_nn K P F h10 c hc0 n) (eps_nn K P F h10 c hc0 m)
    (loc_upper K P F sgn sgn_t sgn_f fa (epsC K P F c) t n a b (hA n) (eps_nn K P F h10 c hc0 n) n)
    (loc_lower_a K P F h10 sgn sgn_t sgn_f fa (epsC K P F c) t L n a b hab (hlip n) (hB n) (eps_nn K P F h10 c hc0 n) n)
    (loc_upper K P F sgn sgn_t sgn_f fa (epsC K P F c) t m a b (hA m) (eps_nn K P F h10 c hc0 m) m)
    (loc_lower_a K P F h10 sgn sgn_t sgn_f fa (epsC K P F c) t L m a b hab (hlip m) (hB m) (eps_nn K P F h10 c hc0 m) m)
    inN.1 (le_trans K P inN.2.1 inN.2.2) inM.1 (le_trans K P inM.2.1 inM.2.2)
  rw [bnd_eq] at two
  have hi : P.nn (F.inv k) := LibOF.nn_inv K P F _ hk0.1 hk0.2
  have hki := F.mul_inv k hk0.2
  have e1 : ∀ z, K.mul (F.inv k) (K.mul k z) = z := fun z => by lib_lc K [hki] [z]
  constructor
  · have := le_mul_left K P hi two.1; rw [e1] at this; exact this
  · have := le_mul_left K P hi two.2; rw [e1] at this; exact this

include hc0 hL0 hab in
theorem q_nn : P.nn (qC K c L a b) := by
  unfold qC
  exact P.nn_add _ _ (P.nn_mul _ _ (P.nn_add _ _ (P.nn_add _ _ hc0 hc0) (P.nn_add _ _ (P.nn_add _ _ hc0 hc0)
    (P.nn_add _ _ (P.nn_add _ _ hc0 hc0) hc0))) (LibOF.nn_one K P)) (P.nn_mul _ _ hL0 hab)

include h10 sgn_t sgn_f hc0 hL0 hk0 hab hk hcr hlip hA hB in
/-- **θ is Cauchy.** -/
theorem theta_cauchy (arch : ∀ x, ∃ n, le K P x (castN K n)) : Cauchy K P (theta K P F sgn fa t a b) := fun e he => by
  have hh := hv_nn K P F h10
  have h2 := hv_two K P F h10
  have hi : P.nn (F.inv k) := LibOF.nn_inv K P F _ hk0.1 hk0.2
  have hD : P.nn (K.mul (two K) (K.mul (F.inv k) (qC K c L a b))) :=
    P.nn_mul _ _ (nn_two K P) (P.nn_mul _ _ hi (q_nn K P c L a b hc0 hL0 hab))
  obtain ⟨N, hN⟩ := pw_small K P F h10 arch _ hD he
  refine ⟨N, fun m n hm hn => ?_⟩
  have tc := theta_close K P F h10 sgn sgn_t sgn_f fa t c L k a b hc0 hL0 hk0 hab hk hcr hlip hA hB n m
  have hX : K.mul (F.inv k) (K.mul (qC K c L a b) (K.add (LibGeomCauchy.pw K (hv K P F) n) (LibGeomCauchy.pw K (hv K P F) m)))
      = K.add (K.mul (hv K P F) (K.mul (K.mul (two K) (K.mul (F.inv k) (qC K c L a b))) (LibGeomCauchy.pw K (hv K P F) n)))
          (K.mul (hv K P F) (K.mul (K.mul (two K) (K.mul (F.inv k) (qC K c L a b))) (LibGeomCauchy.pw K (hv K P F) m))) := by
    lib_lc K [h2] [K.neg (K.mul (F.inv k) (K.mul (qC K c L a b) (K.add (LibGeomCauchy.pw K (hv K P F) n) (LibGeomCauchy.pw K (hv K P F) m))))]
  have he2 : K.add (K.mul (hv K P F) e) (K.mul (hv K P F) e) = e := by
    have q := hv_hv K P F h10
    lib_lc K [q] [e]
  have hle : le K P (K.mul (F.inv k) (K.mul (qC K c L a b) (K.add (LibGeomCauchy.pw K (hv K P F) n) (LibGeomCauchy.pw K (hv K P F) m)))) e := by
    rw [hX]
    have := le_add2 K P (le_mul_left K P hh (hN n hn)) (le_mul_left K P hh (hN m hm))
    rw [he2] at this; exact this
  exact ⟨le_trans K P tc.1 hle, le_trans K P tc.2 hle⟩

include h10 sgn_t sgn_f hc0 hL0 hab hlip hA hB in
/-- **fa n θ_n → t.** -/
theorem theta_value (arch : ∀ x, ∃ n, le K P x (castN K n)) :
    Eqv K P (fun n => fa n (theta K P F sgn fa t a b n)) (constS t) := fun e he => by
  have hh := hv_nn K P F h10
  obtain ⟨N, hN⟩ := pw_small K P F h10 arch _ (q_nn K P c L a b hc0 hL0 hab) he
  refine ⟨N, fun n hn => ?_⟩
  have hp := pw_nn K P hh n
  have U := loc_upper K P F sgn sgn_t sgn_f fa (epsC K P F c) t n a b (hA n) (eps_nn K P F h10 c hc0 n) n
  have Lo := loc_lower_a K P F h10 sgn sgn_t sgn_f fa (epsC K P F c) t L n a b hab (hlip n) (hB n) (eps_nn K P F h10 c hc0 n) n
  have U' : P.nn (sub K (K.add t (epsC K P F c n)) (fa n (theta K P F sgn fa t a b n))) := U
  have Lo' : P.nn (sub K (fa n (theta K P F sgn fa t a b n)) (sub K t (K.add (K.add (epsC K P F c n)
      (K.add (epsC K P F c n) (epsC K P F c n))) (K.mul L (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n)))))) := Lo
  have Q := hN n hn
  have Q' : P.nn (sub K e (K.mul (qC K c L a b) (LibGeomCauchy.pw K (hv K P F) n))) := Q
  have c6 : P.nn (K.add (K.add c c) (K.add (K.add c c) (K.add c c))) :=
    P.nn_add _ _ (P.nn_add _ _ hc0 hc0) (P.nn_add _ _ (P.nn_add _ _ hc0 hc0) (P.nn_add _ _ hc0 hc0))
  have c4 : P.nn (K.add (K.add c c) (K.add c c)) := P.nn_add _ _ (P.nn_add _ _ hc0 hc0) (P.nn_add _ _ hc0 hc0)
  have hw : P.nn (K.mul L (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n))) := P.nn_mul _ _ hL0 (P.nn_mul _ _ hab hp)
  constructor
  · show P.nn (sub K e (sub K (fa n (theta K P F sgn fa t a b n)) t))
    rw [show sub K e (sub K (fa n (theta K P F sgn fa t a b n)) t)
      = K.add (K.add (sub K e (K.mul (qC K c L a b) (LibGeomCauchy.pw K (hv K P F) n)))
          (sub K (K.add t (epsC K P F c n)) (fa n (theta K P F sgn fa t a b n))))
          (K.add (K.mul (K.add (K.add c c) (K.add (K.add c c) (K.add c c))) (LibGeomCauchy.pw K (hv K P F) n))
            (K.mul L (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n)))) by unfold sub qC epsC; lib_ring]
    exact P.nn_add _ _ (P.nn_add _ _ Q' U') (P.nn_add _ _ (P.nn_mul _ _ c6 hp) hw)
  · show P.nn (sub K e (sub K t (fa n (theta K P F sgn fa t a b n))))
    rw [show sub K e (sub K t (fa n (theta K P F sgn fa t a b n)))
      = K.add (K.add (sub K e (K.mul (qC K c L a b) (LibGeomCauchy.pw K (hv K P F) n)))
          (sub K (fa n (theta K P F sgn fa t a b n)) (sub K t (K.add (K.add (epsC K P F c n)
            (K.add (epsC K P F c n) (epsC K P F c n))) (K.mul L (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n)))))))
          (K.mul (K.add (K.add c c) (K.add c c)) (LibGeomCauchy.pw K (hv K P F) n)) by unfold sub qC epsC; lib_ring]
    exact P.nn_add _ _ (P.nn_add _ _ Q' Lo') (P.nn_mul _ _ c4 hp)

include h10 sgn_t sgn_f hc0 hL0 hk0 hab hk hcr hlip hA hB in
/-- **Located intermediate value theorem.** -/
theorem loc_ivt (arch : ∀ x, ∃ n, le K P x (castN K n)) :
    ∃ θ : CR K P, Eqv K P (fun n => fa n (θ.1 n)) (constS t) ∧ ∀ n, le K P a (θ.1 n) ∧ le K P (θ.1 n) b :=
  ⟨⟨theta K P F sgn fa t a b, theta_cauchy K P F h10 sgn sgn_t sgn_f fa t c L k a b hc0 hL0 hk0 hab hk hcr hlip hA hB arch⟩,
   theta_value K P F h10 sgn sgn_t sgn_f fa t c L a b hc0 hL0 hab hlip hA hB arch,
   fun n => ⟨(stG_in K P F h10 sgn (gt K fa t n) a b hab n).1,
     le_trans K P (stG_in K P F h10 sgn (gt K fa t n) a b hab n).2.1 (stG_in K P F h10 sgn (gt K fa t n) a b hab n).2.2⟩⟩

end S
end LibLocIVT2

#print axioms LibLocIVT2.eps_nn
#print axioms LibLocIVT2.d_nn
#print axioms LibLocIVT2.bnd_eq
#print axioms LibLocIVT2.theta_close
#print axioms LibLocIVT2.q_nn
#print axioms LibLocIVT2.theta_cauchy
#print axioms LibLocIVT2.theta_value
#print axioms LibLocIVT2.loc_ivt
