/-
  lib/LocIVTSeq.lean — T46 shared library: the located intermediate value theorem with a real target
  (agent3 T45C-b5: the target s of an angle is itself a Cauchy real, not a fixed field element).
  The target is a sequence τ with |τ_n − τ_m| ≤ c'2^-n + c'2^-m; apply LocIVT2 to fa n x − τ n with target 0.
    eps_add       epsC (c + c') n = epsC c n + epsC c' n
    loc_ivt_seq   fa n a ≤ τ n + eps n, τ n − eps n ≤ fa n b (and the LocIVT2 hypotheses on fa)
                  ⇒ ∃ θ Cauchy in [a, b] with fa n θ_n ≈ τ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LocIVT2

namespace LibLocIVTSeq
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibIVTRoot LibGeomCauchy LibIVTFun LibLocIVT1 LibLocIVT2

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)
  (sgn : R → Bool) (sgn_t : ∀ x, sgn x = true → P.nn x) (sgn_f : ∀ x, sgn x = false → P.nn (K.neg x))
  (fa : Nat → R → R) (τ : Nat → R) (c c' L k a b : R)

theorem eps_add (n : Nat) : epsC K P F (K.add c c') n = K.add (epsC K P F c n) (epsC K P F c' n) := by
  unfold epsC; lib_ring

section S
variable (hc0 : P.nn c) (hc1 : P.nn c') (hL0 : P.nn L) (hk0 : PosE K P k) (hab : le K P a b)
  (hk : ∀ n x y, le K P a x → le K P x y → le K P y b → le K P (K.mul k (sub K y x)) (K.add (sub K (fa n y) (fa n x)) (K.add (epsC K P F c n) (epsC K P F c n))))
  (hcr : ∀ n m x, le K P a x → le K P x b → le K P (fa n x) (K.add (fa m x) (K.add (epsC K P F c m) (epsC K P F c n))))
  (hlip : ∀ n x y, le K P a x → le K P x y → le K P y b →
    le K P (sub K (fa n y) (fa n x)) (K.add (K.mul L (sub K y x)) (K.add (epsC K P F c n) (epsC K P F c n))))
  (hτ : ∀ n m, le K P (τ n) (K.add (τ m) (K.add (epsC K P F c' m) (epsC K P F c' n))))
  (hA : ∀ n, le K P (fa n a) (K.add (τ n) (epsC K P F c n)))
  (hB : ∀ n, le K P (sub K (τ n) (epsC K P F c n)) (fa n b))

include h10 sgn_t sgn_f hc0 hc1 hL0 hk0 hab hk hcr hlip hτ hA hB in
theorem loc_ivt_seq (arch : ∀ x, ∃ n, le K P x (castN K n)) :
    ∃ θ : CR K P, Eqv K P (fun n => fa n (θ.1 n)) τ ∧ ∀ n, le K P a (θ.1 n) ∧ le K P (θ.1 n) b := by
  have e1 : ∀ n, P.nn (epsC K P F c' n) := fun n => eps_nn K P F h10 c' hc1 n
  have hcc : P.nn (K.add c c') := P.nn_add _ _ hc0 hc1
  obtain ⟨θ, hθ, hab'⟩ := loc_ivt K P F h10 sgn sgn_t sgn_f (fun n x => sub K (fa n x) (τ n)) K.zero (K.add c c') L k a b
    hcc hL0 hk0 hab
    (fun n x y hax hxy hyb => by
      have h := hk n x y hax hxy hyb
      show P.nn (sub K (K.add (sub K (sub K (fa n y) (τ n)) (sub K (fa n x) (τ n)))
        (K.add (epsC K P F (K.add c c') n) (epsC K P F (K.add c c') n))) (K.mul k (sub K y x)))
      rw [eps_add, show sub K (K.add (sub K (sub K (fa n y) (τ n)) (sub K (fa n x) (τ n)))
        (K.add (K.add (epsC K P F c n) (epsC K P F c' n)) (K.add (epsC K P F c n) (epsC K P F c' n)))) (K.mul k (sub K y x))
        = K.add (sub K (K.add (sub K (fa n y) (fa n x)) (K.add (epsC K P F c n) (epsC K P F c n))) (K.mul k (sub K y x)))
          (K.add (epsC K P F c' n) (epsC K P F c' n)) by unfold sub; lib_ring]
      exact P.nn_add _ _ h (P.nn_add _ _ (e1 n) (e1 n)))
    (fun n m x hax hxb => by
      have h := hcr n m x hax hxb
      have h' := hτ m n
      show P.nn (sub K (K.add (sub K (fa m x) (τ m)) (K.add (epsC K P F (K.add c c') m) (epsC K P F (K.add c c') n)))
        (sub K (fa n x) (τ n)))
      rw [eps_add, eps_add, show sub K (K.add (sub K (fa m x) (τ m))
        (K.add (K.add (epsC K P F c m) (epsC K P F c' m)) (K.add (epsC K P F c n) (epsC K P F c' n))))
        (sub K (fa n x) (τ n))
        = K.add (sub K (K.add (fa m x) (K.add (epsC K P F c m) (epsC K P F c n))) (fa n x))
          (sub K (K.add (τ n) (K.add (epsC K P F c' n) (epsC K P F c' m))) (τ m)) by unfold sub; lib_ring]
      exact P.nn_add _ _ h h')
    (fun n x y hax hxy hyb => by
      have h := hlip n x y hax hxy hyb
      show P.nn (sub K (K.add (K.mul L (sub K y x)) (K.add (epsC K P F (K.add c c') n) (epsC K P F (K.add c c') n)))
        (sub K (sub K (fa n y) (τ n)) (sub K (fa n x) (τ n))))
      rw [eps_add, show sub K (K.add (K.mul L (sub K y x))
        (K.add (K.add (epsC K P F c n) (epsC K P F c' n)) (K.add (epsC K P F c n) (epsC K P F c' n))))
        (sub K (sub K (fa n y) (τ n)) (sub K (fa n x) (τ n)))
        = K.add (sub K (K.add (K.mul L (sub K y x)) (K.add (epsC K P F c n) (epsC K P F c n))) (sub K (fa n y) (fa n x)))
          (K.add (epsC K P F c' n) (epsC K P F c' n)) by unfold sub; lib_ring]
      exact P.nn_add _ _ h (P.nn_add _ _ (e1 n) (e1 n)))
    (fun n => by
      have h := hA n
      show P.nn (sub K (K.add K.zero (epsC K P F (K.add c c') n)) (sub K (fa n a) (τ n)))
      rw [eps_add, show sub K (K.add K.zero (K.add (epsC K P F c n) (epsC K P F c' n))) (sub K (fa n a) (τ n))
        = K.add (sub K (K.add (τ n) (epsC K P F c n)) (fa n a)) (epsC K P F c' n) by unfold sub; lib_ring]
      exact P.nn_add _ _ h (e1 n))
    (fun n => by
      have h := hB n
      show P.nn (sub K (sub K (fa n b) (τ n)) (sub K K.zero (epsC K P F (K.add c c') n)))
      rw [eps_add, show sub K (sub K (fa n b) (τ n)) (sub K K.zero (K.add (epsC K P F c n) (epsC K P F c' n)))
        = K.add (sub K (fa n b) (sub K (τ n) (epsC K P F c n))) (epsC K P F c' n) by unfold sub; lib_ring]
      exact P.nn_add _ _ h (e1 n))
    arch
  refine ⟨θ, fun e he => ?_, hab'⟩
  obtain ⟨N, hN⟩ := hθ e he
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  refine ⟨?_, ?_⟩
  · have h1 : P.nn (sub K e (sub K (sub K (fa n (θ.1 n)) (τ n)) K.zero)) := h.1
    show P.nn (sub K e (sub K (fa n (θ.1 n)) (τ n)))
    rw [show sub K e (sub K (fa n (θ.1 n)) (τ n)) = sub K e (sub K (sub K (fa n (θ.1 n)) (τ n)) K.zero) by
      unfold sub; lib_ring]
    exact h1
  · have h2 : P.nn (sub K e (sub K K.zero (sub K (fa n (θ.1 n)) (τ n)))) := h.2
    show P.nn (sub K e (sub K (τ n) (fa n (θ.1 n))))
    rw [show sub K e (sub K (τ n) (fa n (θ.1 n))) = sub K e (sub K K.zero (sub K (fa n (θ.1 n)) (τ n))) by
      unfold sub; lib_ring]
    exact h2

end S
end LibLocIVTSeq

#print axioms LibLocIVTSeq.eps_add
#print axioms LibLocIVTSeq.loc_ivt_seq
