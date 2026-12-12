/-
  ym/TripleCoef — T45, G44 (finite Jacobi triple product, coefficients): with a_n = Q^{2n+1},
    ∏_{n<N} (1 + a_n z)(1 + a_n/z) = Σ_j [2N, j]_{Q²} Q^{(j−N)²} z^{j−N},
  in subtraction-free form  c_j · Q^{2jN} = [2N, j]_{Q²} · Q^{j² + N²}. Lean 4 core only, no axioms.
-/
import ym.TripleMom
import ym.QBinom

namespace TripleCoef

open YMChain LinkIntegral SU2Char HeatPair TripleMom QBinom

variable {R : Type} (K : DetChain.CRing R)

def aQ (Q : R) (n : Nat) : R := pwR K Q (2 * n + 1)

theorem co_mulF0 (a : R) (c : List R) : co K (mulF K a c) 0 = K.mul a (co K c 0) := by
  unfold mulF; rw [co_addL, co_addL, co_smulL]
  show K.add _ (K.add K.zero K.zero) = _; rw [K.zero_add, DetChain.add_zero']

theorem co_mulF1 (a : R) (c : List R) :
    co K (mulF K a c) 1 = K.add (K.mul a (co K c 1)) (K.mul (K.add K.one (K.mul a a)) (co K c 0)) := by
  unfold mulF; rw [co_addL, co_addL, co_smulL]
  show K.add _ (K.add (co K (SU2Haar.smulL K (K.add K.one (K.mul a a)) c) 0) K.zero) = _
  rw [co_smulL, DetChain.add_zero']

theorem co_mulF2 (a : R) (c : List R) (i : Nat) :
    co K (mulF K a c) (i + 2) = K.add (K.add (K.mul a (co K c (i + 2))) (K.mul (K.add K.one (K.mul a a)) (co K c (i + 1))))
      (K.mul a (co K c i)) := by
  unfold mulF; rw [co_addL, co_addL, co_smulL]
  show K.add _ (K.add (co K (SU2Haar.smulL K (K.add K.one (K.mul a a)) c) (i + 1)) (co K (SU2Haar.smulL K a c) i)) = _
  rw [co_smulL, co_smulL]; lib_ring

theorem pw2 (Q : R) (e : Nat) : pwR K (K.mul Q Q) e = pwR K Q (e + e) := by
  rw [HeatDec.pw_mul_pw, GKS.pwR_add]

theorem pwc (Q : R) (x y z : Nat) (h : x + y = z) : K.mul (pwR K Q x) (pwR K Q y) = pwR K Q z := by
  rw [← GKS.pwR_add, h]

/-- the invariant at index 0 gives c₀ = Q^{N²} -/
theorem c0_eq (Q : R) (N : Nat) (c : List R)
    (h : K.mul (co K c 0) (pwR K Q (2 * (0 * N))) = K.mul (G K (K.mul Q Q) (2 * N) 0) (pwR K Q (0 * 0 + N * N))) :
    co K c 0 = pwR K Q (N * N) := by
  rw [show 2 * (0 * N) = 0 by lib_nat, show 0 * 0 + N * N = N * N by lib_nat, G_zero] at h
  change K.mul (co K c 0) K.one = K.mul K.one (pwR K Q (N * N)) at h
  rw [K.mul_comm, K.one_mul, K.one_mul] at h; exact h

/-- **coefficients of the finite Jacobi product** -/
theorem coef (Q : R) : ∀ N j, K.mul (co K (prodC K (aQ K Q) N) j) (pwR K Q (2 * (j * N)))
    = K.mul (G K (K.mul Q Q) (2 * N) j) (pwR K Q (j * j + N * N))
  | 0, 0 => rfl
  | 0, j + 1 => by
    show K.mul K.zero _ = K.mul K.zero _
    rw [K.mul_comm K.zero, DetChain.mul_zero, K.mul_comm K.zero, DetChain.mul_zero]
  | N + 1, 0 => by
    have c0 := c0_eq K Q N _ (coef Q N 0)
    show K.mul (co K (mulF K (aQ K Q N) (prodC K (aQ K Q) N)) 0) _ = _
    rw [co_mulF0, c0, G_zero, show 2 * (0 * (N + 1)) = 0 by lib_nat]
    change K.mul (K.mul (pwR K Q (2 * N + 1)) (pwR K Q (N * N))) K.one = K.mul K.one _
    rw [K.mul_comm _ K.one, K.one_mul, K.one_mul, pwc K Q (2 * N + 1) (N * N) (0 * 0 + (N + 1) * (N + 1)) (by lib_nat)]
  | N + 1, 1 => by
    have c0 := c0_eq K Q N _ (coef Q N 0)
    have i1 := coef Q N 1
    show K.mul (co K (mulF K (aQ K Q N) (prodC K (aQ K Q) N)) 1) _ = _
    rw [co_mulF1, c0, show 2 * (N + 1) = 2 * N + 2 by lib_nat, three1, G_zero, pw2, pw2]
    show K.mul (K.add (K.mul (pwR K Q (2 * N + 1)) (co K (prodC K (aQ K Q) N) 1))
        (K.mul (K.add K.one (K.mul (pwR K Q (2 * N + 1)) (pwR K Q (2 * N + 1)))) (pwR K Q (N * N)))) (pwR K Q (2 * (1 * (N + 1))))
      = K.mul (K.add (K.mul (pwR K Q (1 + 1)) (G K (K.mul Q Q) (2 * N) 1))
        (K.mul (K.add K.one (pwR K Q (2 * N + 1 + (2 * N + 1)))) K.one)) (pwR K Q (1 * 1 + (N + 1) * (N + 1)))
    generalize co K (prodC K (aQ K Q) N) 1 = c1 at i1 ⊢
    generalize G K (K.mul Q Q) (2 * N) 1 = G1 at i1 ⊢
    have r1 : pwR K Q (2 * (1 * (N + 1))) = K.mul (pwR K Q (2 * (1 * N))) (pwR K Q (1 + 1)) := (pwc K Q _ _ _ (by lib_nat)).symm
    have r2 : K.mul (pwR K Q (1 * 1 + N * N)) (K.mul (pwR K Q (2 * N + 1)) (pwR K Q (1 + 1)))
        = K.mul (pwR K Q (1 + 1)) (pwR K Q (1 * 1 + (N + 1) * (N + 1))) := by
      rw [pwc K Q (2 * N + 1) (1 + 1) (2 * N + 3) (by lib_nat), pwc K Q _ _ (1 * 1 + N * N + (2 * N + 3)) rfl,
        pwc K Q (1 + 1) _ (1 * 1 + N * N + (2 * N + 3)) (by lib_nat)]
    have r3 : K.mul (pwR K Q (2 * N + 1)) (pwR K Q (2 * N + 1)) = pwR K Q (2 * N + 1 + (2 * N + 1)) := pwc K Q _ _ _ rfl
    have r4 : K.mul (pwR K Q (N * N)) (pwR K Q (2 * (1 * (N + 1)))) = pwR K Q (1 * 1 + (N + 1) * (N + 1)) := pwc K Q _ _ _ (by lib_nat)
    have t1 : K.mul c1 (pwR K Q (2 * (1 * (N + 1)))) = K.mul (K.mul G1 (pwR K Q (1 * 1 + N * N))) (pwR K Q (1 + 1)) := by
      rw [r1, ← i1]; lib_ring
    rw [show K.mul (K.add (K.mul (pwR K Q (2 * N + 1)) c1) (K.mul (K.add K.one (K.mul (pwR K Q (2 * N + 1)) (pwR K Q (2 * N + 1)))) (pwR K Q (N * N))))
          (pwR K Q (2 * (1 * (N + 1))))
        = K.add (K.mul (pwR K Q (2 * N + 1)) (K.mul c1 (pwR K Q (2 * (1 * (N + 1))))))
          (K.mul (K.add K.one (K.mul (pwR K Q (2 * N + 1)) (pwR K Q (2 * N + 1)))) (K.mul (pwR K Q (N * N)) (pwR K Q (2 * (1 * (N + 1)))))) by lib_ring,
      t1, r3, r4]
    rw [show K.mul (pwR K Q (2 * N + 1)) (K.mul (K.mul G1 (pwR K Q (1 * 1 + N * N))) (pwR K Q (1 + 1)))
        = K.mul G1 (K.mul (pwR K Q (1 * 1 + N * N)) (K.mul (pwR K Q (2 * N + 1)) (pwR K Q (1 + 1)))) by lib_ring, r2]
    lib_ring
  | N + 1, i + 2 => by
    have i2 := coef Q N (i + 2)
    have i1 := coef Q N (i + 1)
    have i0 := coef Q N i
    show K.mul (co K (mulF K (aQ K Q N) (prodC K (aQ K Q) N)) (i + 2)) _ = _
    rw [co_mulF2]
    generalize co K (prodC K (aQ K Q) N) (i + 2) = c2 at i2 ⊢
    generalize co K (prodC K (aQ K Q) N) (i + 1) = c1 at i1 ⊢
    generalize co K (prodC K (aQ K Q) N) i = c0 at i0 ⊢
    rw [show aQ K Q N = pwR K Q (2 * N + 1) from rfl]
    -- split the big power three ways
    have p2 : pwR K Q (2 * ((i + 2) * (N + 1))) = K.mul (pwR K Q (2 * ((i + 2) * N))) (pwR K Q ((i + 2) + (i + 2))) :=
      (pwc K Q _ _ _ (by lib_nat)).symm
    have p1 : pwR K Q (2 * ((i + 2) * (N + 1))) = K.mul (pwR K Q (2 * ((i + 1) * N))) (pwR K Q (2 * N + 2 * i + 4)) :=
      (pwc K Q _ _ _ (by lib_nat)).symm
    have p0 : pwR K Q (2 * ((i + 2) * (N + 1))) = K.mul (pwR K Q (2 * (i * N))) (pwR K Q (4 * N + 2 * i + 4)) :=
      (pwc K Q _ _ _ (by lib_nat)).symm
    have t2 : K.mul (K.mul (pwR K Q (2 * N + 1)) c2) (pwR K Q (2 * ((i + 2) * (N + 1))))
        = K.mul (K.mul (pwR K Q ((i + 2) + (i + 2))) (G K (K.mul Q Q) (2 * N) (i + 2))) (pwR K Q ((i + 2) * (i + 2) + (N + 1) * (N + 1))) := by
      rw [p2, show K.mul (K.mul (pwR K Q (2 * N + 1)) c2) (K.mul (pwR K Q (2 * ((i + 2) * N))) (pwR K Q (i + 2 + (i + 2))))
          = K.mul (K.mul c2 (pwR K Q (2 * ((i + 2) * N)))) (K.mul (pwR K Q (2 * N + 1)) (pwR K Q (i + 2 + (i + 2)))) by lib_ring, i2,
        ← pwc K Q ((i + 2) * (i + 2) + N * N) (2 * N + 1) ((i + 2) * (i + 2) + (N + 1) * (N + 1)) (by lib_nat)]
      lib_ring
    have t1 : K.mul (K.mul (K.add K.one (K.mul (pwR K Q (2 * N + 1)) (pwR K Q (2 * N + 1)))) c1) (pwR K Q (2 * ((i + 2) * (N + 1))))
        = K.mul (K.mul (K.add K.one (pwR K Q (2 * N + 1 + (2 * N + 1)))) (G K (K.mul Q Q) (2 * N) (i + 1)))
          (pwR K Q ((i + 2) * (i + 2) + (N + 1) * (N + 1))) := by
      rw [p1, pwc K Q (2 * N + 1) (2 * N + 1) _ rfl,
        show K.mul (K.mul (K.add K.one (pwR K Q (2 * N + 1 + (2 * N + 1)))) c1) (K.mul (pwR K Q (2 * ((i + 1) * N))) (pwR K Q (2 * N + 2 * i + 4)))
          = K.mul (K.add K.one (pwR K Q (2 * N + 1 + (2 * N + 1)))) (K.mul (K.mul c1 (pwR K Q (2 * ((i + 1) * N)))) (pwR K Q (2 * N + 2 * i + 4))) by lib_ring,
        i1, ← pwc K Q ((i + 1) * (i + 1) + N * N) (2 * N + 2 * i + 4) ((i + 2) * (i + 2) + (N + 1) * (N + 1)) (by lib_nat)]
      lib_ring
    have t0 : K.mul (K.mul (pwR K Q (2 * N + 1)) c0) (pwR K Q (2 * ((i + 2) * (N + 1))))
        = K.mul (G K (K.mul Q Q) (2 * N) i) (pwR K Q ((2 * N + 1) + (i * i + N * N) + (4 * N + 2 * i + 4))) := by
      rw [p0, show K.mul (K.mul (pwR K Q (2 * N + 1)) c0) (K.mul (pwR K Q (2 * (i * N))) (pwR K Q (4 * N + 2 * i + 4)))
          = K.mul (K.mul c0 (pwR K Q (2 * (i * N)))) (K.mul (pwR K Q (2 * N + 1)) (pwR K Q (4 * N + 2 * i + 4))) by lib_ring, i0,
        pwc K Q (2 * N + 1) (4 * N + 2 * i + 4) _ rfl, ← pwc K Q (i * i + N * N) (2 * N + 1 + (4 * N + 2 * i + 4)) (2 * N + 1 + (i * i + N * N) + (4 * N + 2 * i + 4)) (by lib_nat)]
      lib_ring
    rw [show K.mul (K.add (K.add (K.mul (pwR K Q (2 * N + 1)) c2) (K.mul (K.add K.one (K.mul (pwR K Q (2 * N + 1)) (pwR K Q (2 * N + 1)))) c1))
          (K.mul (pwR K Q (2 * N + 1)) c0)) (pwR K Q (2 * ((i + 2) * (N + 1))))
        = K.add (K.add (K.mul (K.mul (pwR K Q (2 * N + 1)) c2) (pwR K Q (2 * ((i + 2) * (N + 1)))))
          (K.mul (K.mul (K.add K.one (K.mul (pwR K Q (2 * N + 1)) (pwR K Q (2 * N + 1)))) c1) (pwR K Q (2 * ((i + 2) * (N + 1))))))
          (K.mul (K.mul (pwR K Q (2 * N + 1)) c0) (pwR K Q (2 * ((i + 2) * (N + 1))))) by lib_ring, t2, t1, t0]
    cases Nat.lt_or_ge (2 * N) i with
    | inl hlt =>
      rw [G_top K _ (2 * N) i hlt, G_top K _ (2 * N) (i + 1) (Nat.lt_trans hlt (Nat.lt_succ_self i)),
        G_top K _ (2 * N) (i + 2) (Nat.lt_trans hlt (Nat.lt_trans (Nat.lt_succ_self i) (Nat.lt_succ_self (i + 1)))),
        G_top K _ (2 * (N + 1)) (i + 2) (by rw [show 2 * (N + 1) = 2 * N + 2 by lib_nat]; exact Nat.succ_lt_succ (Nat.succ_lt_succ hlt))]
      lib_ring
    | inr hge =>
      obtain ⟨sx, hs⟩ := Nat.le.dest hge
      have th := three K (K.mul Q Q) i sx
      rw [show i + sx + 2 = 2 * (N + 1) by rw [hs]; lib_nat, hs, pw2, pw2, pw2] at th
      rw [th]
      have ex : 2 * N + 1 + (i * i + N * N) + (4 * N + 2 * i + 4) = sx + sx + ((i + 2) * (i + 2) + (N + 1) * (N + 1)) := by
        calc 2 * N + 1 + (i * i + N * N) + (4 * N + 2 * i + 4) = (i * i + N * N + 2 * N + 2 * i + 5) + 2 * (2 * N) := by lib_nat
          _ = (i * i + N * N + 2 * N + 2 * i + 5) + 2 * (i + sx) := by rw [hs]
          _ = sx + sx + ((i + 2) * (i + 2) + (N + 1) * (N + 1)) := by lib_nat
      rw [ex, ← pwc K Q (sx + sx) _ _ rfl, show 2 * N + 1 + (2 * N + 1) = 2 * N + 1 + (2 * N + 1) from rfl]
      lib_ring

end TripleCoef

#print axioms TripleCoef.co_mulF2
#print axioms TripleCoef.coef
