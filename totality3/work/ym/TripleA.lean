/-
  ym/TripleA — T45, G44 (index bridge): for Q ≠ 0 the coefficients of the finite Jacobi product with a_n = Q^{2n+1} are
    c_{N+k} = [2N, N+k]_{Q²} Q^{k²},   c_{N−k} = [2N, N−k] Q^{k²},  and [2N, N−k] = [2N, N+k] (0 ≤ q ≤ 1, q ≠ 1).
  Lean 4 core only, no axioms.
-/
import ym.TripleT
import ym.GridCell
import ym.SmallQ

namespace TripleA

open YMChain LinkIntegral SU2Char HeatPair TripleMom TripleCoef QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem eq_cancel (F : OField.OF K O) (c x y : R) (hc : c ≠ K.zero) (h : K.mul c x = K.mul c y) : x = y := by
  have i := F.mul_inv c hc
  calc x = K.mul (K.mul c (F.inv c)) x := by rw [i, K.one_mul]
    _ = K.mul (F.inv c) (K.mul c x) := by lib_ring
    _ = K.mul (F.inv c) (K.mul c y) := by rw [h]
    _ = K.mul (K.mul c (F.inv c)) y := by lib_ring
    _ = y := by rw [i, K.one_mul]

theorem cext (F : OField.OF K O) (h10 : K.one ≠ K.zero) (Q : R) (hQ : Q ≠ K.zero) (N k : Nat) :
    co K (prodC K (aQ K Q) N) (N + k) = K.mul (G K (K.mul Q Q) (2 * N) (N + k)) (pwR K Q (k * k)) := by
  have c := coef K Q N (N + k)
  rw [show (N + k) * (N + k) + N * N = k * k + 2 * ((N + k) * N) by lib_nat, GKS.pwR_add] at c
  apply eq_cancel K O F (pwR K Q (2 * ((N + k) * N))) _ _ (GridCell.pow_ne K h10 Q (F.inv Q) (F.mul_inv Q hQ) _)
  rw [K.mul_comm, c]; lib_ring

theorem clow (F : OField.OF K O) (h10 : K.one ≠ K.zero) (Q : R) (hQ : Q ≠ K.zero) (k u : Nat) :
    co K (prodC K (aQ K Q) (k + u)) u = K.mul (G K (K.mul Q Q) (2 * (k + u)) u) (pwR K Q (k * k)) := by
  have c := coef K Q (k + u) u
  rw [show u * u + (k + u) * (k + u) = k * k + 2 * (u * (k + u)) by lib_nat, GKS.pwR_add] at c
  apply eq_cancel K O F (pwR K Q (2 * (u * (k + u)))) _ _ (GridCell.pow_ne K h10 Q (F.inv Q) (F.mul_inv Q hQ) _)
  rw [K.mul_comm, c]; lib_ring

/-- **symmetry** [2N, N−k] = [2N, N+k] -/
theorem G_sym (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q)
    (hq1 : O.le q K.one) (hne : q ≠ K.one) (k u : Nat) : G K q (2 * (k + u)) u = G K q (2 * (k + u)) (k + u + k) := by
  apply eq_cancel K O F (pr K q (k + u) k) _ _ (QBinomBd.pr_ne K O h1 h10 q hq0 hq1 hne _ k)
  rw [central_down, central]

/-- a weighted list sum as a coefficient sum -/
theorem dot_sumN (f : Nat → R) : ∀ (c : List R) m, dot K m c f = sumN K (fun j => K.mul (co K c j) (f (m + j))) c.length
  | [], _ => rfl
  | x :: c, m => by
    show K.add (K.mul x (f m)) (dot K (m + 1) c f) = sumN K (fun j => K.mul (co K (x :: c) j) (f (m + j))) (c.length + 1)
    rw [sumN_shift, dot_sumN f c (m + 1)]
    show K.add (K.mul x (f m)) _ = K.add (K.mul x (f (m + 0))) _
    rw [Nat.add_zero]
    congr 1
    exact sumN_ext K _ _ (fun j => by show _ = K.mul (co K c j) (f (m + (j + 1))); rw [show m + 1 + j = m + (j + 1) by lib_nat]) _

theorem len_smulL (a : R) : ∀ c : List R, (SU2Haar.smulL K a c).length = c.length
  | [] => rfl
  | _ :: c => congrArg Nat.succ (len_smulL a c)

theorem len_addL : ∀ (p q : List R), p.length ≤ q.length → (SU2Haar.addL K p q).length = q.length
  | [], q, _ => rfl
  | _ :: _, [], h => absurd h (Nat.not_succ_le_zero _)
  | _ :: p, _ :: q, h => congrArg Nat.succ (len_addL p q (Nat.le_of_succ_le_succ h))

theorem len_mulF (a : R) (c : List R) : (mulF K a c).length = c.length + 2 := by
  unfold mulF
  have le1 : (K.zero :: SU2Haar.smulL K (K.add K.one (K.mul a a)) c).length ≤ (K.zero :: K.zero :: SU2Haar.smulL K a c).length := by
    show (SU2Haar.smulL K _ c).length + 1 ≤ (SU2Haar.smulL K a c).length + 1 + 1
    rw [len_smulL, len_smulL]; exact Nat.le_succ _
  have i : (SU2Haar.addL K (K.zero :: SU2Haar.smulL K (K.add K.one (K.mul a a)) c) (K.zero :: K.zero :: SU2Haar.smulL K a c)).length
      = c.length + 2 := by
    rw [len_addL K _ _ le1]
    show (SU2Haar.smulL K a c).length + 1 + 1 = _; rw [len_smulL]
  have le2 : (SU2Haar.smulL K a c).length ≤ (SU2Haar.addL K (K.zero :: SU2Haar.smulL K (K.add K.one (K.mul a a)) c)
      (K.zero :: K.zero :: SU2Haar.smulL K a c)).length := by rw [i, len_smulL]; exact Nat.le_add_right _ _
  rw [len_addL K _ _ le2, i]

theorem len_prodC (a : Nat → R) : ∀ N, (prodC K a N).length = 2 * N + 1
  | 0 => rfl
  | N + 1 => by
    show (mulF K (a N) (prodC K a N)).length = _
    rw [len_mulF, len_prodC a N]; lib_nat

theorem neg_sumN (f : Nat → R) : ∀ n, K.neg (sumN K f n) = sumN K (fun j => K.neg (f j)) n
  | 0 => by show K.neg K.zero = K.zero; lib_ring
  | n + 1 => by
    show K.neg (K.add (sumN K f n) (f n)) = K.add (sumN K (fun j => K.neg (f j)) n) (K.neg (f n))
    rw [← neg_sumN f n]; lib_ring

/-- (j − N)² as a ring element -/
def Dq (N j : Nat) : R := K.mul (K.add (cN K j) (K.neg (cN K N))) (K.add (cN K j) (K.neg (cN K N)))
/-- the sign (−1)^{N+j} -/
def sg (N j : Nat) : R := K.mul (pwR K (K.neg K.one) N) (pwR K (K.neg K.one) j)

/-- the pointwise weight of 2T_W at list index j -/
def wt (Q : R) (N j : Nat) : R :=
  K.add (K.add (K.mul (K.mul Q Q) (K.add (Dq K N j) (K.mul (sg K N j) (Dq K N j))))
    (K.neg (K.add (Dq K N j) (K.neg (K.mul (sg K N j) (Dq K N j)))))) (K.add K.one (K.neg (sg K N j)))

theorem twoT_sum (Q : R) (N : Nat) :
    TripleT.twoT K Q N = sumN K (fun j => K.mul (co K (prodC K (aQ K Q) N) j) (wt K Q N j)) (2 * N + 1) := by
  show K.add (K.add (K.mul (K.mul Q Q) (K.add (dot K 0 (prodC K (aQ K Q) N) (fun j => K.mul (pwR K K.one j) (Dq K N j)))
      (K.mul (pwR K (K.neg K.one) N) (dot K 0 (prodC K (aQ K Q) N) (fun j => K.mul (pwR K (K.neg K.one) j) (Dq K N j))))))
      (K.neg (K.add (dot K 0 (prodC K (aQ K Q) N) (fun j => K.mul (pwR K K.one j) (Dq K N j)))
        (K.neg (K.mul (pwR K (K.neg K.one) N) (dot K 0 (prodC K (aQ K Q) N) (fun j => K.mul (pwR K (K.neg K.one) j) (Dq K N j))))))))
    (K.add (dot K 0 (prodC K (aQ K Q) N) (fun j => pwR K K.one j))
      (K.neg (K.mul (pwR K (K.neg K.one) N) (dot K 0 (prodC K (aQ K Q) N) (fun j => pwR K (K.neg K.one) j))))) = _
  rw [dot_sumN, dot_sumN, dot_sumN, dot_sumN, len_prodC, ← sumN_mul, ← sumN_mul, neg_sumN, ← sumN_add, ← sumN_add,
    ← sumN_mul, neg_sumN, ← sumN_add]
  rw [neg_sumN, ← sumN_add, ← sumN_add]
  apply sumN_ext
  intro j
  unfold wt sg
  rw [Nat.zero_add, SU2Strong4D.pw_one]
  generalize co K (prodC K (aQ K Q) N) j = c
  generalize pwR K (K.neg K.one) N = e
  generalize pwR K (K.neg K.one) j = f
  generalize Dq K N j = d
  lib_ring

theorem sumN_split (f : Nat → R) (a : Nat) : ∀ b, sumN K f (a + b) = K.add (sumN K f a) (sumN K (fun k => f (a + k)) b)
  | 0 => by show sumN K f a = K.add (sumN K f a) K.zero; rw [DetChain.add_zero']
  | b + 1 => by
    show K.add (sumN K f (a + b)) (f (a + b)) = K.add (sumN K f a) (K.add (sumN K (fun k => f (a + k)) b) (f (a + b)))
    rw [sumN_split f a b]; lib_ring

/-- reversal: if f u = g k whenever k + u + 1 = M then Σ_{u<M} f = Σ_{k<M} g -/
theorem sumN_rev : ∀ (M : Nat) (f g : Nat → R), (∀ k u, k + u + 1 = M → f u = g k) → sumN K f M = sumN K g M
  | 0, _, _, _ => rfl
  | M + 1, f, g, h => by
    rw [sumN_shift K g M]
    show K.add (sumN K f M) (f M) = _
    rw [h 0 M (by lib_nat), sumN_rev M f (fun k => g (k + 1)) (fun k u hk => h (k + 1) u (by rw [← hk]; lib_nat))]
    lib_ring

theorem pwm_even (n : Nat) : pwR K (K.neg K.one) (n + n) = K.one := by
  rw [GKS.pwR_add, ← HeatDec.pw_mul_pw, show K.mul (K.neg K.one) (K.neg K.one) = K.one by lib_ring, SU2Strong4D.pw_one]

/-- **folding**: 2T_W = h(N) + 2 Σ_{k<N} h(N+k+1), h(j) = c_j·wt(j) -/
theorem twoT_fold (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : Q ≠ K.zero)
    (hq0 : O.le K.zero (K.mul Q Q)) (hq1 : O.le (K.mul Q Q) K.one) (hqne : K.mul Q Q ≠ K.one) (N : Nat) :
    TripleT.twoT K Q N = K.add (K.mul (co K (prodC K (aQ K Q) N) N) (wt K Q N N))
      (K.add (sumN K (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + k + 1)) (wt K Q N (N + k + 1))) N)
        (sumN K (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + k + 1)) (wt K Q N (N + k + 1))) N)) := by
  rw [twoT_sum, show 2 * N + 1 = N + (N + 1) by lib_nat, sumN_split, sumN_shift]
  have rev := sumN_rev K N (fun u => K.mul (co K (prodC K (aQ K Q) N) u) (wt K Q N u))
    (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + k + 1)) (wt K Q N (N + k + 1))) (by
      intro k u hk
      subst hk
      show K.mul (co K (prodC K (aQ K Q) (k + u + 1)) u) (wt K Q (k + u + 1) u)
        = K.mul (co K (prodC K (aQ K Q) (k + u + 1)) (k + u + 1 + k + 1)) (wt K Q (k + u + 1) (k + u + 1 + k + 1))
      have e1 : k + u + 1 = (k + 1) + u := by lib_nat
      have cl := clow K O F h10 Q hQ (k + 1) u
      have ce := cext K O F h10 Q hQ ((k + 1) + u) (k + 1)
      have gs := G_sym K O F h1 h10 (K.mul Q Q) hq0 hq1 hqne (k + 1) u
      rw [e1, show k + 1 + u + k + 1 = (k + 1) + u + (k + 1) by lib_nat, cl, ce, gs]
      congr 1
      unfold wt Dq sg
      have d1 : K.add (cN K u) (K.neg (cN K (k + 1 + u))) = K.neg (cN K (k + 1)) := by rw [cN_add K (k + 1) u]; lib_ring
      have d2 : K.add (cN K (k + 1 + u + (k + 1))) (K.neg (cN K (k + 1 + u))) = cN K (k + 1) := by
        rw [cN_add K (k + 1 + u) (k + 1)]; lib_ring
      have s2 : pwR K (K.neg K.one) (k + 1 + u + (k + 1)) = pwR K (K.neg K.one) u := by
        rw [show k + 1 + u + (k + 1) = u + ((k + 1) + (k + 1)) by lib_nat, GKS.pwR_add, pwm_even, K.mul_comm, K.one_mul]
      rw [d1, d2, s2]
      generalize cN K (k + 1) = x
      lib_ring)
  rw [show N + 0 = N from rfl]
  rw [rev]
  show K.add (sumN K (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + k + 1)) (wt K Q N (N + k + 1))) N)
      (K.add (K.mul (co K (prodC K (aQ K Q) N) N) (wt K Q N N))
        (sumN K (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + (k + 1))) (wt K Q N (N + (k + 1)))) N)) = _
  rw [sumN_ext K (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + (k + 1))) (wt K Q N (N + (k + 1))))
    (fun k => K.mul (co K (prodC K (aQ K Q) N) (N + k + 1)) (wt K Q N (N + k + 1))) (fun k => rfl) N]
  lib_ring

theorem wt_even (Q : R) (N i : Nat) :
    wt K Q N (N + (i + i)) = K.mul (K.add K.one K.one) (K.mul (K.mul Q Q) (K.mul (cN K (i + i)) (cN K (i + i)))) := by
  unfold wt Dq sg
  rw [show K.add (cN K (N + (i + i))) (K.neg (cN K N)) = cN K (i + i) by rw [cN_add]; lib_ring,
    show pwR K (K.neg K.one) N = pwR K (K.neg K.one) N from rfl, GKS.pwR_add, pwm_even,
    show K.mul (pwR K (K.neg K.one) N) (K.mul (pwR K (K.neg K.one) N) K.one) = pwR K (K.neg K.one) (N + N) by rw [GKS.pwR_add]; lib_ring,
    pwm_even]
  lib_ring

theorem wt_odd (Q : R) (N i : Nat) :
    wt K Q N (N + (i + i + 1)) = K.mul (K.add K.one K.one) (K.add K.one (K.neg (K.mul (cN K (i + i + 1)) (cN K (i + i + 1))))) := by
  unfold wt Dq sg
  rw [show K.add (cN K (N + (i + i + 1))) (K.neg (cN K N)) = cN K (i + i + 1) by rw [cN_add]; lib_ring,
    GKS.pwR_add, GKS.pwR_add, pwm_even,
    show K.mul (pwR K (K.neg K.one) N) (K.mul (pwR K (K.neg K.one) N) (K.mul K.one (pwR K (K.neg K.one) 1)))
      = K.mul (pwR K (K.neg K.one) (N + N)) (pwR K (K.neg K.one) 1) by rw [GKS.pwR_add]; lib_ring,
    pwm_even, show pwR K (K.neg K.one) 1 = K.neg K.one by show K.mul K.one (K.neg K.one) = _; rw [K.one_mul]]
  lib_ring

theorem sumN_pair (f : Nat → R) : ∀ M, sumN K f (2 * M + 1) = K.add (f 0) (sumN K (fun m => K.add (f (2 * m + 1)) (f (2 * m + 2))) M)
  | 0 => by show K.add K.zero (f 0) = K.add (f 0) K.zero; lib_ring
  | M + 1 => by
    rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by lib_nat]
    show K.add (K.add (sumN K f (2 * M + 1)) (f (2 * M + 1))) (f (2 * M + 1 + 1))
      = K.add (f 0) (K.add (sumN K (fun m => K.add (f (2 * m + 1)) (f (2 * m + 2))) M) (K.add (f (2 * M + 1)) (f (2 * M + 2))))
    rw [sumN_pair f M, show 2 * M + 1 + 1 = 2 * M + 2 from rfl]; lib_ring

/-- **the triple side in heat terms** (N = 2M+1):
    2T_W = 4 Σ_{m<M} ([2N, N+2m+2]·tP(m) − [2N, N+2m+3]·tN(m)) -/
theorem twoT_heat (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : Q ≠ K.zero)
    (hq0 : O.le K.zero (K.mul Q Q)) (hq1 : O.le (K.mul Q Q) K.one) (hqne : K.mul Q Q ≠ K.one) (M : Nat) :
    TripleT.twoT K Q (2 * M + 1) = K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one))
      (sumN K (fun m => K.add (K.mul (G K (K.mul Q Q) (2 * (2 * M + 1)) (2 * M + 1 + (2 * m + 2))) (SmallQ.tP K Q m))
        (K.neg (K.mul (G K (K.mul Q Q) (2 * (2 * M + 1)) (2 * M + 1 + (2 * m + 3))) (SmallQ.tN K Q m)))) M) := by
  rw [twoT_fold K O F h1 h10 Q hQ hq0 hq1 hqne, sumN_pair]
  have w0 : wt K Q (2 * M + 1) (2 * M + 1) = K.zero := by
    have := wt_even K Q (2 * M + 1) 0
    rw [show 2 * M + 1 + (0 + 0) = 2 * M + 1 from rfl] at this
    rw [this]; show K.mul _ (K.mul _ (K.mul K.zero K.zero)) = K.zero; lib_ring
  have w1 : wt K Q (2 * M + 1) (2 * M + 1 + 0 + 1) = K.zero := by
    have := wt_odd K Q (2 * M + 1) 0
    rw [show 2 * M + 1 + (0 + 0 + 1) = 2 * M + 1 + 0 + 1 from rfl] at this
    rw [this, show cN K (0 + 0 + 1) = K.one from SU2CharExp.cN_one K]; lib_ring
  rw [w0, w1]
  have term : ∀ m, K.add (K.mul (co K (prodC K (aQ K Q) (2 * M + 1)) (2 * M + 1 + (2 * m + 1) + 1)) (wt K Q (2 * M + 1) (2 * M + 1 + (2 * m + 1) + 1)))
      (K.mul (co K (prodC K (aQ K Q) (2 * M + 1)) (2 * M + 1 + (2 * m + 2) + 1)) (wt K Q (2 * M + 1) (2 * M + 1 + (2 * m + 2) + 1)))
      = K.mul (K.add K.one K.one) (K.add (K.mul (G K (K.mul Q Q) (2 * (2 * M + 1)) (2 * M + 1 + (2 * m + 2))) (SmallQ.tP K Q m))
        (K.neg (K.mul (G K (K.mul Q Q) (2 * (2 * M + 1)) (2 * M + 1 + (2 * m + 3))) (SmallQ.tN K Q m)))) := by
    intro m
    rw [show 2 * M + 1 + (2 * m + 1) + 1 = 2 * M + 1 + ((m + 1) + (m + 1)) by lib_nat,
      show 2 * M + 1 + (2 * m + 2) + 1 = 2 * M + 1 + ((m + 1) + (m + 1) + 1) by lib_nat, wt_even, wt_odd,
      cext K O F h10 Q hQ, cext K O F h10 Q hQ,
      show 2 * M + 1 + ((m + 1) + (m + 1)) = 2 * M + 1 + (2 * m + 2) by lib_nat,
      show 2 * M + 1 + ((m + 1) + (m + 1) + 1) = 2 * M + 1 + (2 * m + 3) by lib_nat]
    unfold SmallQ.tP SmallQ.tN
    have eP : K.mul (pwR K Q ((m + 1 + (m + 1)) * (m + 1 + (m + 1)))) (K.mul Q Q)
        = pwR K Q (4 * ((m + 1) * (m + 1)) + 2) := by
      rw [show K.mul Q Q = pwR K Q 2 by show _ = K.mul (K.mul K.one Q) Q; rw [K.one_mul], ← GKS.pwR_add]; congr 1; lib_nat
    have eN : pwR K Q ((m + 1 + (m + 1) + 1) * (m + 1 + (m + 1) + 1)) = pwR K Q (4 * ((m + 1) * (m + 1)) + 4 * (m + 1) + 1) := by
      congr 1; lib_nat
    have cP : K.mul (cN K (m + 1 + (m + 1))) (cN K (m + 1 + (m + 1))) = cN K (4 * ((m + 1) * (m + 1))) := by
      rw [← SU2CharExp.cN_mul]; congr 1; lib_nat
    have cNn : K.add K.one (K.neg (K.mul (cN K (m + 1 + (m + 1) + 1)) (cN K (m + 1 + (m + 1) + 1))))
        = K.neg (cN K (4 * ((m + 1) * (m + 2)))) := by
      rw [← SU2CharExp.cN_mul, show (m + 1 + (m + 1) + 1) * (m + 1 + (m + 1) + 1) = 4 * ((m + 1) * (m + 2)) + 1 by lib_nat,
        cN_add, SU2CharExp.cN_one]; lib_ring
    rw [cNn, ← eN, ← eP, ← cP]
    generalize G K (K.mul Q Q) (2 * (2 * M + 1)) (2 * M + 1 + (2 * m + 2)) = A
    generalize G K (K.mul Q Q) (2 * (2 * M + 1)) (2 * M + 1 + (2 * m + 3)) = B
    lib_ring
  rw [sumN_ext K _ _ term, sumN_mul]
  lib_ring

end TripleA

#print axioms TripleA.cext
#print axioms TripleA.clow
#print axioms TripleA.G_sym
#print axioms TripleA.dot_sumN
#print axioms TripleA.len_prodC
#print axioms TripleA.twoT_sum
#print axioms TripleA.sumN_rev
#print axioms TripleA.twoT_fold
#print axioms TripleA.wt_even
#print axioms TripleA.wt_odd
#print axioms TripleA.twoT_heat
