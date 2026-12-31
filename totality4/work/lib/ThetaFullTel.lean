/-
  lib/ThetaFullTel.lean — T46 shared library (G1545, agent3 T45 6f-A′-1, full-ℤ form): every pointwise polynomial
  Q_k is nonnegative, and the full Gaussian variance sum telescopes to a nonnegative remainder plus 1 − x.

    qk x j        Q_{j+1}(x) = j − 2(j² + 2j)x^{2j+1} + 2(j+1)²x^{2j+3} − (j+2)x^{4j+4}   (k = j + 1)
    fT x j        2 x^{k²}(1 − k²(1 − x²)),  k = j + 1
    tel_full      Σ_{j<N} fT x j = Σ_{j<N} x^{j²} Q_{j+1}(x) + (N+1)x^{(N+1)²} + N x^{N²} − x      (any ring)
    upg           0 ≤ x³Q, Q + x³P = c, 1 ≤ c  ⇒  0 ≤ Q                    (removes the x³ of `core`)
    q2, q4, q6    0 ≤ x³ Q_k for k = 2, 4, 2m + 6   (core + certificates; odd k: ThetaQPos.q3, q5)
    qk_nonneg     0 ≤ x ≤ 1 ⇒ 0 ≤ Q_k(x) for every k ≥ 1
    fullsum_lower 0 ≤ x ≤ 1 ⇒ (N+1)x^{(N+1)²} + N x^{N²} − x ≤ Σ_{k=1}^{N} 2x^{k²}(1 − k²(1 − x²)),
                  i.e. Σ_{|c| ≤ N} x^{c²}(1 − c²(1 − x²)) ≥ 1 − x + (N+1)x^{(N+1)²} + N x^{N²}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ThetaQPos

namespace LibThetaFullTel
open DetChain LibRing YMChain LibBinomTrunc3 LibThetaOddTel LibThetaQPos

variable {R : Type} (K : CRing R)

def qk (x : R) (j : Nat) : R :=
  K.add (K.add (K.add (castN K j)
    (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (K.mul (castN K j) (castN K j)) (K.add (castN K j) (castN K j)))) (pw K x (2 * j + 1)))))
    (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add (castN K j) K.one) (K.add (castN K j) K.one))) (pw K x (2 * j + 3))))
    (K.neg (K.mul (K.add (castN K j) (K.add K.one K.one)) (pw K x (4 * j + 4))))

def fT (x : R) (j : Nat) : R :=
  K.mul (K.add K.one K.one) (K.mul (pw K x ((j + 1) * (j + 1)))
    (sub K K.one (K.mul (K.mul (castN K (j + 1)) (castN K (j + 1))) (sub K K.one (K.mul x x)))))

theorem e_a (j : Nat) : (j + 1) * (j + 1) = j * j + (2 * j + 1) := by lib_nat
theorem e_b (j : Nat) : (j + 1 + 1) * (j + 1 + 1) = j * j + ((2 * j + 1) + (2 * j + 1) + 2) := by lib_nat
theorem e_c (j : Nat) : 4 * j + 4 = (2 * j + 1) + (2 * j + 1) + 2 := by lib_nat

theorem stepF (x : R) (j : Nat) :
    K.add (fT K x j) (sub K (K.add (K.mul (castN K (j + 1)) (pw K x ((j + 1) * (j + 1)))) (K.mul (castN K j) (pw K x (j * j)))) x)
      = K.add (K.mul (pw K x (j * j)) (qk K x j))
          (sub K (K.add (K.mul (castN K (j + 1 + 1)) (pw K x ((j + 1 + 1) * (j + 1 + 1)))) (K.mul (castN K (j + 1)) (pw K x ((j + 1) * (j + 1))))) x) := by
  unfold fT qk
  rw [e_b, e_a, e_c, LibChebPow.pw_add K x (j * j) (2 * j + 1),
    LibChebPow.pw_add K x (j * j) ((2 * j + 1) + (2 * j + 1) + 2),
    show pw K x ((2 * j + 1) + (2 * j + 1) + 2) = K.mul (K.mul (pw K x ((2 * j + 1) + (2 * j + 1))) x) x from rfl,
    LibChebPow.pw_add K x (2 * j + 1) (2 * j + 1),
    show pw K x (2 * j + 3) = K.mul (K.mul (pw K x (2 * j + 1)) x) x from rfl,
    show castN K (j + 1 + 1) = K.add K.one (K.add K.one (castN K j)) from rfl,
    show castN K (j + 1) = K.add K.one (castN K j) from rfl]
  unfold sub; lib_ring

/-- **Full telescoping.** Σ_{j<N} fT x j = Σ_{j<N} x^{j²}Q_{j+1}(x) + (N+1)x^{(N+1)²} + N x^{N²} − x. -/
theorem tel_full (x : R) : ∀ N, ssum K (fT K x) N
    = K.add (ssum K (fun j => K.mul (pw K x (j * j)) (qk K x j)) N)
        (sub K (K.add (K.mul (castN K (N + 1)) (pw K x ((N + 1) * (N + 1)))) (K.mul (castN K N) (pw K x (N * N)))) x)
  | 0 => by
    show K.zero = K.add K.zero (sub K (K.add (K.mul (K.add K.one K.zero) (K.mul K.one x)) (K.mul K.zero K.one)) x)
    unfold sub; lib_ring
  | N + 1 => by
    show K.add (ssum K (fT K x) N) (fT K x N) = K.add (K.add (ssum K (fun j => K.mul (pw K x (j * j)) (qk K x j)) N)
        (K.mul (pw K x (N * N)) (qk K x N))) _
    rw [tel_full x N]
    have e1 : K.add (K.add (ssum K (fun j => K.mul (pw K x (j * j)) (qk K x j)) N)
          (sub K (K.add (K.mul (castN K (N + 1)) (pw K x ((N + 1) * (N + 1)))) (K.mul (castN K N) (pw K x (N * N)))) x)) (fT K x N)
        = K.add (ssum K (fun j => K.mul (pw K x (j * j)) (qk K x j)) N)
          (K.add (fT K x N) (sub K (K.add (K.mul (castN K (N + 1)) (pw K x ((N + 1) * (N + 1)))) (K.mul (castN K N) (pw K x (N * N)))) x)) := by
      unfold sub; lib_ring
    rw [e1, stepF K x N]
    unfold sub; lib_ring

/-! ### even k: certificates -/

def eB (cm : R) : R := (K.add (castN K 4320) (K.mul cm (K.add (castN K 3168) (K.mul cm (castN K 576)))))
def eC (cm : R) : R := (K.add (castN K 71280) (K.mul cm (K.add (castN K 109872) (K.mul cm (K.add (castN K 63264) (K.mul cm (K.add (castN K 16128) (K.mul cm (castN K 1536)))))))))
def eE (cm : R) : R := (K.add (castN K 1866240) (K.mul cm (K.add (castN K 4271616) (K.mul cm (K.add (castN K 3207168) (K.mul cm (K.add (castN K 995328) (K.mul cm (castN K 110592)))))))))
def e4 (cm : R) : R := (K.add (castN K 823680) (K.mul cm (K.add (castN K 1465872) (K.mul cm (K.add (castN K 1041360) (K.mul cm (K.add (castN K 369120) (K.mul cm (K.add (castN K 65280) (K.mul cm (castN K 4608)))))))))))
def e5 (cm : R) : R := (K.add (castN K 5524200) (K.mul cm (K.add (castN K 12064560) (K.mul cm (K.add (castN K 10950432) (K.mul cm (K.add (castN K 5285952) (K.mul cm (K.add (castN K 1430784) (K.mul cm (K.add (castN K 205824) (K.mul cm (castN K 12288)))))))))))))
def e6 (cm : R) : R := (K.add (castN K 12632400) (K.mul cm (K.add (castN K 31635120) (K.mul cm (K.add (castN K 33762944) (K.mul cm (K.add (castN K 19894592) (K.mul cm (K.add (castN K 6984704) (K.mul cm (K.add (castN K 1459712) (K.mul cm (K.add (castN K 167936) (K.mul cm (castN K 8192)))))))))))))))
def e7 (cm : R) : R := (K.add (castN K 13068000) (K.mul cm (K.add (castN K 35349600) (K.mul cm (K.add (castN K 40930240) (K.mul cm (K.add (castN K 26296192) (K.mul cm (K.add (castN K 10124032) (K.mul cm (K.add (castN K 2335744) (K.mul cm (K.add (castN K 299008) (K.mul cm (castN K 16384)))))))))))))))
def e8 (cm : R) : R := (K.add (castN K 4900500) (K.mul cm (K.add (castN K 13800600) (K.mul cm (K.add (castN K 16640240) (K.mul cm (K.add (castN K 11136032) (K.mul cm (K.add (castN K 4467200) (K.mul cm (K.add (castN K 1074176) (K.mul cm (K.add (castN K 143360) (K.mul cm (castN K 8192)))))))))))))))

def nn6 (cm : R) : R := K.add (K.mul (castN K 4) cm) (castN K 11)
def DD6 (cm x v : R) : R :=
  K.add (K.add (K.add (K.mul (castN K 6) (K.mul x (K.mul x x)))
    (K.mul (K.mul (castN K 6) (nn6 K cm)) (K.mul (K.mul x x) v)))
    (K.mul (K.mul (castN K 3) (K.mul (nn6 K cm) (K.add (K.mul (castN K 4) cm) (castN K 10)))) (K.mul x (K.mul v v))))
    (K.mul (K.mul (nn6 K cm) (K.mul (K.add (K.mul (castN K 4) cm) (castN K 10)) (K.add (K.mul (castN K 4) cm) (castN K 9)))) (K.mul v (K.mul v v)))
def al6 (cm : R) : R := K.add (K.mul (castN K 2) cm) (castN K 5)
def kk6 (cm : R) : R := K.add (K.mul (castN K 2) cm) (castN K 6)
def be6 (cm x : R) : R := sub K (K.mul (castN K 2) (sub K (K.mul (kk6 K cm) (kk6 K cm)) K.one)) (K.mul (K.mul (castN K 2) (K.mul (kk6 K cm) (kk6 K cm))) (K.mul x x))
def ga6 (cm x : R) : R := K.mul (K.add (K.mul (castN K 2) cm) (castN K 7)) (K.mul x x)

theorem cert6 (cm x : R) :
    K.mul (K.mul (castN K 4) (eC K cm))
      (sub K (sub K (K.mul (al6 K cm) (K.mul (DD6 K cm x (sub K K.one x)) (DD6 K cm x (sub K K.one x))))
        (K.mul (be6 K cm x) (K.mul (K.mul (castN K 6) (K.mul x (K.mul x x))) (DD6 K cm x (sub K K.one x)))))
        (K.mul (ga6 K cm x) (K.mul (K.mul (castN K 6) (K.mul x (K.mul x x))) (K.mul (castN K 6) (K.mul x (K.mul x x))))))
    = K.add (K.mul (K.mul (pw K x 5) (sub K K.one x))
        (K.add (K.mul (sub K (K.mul (K.mul (castN K 2) (eC K cm)) (sub K K.one x)) (K.mul (eB K cm) x))
                      (sub K (K.mul (K.mul (castN K 2) (eC K cm)) (sub K K.one x)) (K.mul (eB K cm) x)))
               (K.mul (eE K cm) (K.mul x x))))
      (K.mul (K.mul (castN K 4) (eC K cm))
        (K.add (K.add (K.add (K.add (K.mul (e4 K cm) (K.mul (pw K x 4) (pw K (sub K K.one x) 4)))
          (K.mul (e5 K cm) (K.mul (pw K x 3) (pw K (sub K K.one x) 5))))
          (K.mul (e6 K cm) (K.mul (pw K x 2) (pw K (sub K K.one x) 6))))
          (K.mul (e7 K cm) (K.mul x (pw K (sub K K.one x) 7))))
          (K.mul (e8 K cm) (pw K (sub K K.one x) 8)))) := by
  unfold eC eB eE e4 e5 e6 e7 e8 DD6 nn6 al6 be6 ga6 kk6 sub
  lib_ringz

theorem castN_4m8 (m : Nat) : castN K (4 * m + 8) = K.add (K.mul (castN K 4) (castN K m)) (castN K 8) := by
  rw [LibRingZ.castN_add', LibRingZ.castN_mul']

theorem D6_DD6 (m : Nat) (x v : R) : D6 K (4 * m + 8) x v = DD6 K (castN K m) x v := by
  unfold D6 DD6 nn6 six three
  rw [show castN K (4 * m + 8 + 3) = K.add K.one (K.add K.one (K.add K.one (castN K (4 * m + 8)))) from rfl,
    show castN K (4 * m + 8 + 2) = K.add K.one (K.add K.one (castN K (4 * m + 8))) from rfl,
    show castN K (4 * m + 8 + 1) = K.add K.one (castN K (4 * m + 8)) from rfl, castN_4m8]
  lib_ringz

/-- k = 4 (M = 4, N = 7): 64·hq = x⁴v[1152x(2x − 25v)² + 72v(8x − 65v)² + 5501880v³] + 64 Σ_{j≥5} h_j x^{8−j}v^j. -/
theorem cert4 (x : R) :
    K.mul (castN K 64) (hqE K 4 (castN K 3) (sub K (castN K 30) (K.mul (castN K 32) (K.mul x x))) (K.mul (castN K 5) (K.mul x x)) x)
    = K.add (K.mul (K.mul (pw K x 4) (sub K K.one x))
        (K.add (K.add (K.mul (K.mul (castN K 1152) x) (K.mul (sub K (K.mul (castN K 2) x) (K.mul (castN K 25) (sub K K.one x)))
                                                       (sub K (K.mul (castN K 2) x) (K.mul (castN K 25) (sub K K.one x)))))
          (K.mul (K.mul (castN K 72) (sub K K.one x)) (K.mul (sub K (K.mul (castN K 8) x) (K.mul (castN K 65) (sub K K.one x)))
                                                       (sub K (K.mul (castN K 8) x) (K.mul (castN K 65) (sub K K.one x))))))
          (K.mul (castN K 5501880) (pw K (sub K K.one x) 3))))
      (K.mul (castN K 64)
        (K.add (K.add (K.add (K.mul (castN K 361368) (K.mul (pw K x 3) (pw K (sub K K.one x) 5)))
          (K.mul (castN K 550368) (K.mul (pw K x 2) (pw K (sub K K.one x) 6))))
          (K.mul (castN K 423360) (K.mul x (pw K (sub K K.one x) 7))))
          (K.mul (castN K 132300) (pw K (sub K K.one x) 8)))) := by
  unfold hqE D6 six three
  rw [show castN K (4 + 3) = castN K 7 from rfl, show castN K (4 + 2) = castN K 6 from rfl, show castN K (4 + 1) = castN K 5 from rfl]
  unfold sub
  lib_ringz

/-- k = 2 (M = 0, N = 3): 64·hq = x⁴v[1152x(2x − 5v)² + 72v(8x − 17v)² + 71352v³] + 64 Σ_{j≥5} h_j x^{8−j}v^j. -/
theorem cert2 (x : R) :
    K.mul (castN K 64) (hqE K 0 (castN K 1) (sub K (castN K 6) (K.mul (castN K 8) (K.mul x x))) (K.mul (castN K 3) (K.mul x x)) x)
    = K.add (K.mul (K.mul (pw K x 4) (sub K K.one x))
        (K.add (K.add (K.mul (K.mul (castN K 1152) x) (K.mul (sub K (K.mul (castN K 2) x) (K.mul (castN K 5) (sub K K.one x)))
                                                       (sub K (K.mul (castN K 2) x) (K.mul (castN K 5) (sub K K.one x)))))
          (K.mul (K.mul (castN K 72) (sub K K.one x)) (K.mul (sub K (K.mul (castN K 8) x) (K.mul (castN K 17) (sub K K.one x)))
                                                       (sub K (K.mul (castN K 8) x) (K.mul (castN K 17) (sub K K.one x))))))
          (K.mul (castN K 71352) (pw K (sub K K.one x) 3))))
      (K.mul (castN K 64)
        (K.add (K.add (K.add (K.mul (castN K 1800) (K.mul (pw K x 3) (pw K (sub K K.one x) 5)))
          (K.mul (castN K 1008) (K.mul (pw K x 2) (pw K (sub K K.one x) 6))))
          (K.mul (castN K 288) (K.mul x (pw K (sub K K.one x) 7))))
          (K.mul (castN K 36) (pw K (sub K K.one x) 8)))) := by
  unfold hqE D6 six three
  rw [show castN K (0 + 3) = castN K 3 from rfl, show castN K (0 + 2) = castN K 2 from rfl, show castN K (0 + 1) = castN K 1 from rfl]
  unfold sub
  lib_ringz

section Ord
variable (O : ORing K)

theorem upg (h10 : K.one ≠ K.zero) (x Q P c : R) (hx0 : O.le K.zero x) (h : O.le K.zero (K.mul (K.mul x (K.mul x x)) Q))
    (hQ : K.add Q (K.mul (K.mul x (K.mul x x)) P) = c) (hc : O.le K.one c) : O.le K.zero Q := by
  cases O.le_total K.zero Q with
  | inl h' => exact h'
  | inr h' =>
    have hx3 : O.le K.zero (K.mul x (K.mul x x)) := mul_nn K O hx0 (mul_nn K O hx0 hx0)
    have hne : K.mul x (K.mul x x) ≠ K.zero := fun e => by
      rw [e] at hQ
      have e2 : K.add Q (K.mul K.zero P) = Q := by lib_ring
      rw [e2] at hQ
      rw [hQ] at h'
      exact h10 (O.le_antisymm _ _ (O.le_trans _ _ _ hc h') (LibLCHeat.zero_le_one K O))
    apply O.pos_cancel _ _ _ hx3 hne
    have e : K.mul K.zero (K.mul x (K.mul x x)) = K.zero := by lib_ring
    rw [e, K.mul_comm]; exact h

theorem q6 (h10 : K.one ≠ K.zero) (m : Nat) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) :
    O.le K.zero (K.mul (K.mul x (K.mul x x)) (qk K x (2 * m + 5))) := by
  have hv := sub_nn K O x hx1
  have hcm := cast_nn K O m
  have hq : O.le K.zero (hqE K (4 * m + 8) (al6 K (castN K m)) (be6 K (castN K m) x) (ga6 K (castN K m) x) x) := by
    have hc : O.le K.one (K.mul (castN K 4) (eC K (castN K m))) := by
      have e : K.mul (castN K 4) (eC K (castN K m)) = K.add K.one (K.add (castN K 285119)
          (K.mul (castN K 4) (K.mul (castN K m) (K.add (castN K 109872) (K.mul (castN K m) (K.add (castN K 63264) (K.mul (castN K m) (K.add (castN K 16128) (K.mul (castN K m) (castN K 1536)))))))))) := by
        unfold eC; lib_ringz
      rw [e]
      apply one_le_add K O
      repeat' (first | exact hcm | exact cast_nn K O _ | apply add_nn K O | apply mul_nn K O)
    apply cancel_r K O h10 _ _ hc
    have e : K.mul (hqE K (4 * m + 8) (al6 K (castN K m)) (be6 K (castN K m) x) (ga6 K (castN K m) x) x)
          (K.mul (castN K 4) (eC K (castN K m)))
        = K.mul (K.mul (castN K 4) (eC K (castN K m)))
          (sub K (sub K (K.mul (al6 K (castN K m)) (K.mul (DD6 K (castN K m) x (sub K K.one x)) (DD6 K (castN K m) x (sub K K.one x))))
            (K.mul (be6 K (castN K m) x) (K.mul (K.mul (castN K 6) (K.mul x (K.mul x x))) (DD6 K (castN K m) x (sub K K.one x)))))
            (K.mul (ga6 K (castN K m) x) (K.mul (K.mul (castN K 6) (K.mul x (K.mul x x))) (K.mul (castN K 6) (K.mul x (K.mul x x)))))) := by
      unfold hqE
      rw [D6_DD6]
      unfold six
      lib_ringz
    rw [e, cert6]
    repeat' (first | exact hx0 | exact hv | exact hcm | exact cast_nn K O _ | exact pw_nn' K O x hx0 _ | exact pw_nn' K O _ hv _ | exact sq_nn K O _ | apply add_nn K O | apply mul_nn K O)
  have hα : O.le K.zero (al6 K (castN K m)) := by
    unfold al6; repeat' (first | exact hcm | exact cast_nn K O _ | apply add_nn K O | apply mul_nn K O)
  have hγ : O.le K.zero (ga6 K (castN K m) x) := by
    unfold ga6; repeat' (first | exact hx0 | exact hcm | exact cast_nn K O _ | apply add_nn K O | apply mul_nn K O)
  have c := core K O h10 (4 * m + 8) _ _ _ x hα hγ hx0 hx1 hq
  have e : K.mul (K.mul x (K.mul x x)) (qk K x (2 * m + 5))
      = K.mul (K.mul x (K.mul x x)) (sub K (sub K (al6 K (castN K m)) (K.mul (be6 K (castN K m) x) (pw K x (4 * m + 8 + 3))))
          (K.mul (ga6 K (castN K m) x) (K.mul (pw K x (4 * m + 8 + 3)) (pw K x (4 * m + 8 + 3))))) := by
    unfold qk al6 be6 ga6 kk6
    rw [show 2 * (2 * m + 5) + 1 = 4 * m + 8 + 3 by lib_nat, show 2 * (2 * m + 5) + 3 = (4 * m + 8 + 3) + 2 by lib_nat,
      show 4 * (2 * m + 5) + 4 = ((4 * m + 8 + 3) + (4 * m + 8 + 3)) + 2 by lib_nat,
      show pw K x ((4 * m + 8 + 3) + 2) = K.mul (K.mul (pw K x (4 * m + 8 + 3)) x) x from rfl,
      show pw K x ((4 * m + 8 + 3) + (4 * m + 8 + 3) + 2) = K.mul (K.mul (pw K x ((4 * m + 8 + 3) + (4 * m + 8 + 3))) x) x from rfl,
      LibChebPow.pw_add K x (4 * m + 8 + 3) (4 * m + 8 + 3),
      show castN K (2 * m + 5) = K.add (K.mul (castN K 2) (castN K m)) (castN K 5) by rw [LibRingZ.castN_add', LibRingZ.castN_mul']]
    unfold sub
    lib_ringz
  rw [e]; exact c

theorem q4 (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) :
    O.le K.zero (K.mul (K.mul x (K.mul x x)) (qk K x 3)) := by
  have hv := sub_nn K O x hx1
  have hq : O.le K.zero (hqE K 4 (castN K 3) (sub K (castN K 30) (K.mul (castN K 32) (K.mul x x))) (K.mul (castN K 5) (K.mul x x)) x) := by
    apply cancel_r K O h10 _ (castN K 64) (one_le_cast K O 63)
    rw [K.mul_comm, cert4]
    repeat' (first | exact hx0 | exact hv | exact cast_nn K O _ | exact pw_nn' K O x hx0 _ | exact pw_nn' K O _ hv _ | exact sq_nn K O _ | apply add_nn K O | apply mul_nn K O)
  have c := core K O h10 4 _ _ _ x (cast_nn K O 3) (mul_nn K O (cast_nn K O 5) (mul_nn K O hx0 hx0)) hx0 hx1 hq
  have e : K.mul (K.mul x (K.mul x x)) (qk K x 3)
      = K.mul (K.mul x (K.mul x x)) (sub K (sub K (castN K 3) (K.mul (sub K (castN K 30) (K.mul (castN K 32) (K.mul x x))) (pw K x (4 + 3))))
          (K.mul (K.mul (castN K 5) (K.mul x x)) (K.mul (pw K x (4 + 3)) (pw K x (4 + 3))))) := by
    unfold qk
    rw [show pw K x (2 * 3 + 3) = K.mul (K.mul (pw K x 7) x) x from rfl,
      show pw K x (4 * 3 + 4) = K.mul (K.mul (pw K x (7 + 7)) x) x from rfl,
      LibChebPow.pw_add K x 7 7]
    show K.mul (K.mul x (K.mul x x)) (K.add (K.add (K.add (castN K 3) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (K.mul (castN K 3) (castN K 3)) (K.add (castN K 3) (castN K 3)))) (pw K x 7))))
      (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add (castN K 3) K.one) (K.add (castN K 3) K.one))) (K.mul (K.mul (pw K x 7) x) x)))
      (K.neg (K.mul (K.add (castN K 3) (K.add K.one K.one)) (K.mul (K.mul (K.mul (pw K x 7) (pw K x 7)) x) x)))) = _
    unfold sub
    lib_ringz
  rw [e]; exact c

theorem q2 (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) :
    O.le K.zero (K.mul (K.mul x (K.mul x x)) (qk K x 1)) := by
  have hv := sub_nn K O x hx1
  have hq : O.le K.zero (hqE K 0 (castN K 1) (sub K (castN K 6) (K.mul (castN K 8) (K.mul x x))) (K.mul (castN K 3) (K.mul x x)) x) := by
    apply cancel_r K O h10 _ (castN K 64) (one_le_cast K O 63)
    rw [K.mul_comm, cert2]
    repeat' (first | exact hx0 | exact hv | exact cast_nn K O _ | exact pw_nn' K O x hx0 _ | exact pw_nn' K O _ hv _ | exact sq_nn K O _ | apply add_nn K O | apply mul_nn K O)
  have c := core K O h10 0 _ _ _ x (cast_nn K O 1) (mul_nn K O (cast_nn K O 3) (mul_nn K O hx0 hx0)) hx0 hx1 hq
  have e : K.mul (K.mul x (K.mul x x)) (qk K x 1)
      = K.mul (K.mul x (K.mul x x)) (sub K (sub K (castN K 1) (K.mul (sub K (castN K 6) (K.mul (castN K 8) (K.mul x x))) (pw K x (0 + 3))))
          (K.mul (K.mul (castN K 3) (K.mul x x)) (K.mul (pw K x (0 + 3)) (pw K x (0 + 3))))) := by
    unfold qk
    rw [show pw K x (2 * 1 + 3) = K.mul (K.mul (pw K x 3) x) x from rfl,
      show pw K x (4 * 1 + 4) = K.mul (K.mul (pw K x (3 + 3)) x) x from rfl,
      LibChebPow.pw_add K x 3 3]
    show K.mul (K.mul x (K.mul x x)) (K.add (K.add (K.add (castN K 1) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (K.mul (castN K 1) (castN K 1)) (K.add (castN K 1) (castN K 1)))) (pw K x 3))))
      (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add (castN K 1) K.one) (K.add (castN K 1) K.one))) (K.mul (K.mul (pw K x 3) x) x)))
      (K.neg (K.mul (K.add (castN K 1) (K.add K.one K.one)) (K.mul (K.mul (K.mul (pw K x 3) (pw K x 3)) x) x)))) = _
    unfold sub
    lib_ringz
  rw [e]; exact c

theorem qk_odd (x : R) (i : Nat) : qk K x (2 * i) = qpoly K x i := by
  unfold qk qpoly
  rw [show 2 * (2 * i) + 1 = 4 * i + 1 by lib_nat, show 2 * (2 * i) + 3 = 4 * i + 3 by lib_nat,
    show 4 * (2 * i) + 4 = 8 * i + 4 by lib_nat,
    show castN K (2 * i) = K.add (castN K i) (castN K i) by rw [show 2 * i = i + i by lib_nat, LibRingZ.castN_add']]
  lib_ringz

theorem par2 : ∀ j : Nat, (∃ i, j = 2 * i) ∨ (∃ i, j = 2 * i + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | j + 1 => by
    rcases par2 j with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inr ⟨i, by rw [hi]⟩
    · exact Or.inl ⟨i + 1, by rw [hi]; lib_nat⟩

/-- 0 ≤ x³Q_k for every k = j + 1 ≥ 2. -/
theorem qk3 (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (j : Nat) :
    O.le K.zero (K.mul (K.mul x (K.mul x x)) (qk K x (j + 1))) := by
  rcases par2 (j + 1) with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [hi, qk_odd]
    match i, hi with
    | 0, hi => exact Nat.noConfusion hi
    | 1, _ => exact q3 K O h10 x hx0 hx1
    | m + 2, _ => exact q5 K O h10 m x hx0 hx1
  · rw [hi]
    match i with
    | 0 => exact q2 K O h10 x hx0 hx1
    | 1 => exact q4 K O h10 x hx0 hx1
    | m + 2 => rw [show 2 * (m + 2) + 1 = 2 * m + 5 by lib_nat]; exact q6 K O h10 m x hx0 hx1

/-- **Every Q_k is nonnegative on [0, 1].** -/
theorem qk_nonneg (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) :
    ∀ j, O.le K.zero (qk K x j)
  | 0 => by
    have e : qk K x 0 = K.mul (K.mul (castN K 2) (K.mul x (K.mul x x))) (sub K K.one x) := by
      unfold qk
      rw [show pw K x (2 * 0 + 1) = K.mul K.one x from rfl,
        show pw K x (2 * 0 + 3) = K.mul (K.mul (K.mul K.one x) x) x from rfl,
        show pw K x (4 * 0 + 4) = K.mul (K.mul (K.mul (K.mul K.one x) x) x) x from rfl,
        show castN K 0 = K.zero from rfl]
      unfold sub; lib_ringz
    rw [e]
    exact mul_nn K O (mul_nn K O (cast_nn K O 2) (mul_nn K O hx0 (mul_nn K O hx0 hx0))) (sub_nn K O x hx1)
  | j + 1 => by
    apply upg K O h10 x (qk K x (j + 1))
      (K.add (K.mul (K.mul (K.add K.one K.one) (K.add (K.mul (castN K (j + 1)) (castN K (j + 1))) (K.add (castN K (j + 1)) (castN K (j + 1))))) (pw K x (2 * j)))
        (K.add (K.neg (K.mul (K.mul (K.add K.one K.one) (K.mul (K.add (castN K (j + 1)) K.one) (K.add (castN K (j + 1)) K.one))) (pw K x (2 * j + 2))))
          (K.mul (K.add (castN K (j + 1)) (K.add K.one K.one)) (pw K x (4 * j + 5)))))
      (castN K (j + 1)) hx0 (qk3 K O h10 x hx0 hx1 j) _ (one_le_cast K O j)
    unfold qk
    rw [show 2 * (j + 1) + 1 = 2 * j + 3 by lib_nat, show 2 * (j + 1) + 3 = (2 * j + 2) + 3 by lib_nat,
      show 4 * (j + 1) + 4 = (4 * j + 5) + 3 by lib_nat,
      show pw K x (2 * j + 3) = K.mul (K.mul (K.mul (pw K x (2 * j)) x) x) x from rfl,
      show pw K x ((2 * j + 2) + 3) = K.mul (K.mul (K.mul (pw K x (2 * j + 2)) x) x) x from rfl,
      show pw K x ((4 * j + 5) + 3) = K.mul (K.mul (K.mul (pw K x (4 * j + 5)) x) x) x from rfl]
    lib_ring

/-- **Full Gaussian variance sum.** 0 ≤ x ≤ 1 ⇒ (N+1)x^{(N+1)²} + N x^{N²} − x ≤ Σ_{k=1}^{N} 2x^{k²}(1 − k²(1 − x²)). -/
theorem fullsum_lower (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (N : Nat) :
    O.le (sub K (K.add (K.mul (castN K (N + 1)) (pw K x ((N + 1) * (N + 1)))) (K.mul (castN K N) (pw K x (N * N)))) x)
      (ssum K (fT K x) N) := by
  rw [tel_full K x N]
  have s := ssum_nn K O (fun j => K.mul (pw K x (j * j)) (qk K x j)) N
    (fun j _ => mul_nn K O (pw_nn' K O x hx0 _) (qk_nonneg K O h10 x hx0 hx1 j)) N (Nat.le_refl N)
  have h := O.add_le_add _ _ _ _ s (O.le_refl (sub K (K.add (K.mul (castN K (N + 1)) (pw K x ((N + 1) * (N + 1)))) (K.mul (castN K N) (pw K x (N * N)))) x))
  have e : K.add K.zero (sub K (K.add (K.mul (castN K (N + 1)) (pw K x ((N + 1) * (N + 1)))) (K.mul (castN K N) (pw K x (N * N)))) x)
      = sub K (K.add (K.mul (castN K (N + 1)) (pw K x ((N + 1) * (N + 1)))) (K.mul (castN K N) (pw K x (N * N)))) x := by lib_ring
  rw [e] at h; exact h

end Ord

end LibThetaFullTel

#print axioms LibThetaFullTel.tel_full
#print axioms LibThetaFullTel.cert6
#print axioms LibThetaFullTel.qk_nonneg
#print axioms LibThetaFullTel.fullsum_lower

#print axioms LibThetaFullTel.e_a
#print axioms LibThetaFullTel.e_b
#print axioms LibThetaFullTel.e_c
#print axioms LibThetaFullTel.stepF
#print axioms LibThetaFullTel.castN_4m8
#print axioms LibThetaFullTel.D6_DD6
#print axioms LibThetaFullTel.cert4
#print axioms LibThetaFullTel.cert2
#print axioms LibThetaFullTel.upg
#print axioms LibThetaFullTel.q6
#print axioms LibThetaFullTel.q4
#print axioms LibThetaFullTel.q2
#print axioms LibThetaFullTel.qk_odd
#print axioms LibThetaFullTel.par2
#print axioms LibThetaFullTel.qk3
