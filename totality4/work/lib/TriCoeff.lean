/-
  lib/TriCoeff.lean — T46 shared library, cycle 531 (G198): all coefficients of an upper triangular n×n local factor.

  Any commutative ring, t : Nat → R:
    cf n k        x^k coefficient of Π_{i<n}(1 − t_i x) (cf (n+1) (k+1) = cf n (k+1) − t_n cf n k)
    ev f N x      Σ_{k<N} f k x^k (own recursion)
    cf_top        k > n ⇒ cf n k = 0
    ev_mul        g 0 = f 0, g (k+1) = f (k+1) − t f k ⇒ ev g (N+1) = ev f (N+1) − t x ev f N
    prod_ev       Π_{i<n}(1 − t_i x) = Σ_{k≤n} cf n k x^k
    tri_coeff     T upper triangular ⇒ det(I − xT) = Σ_{k≤n} cf n k x^k   (t_i = T_ii; cf n k = (−1)^k e_k)
  Lean 4 core only, no axioms.
-/
import lib.Dsum22

namespace LibTriCoeff
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibTriEuler

variable {R : Type} (K : CRing R) (t : Nat → R)

def cf : Nat → Nat → R
  | 0, 0 => K.one
  | 0, _ + 1 => K.zero
  | _ + 1, 0 => K.one
  | n + 1, k + 1 => K.add (cf n (k + 1)) (K.neg (K.mul (t n) (cf n k)))

def ev (f : Nat → R) (x : R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (ev f x N) (K.mul (f N) (pw K x N))

theorem cf_zero : ∀ n, cf K t n 0 = K.one
  | 0 => rfl
  | _ + 1 => rfl

theorem cf_top : ∀ n k, n < k → cf K t n k = K.zero
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    show K.add (cf K t n (k + 1)) (K.neg (K.mul (t n) (cf K t n k))) = K.zero
    rw [cf_top n (k + 1) (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self k)),
      cf_top n k (Nat.lt_of_succ_lt_succ h)]
    lib_ring

theorem ev_mul (f g : Nat → R) (s x : R) (h0 : g 0 = f 0) (hs : ∀ k, g (k + 1) = K.add (f (k + 1)) (K.neg (K.mul s (f k)))) :
    ∀ N, ev K g x (N + 1) = K.add (ev K f x (N + 1)) (K.neg (K.mul (K.mul s x) (ev K f x N)))
  | 0 => by
    show K.add K.zero (K.mul (g 0) K.one) = K.add (K.add K.zero (K.mul (f 0) K.one)) (K.neg (K.mul (K.mul s x) K.zero))
    rw [h0]; lib_ring
  | N + 1 => by
    show K.add (ev K g x (N + 1)) (K.mul (g (N + 1)) (K.mul (pw K x N) x))
      = K.add (K.add (K.add (ev K f x N) (K.mul (f N) (pw K x N))) (K.mul (f (N + 1)) (K.mul (pw K x N) x)))
          (K.neg (K.mul (K.mul s x) (K.add (ev K f x N) (K.mul (f N) (pw K x N)))))
    rw [ev_mul f g s x h0 hs N, hs N]
    show K.add (K.add (K.add (ev K f x N) (K.mul (f N) (pw K x N))) (K.neg (K.mul (K.mul s x) (ev K f x N))))
        (K.mul (K.add (f (N + 1)) (K.neg (K.mul s (f N)))) (K.mul (pw K x N) x)) = _
    generalize ev K f x N = E; generalize pw K x N = P
    lib_ring

/-- **Π_{i<n}(1 − t_i x) = Σ_{k≤n} cf n k x^k.** -/
theorem prod_ev (x : R) : ∀ n, prodN K (fun i => K.add K.one (K.neg (K.mul (t i) x))) n = ev K (cf K t n) x (n + 1)
  | 0 => by show K.one = K.add K.zero (K.mul K.one K.one); lib_ring
  | n + 1 => by
    rw [prodN_last, prod_ev x n,
      ev_mul K (cf K t n) (cf K t (n + 1)) (t n) x (by rw [cf_zero, cf_zero]) (fun k => rfl) (n + 1)]
    show _ = K.add (K.add (ev K (cf K t n) x (n + 1)) (K.mul (cf K t n (n + 1)) (pw K x (n + 1)))) _
    rw [cf_top K t n (n + 1) (Nat.lt_succ_self n)]
    generalize ev K (cf K t n) x (n + 1) = E; generalize pw K x (n + 1) = P
    lib_ring

/-- **T upper triangular: det(I − xT) = Σ_{k≤n} cf n k x^k.** -/
theorem tri_coeff (n : Nat) (T : Nat → Nat → R) (x : R) (hT : ∀ i j, j < i → i < n → T i j = K.zero) :
    det K n (imx K T x) = ev K (cf K (fun i => T i i) n) x (n + 1) := by
  rw [tri_euler K T x n hT]; exact prod_ev K (fun i => T i i) x n

end LibTriCoeff

#print axioms LibTriCoeff.cf_top
#print axioms LibTriCoeff.ev_mul
#print axioms LibTriCoeff.prod_ev
#print axioms LibTriCoeff.tri_coeff

#print axioms LibTriCoeff.cf_zero
