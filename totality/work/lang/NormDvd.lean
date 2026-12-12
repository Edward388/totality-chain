/-
  lang/NormDvd — the divisibility half of Trager norms (LGL P2d-0, T4): a determinant whose columns, weighted by the
  powers of θ, sum to G times the column of powers, is a multiple of G. Over any commutative ring S: if the columns
  t_0, t_1, …, t_(m−1) satisfy, on every row j < m,
      t_0(j) + θ t_1(j) + θ² t_2(j) + … = G · θ^j,
  then
      det m (t_0, t_1, …) = G · det m ((θ^j)_j, t_1, …).                                   (norm_dvd)
  Applied to the transposed multiplication matrix of g over K[x] = Q[x][y]/(h), with θ the class of y, this gives
  g(θ) | N(g). The argument is that of found/Mot54 (adding the weighted columns to the first one keeps the
  determinant, DetNChain.det_comb and sum_in_Q), followed by linearity in the first column (det_lin).
    pw, wL           powers θ^j, and the weights θ, θ², … for the columns after the first
    norm_dvd         the identity above
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import DetNChain
import lib.RingTac

namespace NormDvd

open DetChain DetN

variable {R : Type} (K : CRing R)

/-- θ^j. -/
def pw (x : R) : Nat → R
  | 0 => K.one
  | j + 1 => K.mul (pw x j) x

/-- the weights a, a·θ, a·θ², … (t entries). -/
def wL (x : R) : R → Nat → List R
  | _, 0 => []
  | a, t + 1 => a :: wL x (K.mul a x) t

/-- **g(θ) divides the norm**: det (t_0, t_1, …) = G · det ((θ^j), t_1, …). -/
theorem norm_dvd (m : Nat) (t0 : Nat → R) (Ts : List (Nat → R)) (hl : (t0 :: Ts).length = m) (θ G : R)
    (h : ∀ j, j < m → comb K ((K.one, t0) :: zipL (wL K θ θ Ts.length) Ts) j = K.mul G (pw K θ j)) :
    det K m (t0 :: Ts) = K.mul G (det K m ((fun j => pw K θ j) :: Ts)) := by
  have hl' : ([] ++ t0 :: Ts).length = m := hl
  have e1 : det K m ([] ++ comb K ((K.one, t0) :: zipL (wL K θ θ Ts.length) Ts) :: Ts) = det K m ([] ++ t0 :: Ts) := by
    rw [det_comb K m [] Ts t0 hl']
    have hs : sumC K m [] Ts (zipL (wL K θ θ Ts.length) Ts) = K.zero :=
      sum_in_Q K m [] t0 Ts [] (wL K θ θ Ts.length) hl
    show K.add (K.mul K.one (det K m ([] ++ t0 :: Ts))) (sumC K m [] Ts (zipL (wL K θ θ Ts.length) Ts)) = _
    rw [hs, K.one_mul, add_zero' K]
  have e2 : det K m ([] ++ comb K ((K.one, t0) :: zipL (wL K θ θ Ts.length) Ts) :: Ts)
      = det K m ([] ++ clin K G (fun j => pw K θ j) K.zero (fun j => pw K θ j) :: Ts) := by
    apply det_congr K m
    refine ⟨fun j hj => ?_, peq_refl m Ts⟩
    rw [h j hj]
    show K.mul G (pw K θ j) = K.add (K.mul G (pw K θ j)) (K.mul K.zero (pw K θ j))
    lib_ring
  show det K m ([] ++ t0 :: Ts) = _
  rw [← e1, e2, det_lin K m [] Ts (fun j => pw K θ j) (fun j => pw K θ j) G K.zero hl']
  show K.add (K.mul G (det K m ((fun j => pw K θ j) :: Ts))) (K.mul K.zero (det K m ((fun j => pw K θ j) :: Ts)))
    = K.mul G (det K m ((fun j => pw K θ j) :: Ts))
  lib_ring

end NormDvd

#print axioms NormDvd.norm_dvd
