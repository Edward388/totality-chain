/-
  ym/FreeLift — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15d8): the covariant averages of a local source are small.
  S are the sites of a torus of four dimensions with the shifts σ_k and τ_k, inverse to each other, and red : ℕ⁴ → S is the reduction, which commutes with the shifts.
    h0_e     the free step of ym/DiaMag with the weights of ym/CurvTel is the average of ym/CycAve on the function continued with the period
    h0n_e    the same for n steps
    cov      **if |f(x)| ≤ s(x) at every site and Σ s = 1, then the covariant average satisfies |(Sⁿ f)(y)| ≤ 2 · 2^(−4 j) at every site y = red(z), z in the box, for n = (N_j + b) + (N_j + a) and every gauge field**
  The constants do not depend on the box nor on the gauge field.  The existence of red for the box of ym/GBox is a hypothesis here, and the observables of DefClos.FamB are not treated.
  FamB, Band0, OneCell and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FreeKer
import ym.CurvTel

namespace FreeLift

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap BlkProd CycAve FreeDec DiaMag
open SU2Char (cN)
open ScaleSys (cn_0 sN)
open NashSeq (Nn db c_db)

/-- the four directions -/
def dr : List Nat := [0, 1, 2, 3]

section
variable {S : Type} (u : Nat → S → H4 Q) (σ τ : Nat → S → S) (hu : ∀ k x, qn ratR (u k x) = ratR.one) (st : ∀ k x, σ k (τ k x) = x)
  (l : Nat) (red : B4 → S) (rU : ∀ k, k < 4 → ∀ b, red (U4 k b) = σ k (red b)) (rD : ∀ k, k < 4 → ∀ b, red (D4 l k b) = τ k (red b))

include st rU rD in
/-- **one free step** -/
theorem h0_e (t : Q) (s : S → Q) (g : B4 → Q) (e : ∀ b, g b = s (red b)) (b : B4) : Sv U4 (D4 l) 4 t g b = H0 (CurvTel.nb u σ τ t dr) s (red b) := by
  have w : ∀ k, k < 4 → vk U4 (D4 l) g k b = ratR.add (ratR.add (s (red b)) (s (red b))) (ratR.neg (ratR.add (s (σ k (red b))) (s (τ k (red b))))) := fun k hk => by
    show PoinLine.sb (PoinLine.sb (g (U4 k (D4 l k b))) (g (D4 l k b))) (PoinLine.sb (g (U4 k b)) (g b)) = _
    rw [e, e, e, e, rU k hk, rU k hk, rD k hk, st]
    unfold PoinLine.sb
    lib_ring
  show PoinLine.sb (g b) (ratR.mul t (ratR.add (ratR.add (ratR.add (ratR.add ratR.zero (vk U4 (D4 l) g 0 b)) (vk U4 (D4 l) g 1 b)) (vk U4 (D4 l) g 2 b)) (vk U4 (D4 l) g 3 b))) =
    ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul t (cN ratR 8)))) (s (red b)))
      (ratR.add (ratR.mul t (s (σ 0 (red b)))) (ratR.add (ratR.mul t (s (τ 0 (red b)))) (ratR.add (ratR.mul t (s (σ 1 (red b)))) (ratR.add (ratR.mul t (s (τ 1 (red b))))
      (ratR.add (ratR.mul t (s (σ 2 (red b)))) (ratR.add (ratR.mul t (s (τ 2 (red b)))) (ratR.add (ratR.mul t (s (σ 3 (red b)))) (ratR.add (ratR.mul t (s (τ 3 (red b)))) ratR.zero))))))))
  have c8 : cN ratR 8 = ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) := by
    show cN ratR (db (db (db 1))) = _
    rw [c_db, c_db, c_db, c1]
    lib_ring
  rw [w 0 (by decide), w 1 (by decide), w 2 (by decide), w 3 (by decide), e, c8]
  generalize s (red b) = x
  generalize s (σ 0 (red b)) = a0
  generalize s (τ 0 (red b)) = b0
  generalize s (σ 1 (red b)) = a1
  generalize s (τ 1 (red b)) = b1
  generalize s (σ 2 (red b)) = a2
  generalize s (τ 2 (red b)) = b2
  generalize s (σ 3 (red b)) = a3
  generalize s (τ 3 (red b)) = b3
  unfold PoinLine.sb
  lib_ring

include st rU rD in
/-- **n free steps** -/
theorem h0n_e (t : Q) (s : S → Q) : ∀ n b, it l t (fun b => s (red b)) n b = H0n (CurvTel.nb u σ τ t dr) s n (red b)
  | 0, _ => rfl
  | n + 1, b => h0_e u σ τ st l red rU rD t (H0n (CurvTel.nb u σ τ t dr) s n) (it l t (fun b => s (red b)) n) (h0n_e t s n) b

theorem sq_mo (x y : Q) (h0 : ratO.le ratR.zero x) (h : ratO.le x y) : ratO.le (ratR.mul x x) (ratR.mul y y) := by
  have a := to_sub ratR ratO _ _ h
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a (nn_add ratR ratO _ _ h0 h0)) (ratO.mul_nonneg _ _ a a)) ?_
  lib_ring

include hu st rU rD in
/-- **the covariant averages of a local source** -/
theorem cov (J : Nat) (hL : ∃ m, l + 1 = m * n2 J) (x0 : Nat) (h16 : ∃ i, x0 = 16 + i) (t : Q) (ht : ratR.mul (cN ratR x0) t = ratR.one)
    (f : S → V3 Q) (s : S → Q) (hM : Mj f s) (hp : Pr4 l (fun b => s (red b))) (h1 : I4 (l + 1) (fun b => s (red b)) = ratR.one)
    (j : Nat) (hj : ∃ i, J = j + i) (a b : Nat) (y1 y2 y3 y4 : Nat) (k1 : y1 ≤ l) (k2 : y2 ≤ l) (k3 : y3 ≤ l) (k4 : y4 ≤ l) :
    ratO.le (nr ratR (Hn (CurvTel.nb u σ τ t dr) f ((Nn x0 j + b) + (Nn x0 j + a)) (red (y1, y2, y3, y4, ())))) (ratR.mul (ratR.add (vj j) (vj j)) (ratR.add (vj j) (vj j))) := by
  have t0 := t_0 x0 h16 t ht
  have t8 : ratO.le (ratR.mul t (cN ratR (dr.length + dr.length))) ratR.one := by
    have q := t_2 x0 h16 t ht
    have c : cN ratR (dr.length + dr.length) = ratR.add (cN ratR 4) (cN ratR 4) := SU2Char.cN_add ratR 4 4
    rw [c]
    exact q
  have i := iter (CurvTel.nb u σ τ t dr) (CurvTel.nb_ok u σ τ hu t t0 dr t8) f s hM ((Nn x0 j + b) + (Nn x0 j + a)) (red (y1, y2, y3, y4, ()))
  have p := FreeKer.ptw l t J hL x0 h16 ht (fun b => s (red b)) hp (fun b => (hM (red b)).1) h1 j hj a b y1 y2 y3 y4 k1 k2 k3 k4
  rw [h0n_e u σ τ st l red rU rD t s] at p
  exact ratO.le_trans _ _ _ i.2 (sq_mo _ _ i.1 p)
end

end FreeLift
#print axioms FreeLift.h0_e
#print axioms FreeLift.h0n_e
#print axioms FreeLift.sq_mo
#print axioms FreeLift.cov
