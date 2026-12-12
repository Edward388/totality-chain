/-
  lib/EsMonoPos.lean — T46 shared library: the exponential partial sums and limits are monotone in x ≥ 0
  (ordered field, 1 ≠ 0).
    et_mono_x               0 ≤ x ≤ y ⇒ x^k/k! ≤ y^k/k!
    es_mono_x               0 ≤ x ≤ y ⇒ Σ_{k<n} x^k/k! ≤ Σ_{k<n} y^k/k!
    lim_le                  a_n ≤ b_n for all n, a → A, b → B ⇒ A ≤ B + e for every e > 0
    exp_lim_mono            0 ≤ x ≤ y, es x → gx, es y → gy ⇒ gx ≤ gy + e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpLimBound

namespace LibEsMonoPos
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibExpBound LibExpMono

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem et_mono_x {x y : R} (hx : P.nn x) (hxy : le K P x y) : ∀ k, le K P (et K P F x k) (et K P F y k)
  | 0 => by
    show P.nn (sub K K.one K.one)
    rw [show sub K K.one K.one = K.zero by unfold sub; lib_ring]; exact P.nn_zero
  | k + 1 => by
    have hc := LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 1)) (castN_ne K P F h10 k)
    have m := le_mul2 K P (et_nn K P F h10 hx k) hx (et_mono_x hx hxy k) hxy
    have t := le_mul_left K P hc m
    show le K P (K.mul (K.mul (et K P F x k) x) (F.inv (castN K (k + 1)))) (K.mul (K.mul (et K P F y k) y) (F.inv (castN K (k + 1))))
    rw [show K.mul (K.mul (et K P F x k) x) (F.inv (castN K (k + 1))) = K.mul (F.inv (castN K (k + 1))) (K.mul (et K P F x k) x) by lib_ring,
      show K.mul (K.mul (et K P F y k) y) (F.inv (castN K (k + 1))) = K.mul (F.inv (castN K (k + 1))) (K.mul (et K P F y k) y) by lib_ring]
    exact t

include h10 in
theorem es_mono_x {x y : R} (hx : P.nn x) (hxy : le K P x y) : ∀ n, le K P (es K P F x n) (es K P F y n)
  | 0 => by
    show P.nn (sub K K.zero K.zero)
    rw [show sub K K.zero K.zero = K.zero by unfold sub; lib_ring]; exact P.nn_zero
  | n + 1 => le_add2 K P (es_mono_x hx hxy n) (et_mono_x K P F h10 hx hxy n)

include F in
theorem lim_le {a b : Nat → R} {A B : R} (hab : ∀ n, le K P (a n) (b n))
    (ha : SConv K P (kSp K P) a A) (hb : SConv K P (kSp K P) b B) :
    ∀ e, PosE K P e → le K P A (K.add B e) := fun e he => by
  have hh := half_pos K P F he
  obtain ⟨N1, h1⟩ := ha _ hh
  obtain ⟨N2, h2⟩ := hb _ hh
  have t1 : P.nn (sub K (half K P F e) (sub K A (a (N1 + N2)))) := (h1 (N1 + N2) (Nat.le_add_right N1 N2)).2
  have t2 : P.nn (sub K (half K P F e) (sub K (b (N1 + N2)) B)) := (h2 (N1 + N2) (Nat.le_add_left N2 N1)).1
  have u := P.nn_add _ _ (P.nn_add _ _ t1 (hab (N1 + N2))) t2
  have q := half_add K P F he
  show P.nn (sub K (K.add B e) A)
  rw [show sub K (K.add B e) A = K.add (K.add (sub K (half K P F e) (sub K A (a (N1 + N2))))
      (sub K (b (N1 + N2)) (a (N1 + N2)))) (sub K (half K P F e) (sub K (b (N1 + N2)) B)) by
    unfold sub; lib_lc K [q] [K.neg K.one]]
  exact u

include h10 in
/-- **The exponential limit is monotone on x ≥ 0** (up to e). -/
theorem exp_lim_mono {x y gx gy : R} (hx : P.nn x) (hxy : le K P x y)
    (hgx : SConv K P (kSp K P) (fun n => es K P F x n) gx) (hgy : SConv K P (kSp K P) (fun n => es K P F y n) gy) :
    ∀ e, PosE K P e → le K P gx (K.add gy e) :=
  lim_le K P F (es_mono_x K P F h10 hx hxy) hgx hgy

end LibEsMonoPos

#print axioms LibEsMonoPos.et_mono_x
#print axioms LibEsMonoPos.es_mono_x
#print axioms LibEsMonoPos.lim_le
#print axioms LibEsMonoPos.exp_lim_mono
