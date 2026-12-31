/-
  lib/Fp2Fermat.lean — T46 shared library, cycle 43: Fermat for 𝔽_{p²} and norm = (p+1)-th power.

  p = 2m + 3 prime, n a nonsquare, Q = 𝔽_p[√n]:
    conj_conj          x̄̄ = x
    nonsq_euler        n nonsquare ⇒ n^((p−1)/2) = −1
    frob_q             x^p = x̄
    fermat_q           x^(p²) = x
    fermat_q_unit      x ≠ 0 ⇒ x^(p² − 1) = 1
    norm_pw            x^(p+1) = (N x, 0)
  (On top of QuadExt.frob_conj, Euler.pw_mul_r, Fp2.q_noZD.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Fp2

namespace LibFp2F
open DetChain LibRing LibMod LibZp LibEulerCrit LibQuad LibFp2

variable (m : Nat) (hp : Prime1 (k m)) (n : ZN (k m)) (hn : ∀ b, (znR (k m)).mul b b ≠ n)

omit hp hn in
theorem conj_conj (x : ZN (k m) × ZN (k m)) : conj (F m) (conj (F m) x) = x :=
  pext rfl (by show (F m).neg ((F m).neg x.2) = x.2; exact neg_neg' (F m) _)

include hp hn

omit hp in
theorem n_ne_zero : n ≠ (F m).zero := by
  intro e; apply hn (F m).zero; rw [e]; exact mul_zero (F m) _

theorem nonsq_euler : pw (F m) n (m + 1) = (F m).neg (F m).one := by
  cases LibEuler.euler_pm (m + 1) hp n (n_ne_zero m n hn) with
  | inr h => exact h
  | inl h =>
    obtain ⟨b, hb⟩ := (euler_criterion m hp n (n_ne_zero m n hn)).1 h
    exact absurd hb (hn b)

/-- x^p = x̄. -/
theorem frob_q (x : ZN (k m) × ZN (k m)) : pw (Q m n) x (k m + 1) = conj (F m) x :=
  frob_conj m hp n (nonsq_euler m hp n hn) x

/-- **Fermat (𝔽_{p²}).** x^(p²) = x. -/
theorem fermat_q (x : ZN (k m) × ZN (k m)) : pw (Q m n) x ((k m + 1) * (k m + 1)) = x := by
  rw [LibEuler.pw_mul_r, frob_q m hp n hn, frob_q m hp n hn, conj_conj]

/-- x ≠ 0 ⇒ x^(p² − 1) = 1. -/
theorem fermat_q_unit (x : ZN (k m) × ZN (k m)) (hx : x ≠ (Q m n).zero) (e : Nat)
    (he : e + 1 = (k m + 1) * (k m + 1)) : pw (Q m n) x e = (Q m n).one := by
  have h := fermat_q m hp n hn x
  rw [← he] at h
  -- x^e · x = x = 1 · x ⇒ (x^e − 1) x = 0
  have h0 : (Q m n).mul (sub (Q m n) (pw (Q m n) x e) (Q m n).one) x = (Q m n).zero := by
    have : (Q m n).mul (sub (Q m n) (pw (Q m n) x e) (Q m n).one) x
        = sub (Q m n) ((Q m n).mul (pw (Q m n) x e) x) x := by lib_ring
    rw [this]
    show sub (Q m n) (pw (Q m n) x (e + 1)) x = (Q m n).zero
    rw [h]; lib_ring
  cases q_noZD m hp n hn _ _ h0 with
  | inl h1 => exact LibVieta.sub_zero_eq (Q m n) _ _ h1
  | inr h2 => exact absurd h2 hx

/-- **Norm = (p+1)-th power.** x^(p+1) = (N x, 0). -/
theorem norm_pw (x : ZN (k m) × ZN (k m)) : pw (Q m n) x (k m + 1 + 1) = (norm (F m) n x, (F m).zero) := by
  show (Q m n).mul (pw (Q m n) x (k m + 1)) x = _
  rw [frob_q m hp n hn, (Q m n).mul_comm, mul_conj]

end LibFp2F

#print axioms LibFp2F.nonsq_euler
#print axioms LibFp2F.frob_q
#print axioms LibFp2F.fermat_q
#print axioms LibFp2F.fermat_q_unit
#print axioms LibFp2F.norm_pw

#print axioms LibFp2F.conj_conj
#print axioms LibFp2F.n_ne_zero
