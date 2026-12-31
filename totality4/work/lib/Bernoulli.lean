/-
  lib/Bernoulli.lean — T46 shared library: Bernoulli's inequality from the Weierstrass products (ordered ring).

    prod1p_rep    Π over (t, …, t) of (1 + x) = (1 + t)^n
    prod1m_rep    Π over (t, …, t) of (1 − x) = (1 − t)^n
    bernoulli_p   t ≥ 0:        1 + n t ≤ (1 + t)^n
    bernoulli_m   0 ≤ t ≤ 1:    1 − n t ≤ (1 − t)^n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Weierstrass
import lib.PsumRange

namespace LibBernoulli
open DetChain LibRing LibNewton YMChain LibPascalLC LibEsymSumProd LibWeierstrass

variable {R : Type} (K : CRing R) (O : ORing K)

theorem prod1p_rep (t : R) : ∀ n, prod1p K (List.replicate n t) = pw K (K.add K.one t) n
  | 0 => rfl
  | n + 1 => by
    show K.mul (K.add K.one t) (prod1p K (List.replicate n t)) = K.mul (pw K (K.add K.one t) n) (K.add K.one t)
    rw [prod1p_rep t n]; lib_ring

theorem prod1m_rep (t : R) : ∀ n, prod1m K (List.replicate n t) = pw K (sub K K.one t) n
  | 0 => rfl
  | n + 1 => by
    show K.mul (sub K K.one t) (prod1m K (List.replicate n t)) = K.mul (pw K (sub K K.one t) n) (sub K K.one t)
    rw [prod1m_rep t n]; lib_ring

theorem mem_rep {t x : R} : ∀ {n : Nat}, List.Mem x (List.replicate n t) → x = t
  | 0, h => nomatch h
  | n + 1, h => by
    have h' : List.Mem x (t :: List.replicate n t) := h
    cases h' with
    | head => rfl
    | tail _ hm => exact mem_rep hm

theorem bernoulli_p (t : R) (ht : O.le K.zero t) (n : Nat) :
    O.le (K.add K.one (K.mul (castN K n) t)) (pw K (K.add K.one t) n) := by
  have h := prod1p_ge K O (List.replicate n t) (fun x hm => by rw [mem_rep hm]; exact ht)
  rw [LibPsumRange.psum_rep K t 1 n, prod1p_rep K t n] at h
  exact congr_le K O (show K.add K.one (K.mul (castN K n) (pw K t 1)) = K.add K.one (K.mul (castN K n) t) by
    show K.add K.one (K.mul (castN K n) (K.mul K.one t)) = _; lib_ring) rfl h

theorem bernoulli_m (t : R) (h0 : O.le K.zero t) (h1 : O.le t K.one) (n : Nat) :
    O.le (sub K K.one (K.mul (castN K n) t)) (pw K (sub K K.one t) n) := by
  have h := prod1m_ge K O (List.replicate n t) (fun x hm => by rw [mem_rep hm]; exact ⟨h0, h1⟩)
  rw [LibPsumRange.psum_rep K t 1 n, prod1m_rep K t n] at h
  exact congr_le K O (show sub K K.one (K.mul (castN K n) (pw K t 1)) = sub K K.one (K.mul (castN K n) t) by
    show sub K K.one (K.mul (castN K n) (K.mul K.one t)) = _; unfold sub; lib_ring) rfl h

end LibBernoulli

#print axioms LibBernoulli.prod1p_rep
#print axioms LibBernoulli.mem_rep
#print axioms LibBernoulli.bernoulli_p
#print axioms LibBernoulli.bernoulli_m

#print axioms LibBernoulli.prod1m_rep
