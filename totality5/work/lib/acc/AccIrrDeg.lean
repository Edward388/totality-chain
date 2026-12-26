/-
  lib/acc/AccIrrDeg.lean — T46 shared library (window-5 request IrrExists, step P3): for an irreducible monic G = h ++ [1]
  of degree d over finite-field data B (|B| = Q), the class Y of x in k[x]/(G) satisfies Y^(Q^d) = Y (G divides
  x^(Q^d) - x), and if Y^(Q^n) = Y with n >= 1 then d <= n (a field with Q^d elements whose elements are all roots of
  x^(Q^n) - x has at most Q^n elements).
    ev_mono, ev_xmx, roots_pow     x^(M+2) - x as a list; a field all of whose elements are roots has <= M + 2 elements
    els_len, usz_pos               |els| = usz + 1 and usz >= 1
    pow_le_cancel                  Q >= 2, Q^d <= Q^n  =>  d <= n
    fer_Y                          Y^(Q^d) = Y in k[x]/(G), G irreducible of degree d
    deg_le                         Y^(Q^n) = Y, n >= 1, G irreducible of degree d  =>  d <= n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIrrFix

namespace LibAccIrrDeg
open DetChain LibRing LibKumTower LibKumTowerList LibKumUnits LibPoly
open Found.Mot60 (mk)
open PolQuot (QT qred qRing)
open LibAccFFPoly (bField ffPoly ffPoly_spec)

section
variable {R : Type} (K : CRing R)

/-- x^M as a coefficient list. -/
def mono : Nat → List R
  | 0 => [K.one]
  | M + 1 => K.zero :: mono M

theorem ev_mono (x : R) : ∀ M, ev K (mono K M) x = pw K x M
  | 0 => by show K.add K.one (K.mul x K.zero) = K.one; lib_ring
  | M + 1 => by
    show K.add K.zero (K.mul x (ev K (mono K M) x)) = K.mul (pw K x M) x
    rw [ev_mono x M]
    generalize pw K x M = u
    lib_ring

/-- x^(M+2) - x as a coefficient list. -/
def xmx (M : Nat) : List R := K.zero :: K.neg K.one :: mono K M

theorem ev_xmx (x : R) (M : Nat) : ev K (xmx K M) x = K.add (pw K x (M + 2)) (K.neg x) := by
  show K.add K.zero (K.mul x (K.add (K.neg K.one) (K.mul x (ev K (mono K M) x)))) = K.add (K.mul (K.mul (pw K x M) x) x) (K.neg x)
  rw [ev_mono]
  generalize pw K x M = u
  lib_ring

theorem len_mono : ∀ M, (mono K M).length = M + 1
  | 0 => rfl
  | M + 1 => by show (mono K M).length + 1 = M + 1 + 1; rw [len_mono M]

end

section
variable {T : Type} (L : FFData T)

/-- **a field all of whose elements are roots of x^(M+2) - x has at most M + 2 elements.** -/
theorem roots_pow (M : Nat) (hw : ∀ w : T, pw L.K w (M + 2) = w) : L.els.length ≤ M + 2 := by
  cases Nat.lt_or_ge (M + 2) L.els.length with
  | inr hg => exact hg
  | inl hl =>
    have hlen : (xmx L.K M).length ≤ L.els.length := by
      show (mono L.K M).length + 1 + 1 ≤ L.els.length
      rw [len_mono]
      exact hl
    have hz := allZ_of_roots L.K L.nozd L.els (xmx L.K M) L.dist hlen (fun x _ => by
      rw [ev_xmx, hw x]
      generalize x = u
      lib_ring)
    have e : L.K.neg L.K.one = L.K.zero := hz.2.1
    exact (L.one_ne (by
      calc L.K.one = L.K.neg (L.K.neg L.K.one) := by lib_ring
        _ = L.K.neg L.K.zero := by rw [e]
        _ = L.K.zero := by lib_ring)).elim

theorem els_len : L.els.length = usz L + 1 := by
  have t := len_erase L.dec L.K.zero (L.comp L.K.zero) L.dist
  rw [LibAccFinFermat.len_eq, LibAccFinFermat.len_eq] at t
  exact t.symm

theorem usz_pos : 1 ≤ usz L := by
  have hm := mem_erase L.dec L.K.zero L.one_ne (L.comp L.K.one)
  show 1 ≤ (erase L.dec L.K.zero L.els).length
  generalize erase L.dec L.K.zero L.els = l at hm
  cases l with
  | nil => exact absurd hm List.not_mem_nil
  | cons a t => exact Nat.succ_le_succ (Nat.zero_le _)

end

theorem pow_pos1 (Q : Nat) (hQ : 1 ≤ Q) : ∀ n, 1 ≤ Q ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    show 1 ≤ Q ^ n * Q
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one 1).symm) (Nat.mul_le_mul (pow_pos1 Q hQ n) hQ)

theorem pow_lt_succ (Q : Nat) (hQ : 2 ≤ Q) (n : Nat) : Q ^ n < Q ^ (n + 1) := by
  show Q ^ n < Q ^ n * Q
  have h1 := pow_pos1 Q (Nat.le_trans (Nat.le_succ 1) hQ) n
  have h2 : Q ^ n * 2 ≤ Q ^ n * Q := Nat.mul_le_mul (Nat.le_refl _) hQ
  have h3 : Q ^ n < Q ^ n * 2 := by
    generalize Q ^ n = a at h1
    show a < a * 2
    have : a * 2 = a + a := by lib_nat
    rw [this]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.add_le_add_left h1 a)
  exact Nat.lt_of_lt_of_le h3 h2

theorem pow_mono (Q : Nat) (hQ : 1 ≤ Q) (a : Nat) : ∀ k, Q ^ a ≤ Q ^ (a + k)
  | 0 => Nat.le_refl _
  | k + 1 => by
    show Q ^ a ≤ Q ^ (a + k) * Q
    exact Nat.le_trans (pow_mono Q hQ a k) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul (Nat.le_refl _) hQ))

theorem pow_one_eq (Q : Nat) : Q = Q ^ 1 := by show Q = 1 * Q; lib_nat

/-- **Q >= 2 and Q^d <= Q^n  =>  d <= n.** -/
theorem pow_le_cancel (Q : Nat) (hQ : 2 ≤ Q) (d n : Nat) (h : Q ^ d ≤ Q ^ n) : d ≤ n := by
  cases Nat.lt_or_ge n d with
  | inr hg => exact hg
  | inl hl =>
    obtain ⟨k, hk⟩ := Nat.le.dest hl
    have t1 := pow_lt_succ Q hQ n
    have t2 := pow_mono Q (Nat.le_trans (Nat.le_succ 1) hQ) (n + 1) k
    rw [hk] at t2
    exact absurd (Nat.lt_of_lt_of_le t1 (Nat.le_trans t2 h)) (Nat.lt_irrefl _)

section
variable {R : Type} (B : FFData R) (h : List R)

/-- **G irreducible of degree d divides x^(Q^d) - x**: Y^(Q^d) = Y. -/
theorem fer_Y (hI : ResField.Irr B.K (bField B) h) (hh : 1 ≤ h.length) :
    pw (qRing B.K (bField B) h) (qred B.K (bField B) h (mk B.K (bField B).Z [B.K.zero, B.K.one])) ((usz B + 1) ^ h.length)
      = qred B.K (bField B) h (mk B.K (bField B).Z [B.K.zero, B.K.one]) := by
  rw [← (ffPoly_spec B h hI hh).2]
  exact LibAccIrrFix.fer_all (ffPoly B h hI hh) _

/-- **an irreducible factor of x^(Q^n) - x has degree at most n.** -/
theorem deg_le (hI : ResField.Irr B.K (bField B) h) (hh : 1 ≤ h.length) (n : Nat) (hn : 1 ≤ n)
    (hY : pw (qRing B.K (bField B) h) (qred B.K (bField B) h (mk B.K (bField B).Z [B.K.zero, B.K.one])) ((usz B + 1) ^ n)
      = qred B.K (bField B) h (mk B.K (bField B).Z [B.K.zero, B.K.one])) : h.length ≤ n := by
  have hQ : 2 ≤ usz B + 1 := Nat.succ_le_succ (usz_pos B)
  have hall := LibAccIrrFix.fix_Q B h n hY
  obtain ⟨k, hk⟩ := Nat.le.dest hn
  have h2 : 2 ≤ (usz B + 1) ^ n := by
    rw [← hk]
    exact Nat.le_trans hQ (Nat.le_trans (Nat.le_of_eq (pow_one_eq (usz B + 1)))
      (pow_mono (usz B + 1) (Nat.le_trans (Nat.le_succ 1) hQ) 1 k))
  obtain ⟨M, hM⟩ := Nat.le.dest h2
  have hM' : (usz B + 1) ^ n = M + 2 := by rw [← hM]; lib_nat
  have r := roots_pow (ffPoly B h hI hh) M (fun w => by rw [← hM']; exact hall w)
  rw [els_len, (ffPoly_spec B h hI hh).2, ← hM'] at r
  exact pow_le_cancel (usz B + 1) hQ _ _ r

end

end LibAccIrrDeg

#print axioms LibAccIrrDeg.ev_mono
#print axioms LibAccIrrDeg.ev_xmx
#print axioms LibAccIrrDeg.len_mono
#print axioms LibAccIrrDeg.roots_pow
#print axioms LibAccIrrDeg.els_len
#print axioms LibAccIrrDeg.usz_pos
#print axioms LibAccIrrDeg.pow_pos1
#print axioms LibAccIrrDeg.pow_lt_succ
#print axioms LibAccIrrDeg.pow_mono
#print axioms LibAccIrrDeg.pow_one_eq
#print axioms LibAccIrrDeg.pow_le_cancel
#print axioms LibAccIrrDeg.fer_Y
#print axioms LibAccIrrDeg.deg_le
