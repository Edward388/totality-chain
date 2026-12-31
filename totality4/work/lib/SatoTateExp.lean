/-
  lib/SatoTateExp.lean — T46 shared library: the expansion of t^k in SU(2) characters chi_n(t, 1) (lib/SU2Char).
  B k n is the multiplicity of chi_n in chi_1^k (the walk count P(k, 0, n) of agent3 ym/SU2Haar); B k 0 is the k-th
  Sato–Tate (Haar) moment of the trace.
    Bf, Bf_succ_zero, Bf_succ_succ   B 0 n = [n = 0], B (k+1) 0 = B k 1, B (k+1) (n+1) = B k (n+2) + B k n
    Bf_vanish     B k (k + 1 + j) = 0
    st_expand     t^k = Σ_(n<k+1) B(k, n) chi_n(t, 1)            (any commutative ring)
    Bf_parity, Bf_odd   B k n = 0 when k and n have different parity; odd moments B(2i+1, 0) = 0
    Bf_catalan    B(2k, 0) = 1, 1, 2, 5, 14, 42, 132, 429 for k ≤ 7;  Bf_diag2: B k k = 1
    chi_two, st_two   chi_n(2, 1) = n + 1;  2^k = Σ_(n<k+1) B(k, n)(n + 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChiStepJ
import lib.ORingShift

namespace LibSatoTateExp
open DetChain YMChain LibORingGeo LibRing

/-- multiplicity of chi_n in chi_1^k (recursion on k only). -/
def Bf : Nat → Nat → Nat
  | 0 => fun n => match n with
    | 0 => 1
    | _ + 1 => 0
  | k + 1 => fun n => match n with
    | 0 => Bf k 1
    | n + 1 => Bf k (n + 2) + Bf k n

theorem Bf_zero_zero : Bf 0 0 = 1 := rfl
theorem Bf_zero_succ (n : Nat) : Bf 0 (n + 1) = 0 := rfl
theorem Bf_succ_zero (k : Nat) : Bf (k + 1) 0 = Bf k 1 := rfl
theorem Bf_succ_succ (k n : Nat) : Bf (k + 1) (n + 1) = Bf k (n + 2) + Bf k n := rfl

theorem Bf_vanish : ∀ k j, Bf k (k + 1 + j) = 0
  | 0, j => by rw [show 0 + 1 + j = j + 1 by lib_nat]; rfl
  | k + 1, j => by
    rw [show k + 1 + 1 + j = (k + 1 + j) + 1 by lib_nat, Bf_succ_succ, show k + 1 + j + 2 = k + 1 + (j + 2) by lib_nat,
      Bf_vanish k (j + 2), Bf_vanish k j]

theorem Bf_diag2 : ∀ k, Bf k k = 1
  | 0 => rfl
  | k + 1 => by
    rw [Bf_succ_succ, Bf_diag2 k, show k + 2 = k + 1 + 1 by lib_nat, Bf_vanish k 1]

/-- parity of a natural number. -/
def par : Nat → Bool
  | 0 => false
  | n + 1 => !(par n)

theorem nn (b : Bool) : (!(!b)) = b := by cases b <;> rfl

/-- **Parity: B k n = 0 when k and n have different parity.** -/
theorem Bf_parity : ∀ k n, par k ≠ par n → Bf k n = 0
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | k + 1, 0, h => by
    rw [Bf_succ_zero]
    exact Bf_parity k 1 (fun e => h (by show (!(par k)) = false; rw [e]; rfl))
  | k + 1, n + 1, h => by
    rw [Bf_succ_succ]
    have h1 : par k ≠ par n := fun e => h (by show (!(par k)) = (!(par n)); rw [e])
    have h2 : par k ≠ par (n + 2) := fun e => h1 (by rw [e]; show (!(!(par n))) = par n; exact nn (par n))
    rw [Bf_parity k (n + 2) h2, Bf_parity k n h1]

theorem par_odd : ∀ i, par (2 * i + 1) = true
  | 0 => rfl
  | i + 1 => by
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by lib_nat]
    show (!(!(par (2 * i + 1)))) = true
    rw [nn, par_odd i]

/-- **Odd moments vanish.** -/
theorem Bf_odd (i : Nat) : Bf (2 * i + 1) 0 = 0 :=
  Bf_parity (2 * i + 1) 0 (fun e => by rw [par_odd] at e; exact Bool.noConfusion e)

theorem Bf_catalan : Bf 0 0 = 1 ∧ Bf 2 0 = 1 ∧ Bf 4 0 = 2 ∧ Bf 6 0 = 5 ∧ Bf 8 0 = 14 ∧ Bf 10 0 = 42 ∧
    Bf 12 0 = 132 ∧ Bf 14 0 = 429 := by decide

section
variable {R : Type} (K : DetChain.CRing R)

def ch (t : R) (n : Nat) : R := LibSU2Char.chi K t K.one n

theorem sN_first (f : Nat → R) : ∀ N, sN K f (N + 1) = K.add (f 0) (sN K (fun n => f (n + 1)) N)
  | 0 => by show K.add K.zero (f 0) = K.add (f 0) K.zero; lib_ring
  | N + 1 => by
    show K.add (sN K f (N + 1)) (f (N + 1)) = K.add (f 0) (K.add (sN K (fun n => f (n + 1)) N) (f (N + 1)))
    rw [sN_first f N]; lib_ring

theorem sN_congr (f g : Nat → R) (h : ∀ n, f n = g n) : ∀ N, sN K f N = sN K g N
  | 0 => rfl
  | N + 1 => by show K.add (sN K f N) (f N) = K.add (sN K g N) (g N); rw [sN_congr f g h N, h N]

theorem sN_add (f g : Nat → R) : ∀ N, sN K (fun n => K.add (f n) (g n)) N = K.add (sN K f N) (sN K g N)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | N + 1 => by
    show K.add (sN K (fun n => K.add (f n) (g n)) N) (K.add (f N) (g N)) = K.add (K.add (sN K f N) (f N)) (K.add (sN K g N) (g N))
    rw [sN_add f g N]; lib_ring

theorem sN_mul_r (f : Nat → R) (c : R) : ∀ N, K.mul (sN K f N) c = sN K (fun n => K.mul (f n) c) N
  | 0 => by show K.mul K.zero c = K.zero; lib_ring
  | N + 1 => by
    show K.mul (K.add (sN K f N) (f N)) c = K.add (sN K (fun n => K.mul (f n) c) N) (K.mul (f N) c)
    rw [← sN_mul_r f c N]; lib_ring

theorem tch_zero (t : R) : K.mul (ch K t 0) t = ch K t 1 := by
  show K.mul K.one t = K.add (K.mul t K.one) (K.neg (K.mul K.one K.zero)); lib_ring

theorem tch_succ (t : R) (n : Nat) : K.mul (ch K t (n + 1)) t = K.add (ch K t (n + 2)) (ch K t n) := by
  unfold ch; rw [LibSU2Char.chi_rec]
  generalize LibSU2Char.chi K t K.one (n + 1) = a; generalize LibSU2Char.chi K t K.one n = b; lib_ring

/-- term B(k, n) chi_n. -/
def F (t : R) (k n : Nat) : R := K.mul (castN K (Bf k n)) (ch K t n)

/-- **t^k in SU(2) characters.** -/
theorem st_expand (t : R) : ∀ k, LibRing.pw K t k = sN K (F K t k) (k + 1)
  | 0 => by
    show K.one = K.add K.zero (K.mul (K.add K.one K.zero) K.one); lib_ring
  | k + 1 => by
    have L1 : LibRing.pw K t (k + 1) = K.mul (sN K (F K t k) (k + 1)) t := by
      show K.mul (LibRing.pw K t k) t = _; rw [st_expand t k]
    rw [L1, sN_mul_r, sN_first]
    -- left side pieces
    have hL : sN K (fun n => K.mul (F K t k (n + 1)) t) k
        = K.add (sN K (fun n => K.mul (castN K (Bf k (n + 1))) (ch K t (n + 2))) k)
            (sN K (fun n => K.mul (castN K (Bf k (n + 1))) (ch K t n)) k) := by
      rw [← sN_add]
      exact sN_congr K _ _ (fun n => by
        show K.mul (K.mul (castN K (Bf k (n + 1))) (ch K t (n + 1))) t = _
        rw [show K.mul (K.mul (castN K (Bf k (n + 1))) (ch K t (n + 1))) t
          = K.mul (castN K (Bf k (n + 1))) (K.mul (ch K t (n + 1)) t) from by lib_ring, tch_succ]
        lib_ring) k
    have h0 : K.mul (F K t k 0) t = K.mul (castN K (Bf k 0)) (ch K t 1) := by
      show K.mul (K.mul (castN K (Bf k 0)) (ch K t 0)) t = _
      rw [show K.mul (K.mul (castN K (Bf k 0)) (ch K t 0)) t = K.mul (castN K (Bf k 0)) (K.mul (ch K t 0) t) from by lib_ring,
        tch_zero]
    rw [hL, h0]
    -- right side
    rw [sN_first]
    have hR : sN K (fun n => F K t (k + 1) (n + 1)) (k + 1)
        = K.add (sN K (fun n => K.mul (castN K (Bf k (n + 2))) (ch K t (n + 1))) (k + 1))
            (sN K (fun n => K.mul (castN K (Bf k n)) (ch K t (n + 1))) (k + 1)) := by
      rw [← sN_add]
      exact sN_congr K _ _ (fun n => by
        show K.mul (castN K (Bf k (n + 2) + Bf k n)) (ch K t (n + 1)) = _
        rw [LibORingShift.castN_add']; lib_ring) (k + 1)
    rw [hR]
    have hA : sN K (fun n => K.mul (castN K (Bf k n)) (ch K t (n + 1))) (k + 1)
        = K.add (K.mul (castN K (Bf k 0)) (ch K t 1)) (sN K (fun n => K.mul (castN K (Bf k (n + 1))) (ch K t (n + 2))) k) :=
      sN_first K _ k
    have hB : sN K (fun n => K.mul (castN K (Bf k (n + 1))) (ch K t n)) (k + 2)
        = K.add (K.mul (castN K (Bf k 1)) (ch K t 0)) (sN K (fun n => K.mul (castN K (Bf k (n + 2))) (ch K t (n + 1))) (k + 1)) :=
      sN_first K (fun n => K.mul (castN K (Bf k (n + 1))) (ch K t n)) (k + 1)
    have hB2 : sN K (fun n => K.mul (castN K (Bf k (n + 1))) (ch K t n)) (k + 2)
        = sN K (fun n => K.mul (castN K (Bf k (n + 1))) (ch K t n)) k := by
      show K.add (K.add (sN K (fun n => K.mul (castN K (Bf k (n + 1))) (ch K t n)) k)
          (K.mul (castN K (Bf k (k + 1))) (ch K t k))) (K.mul (castN K (Bf k (k + 1 + 1))) (ch K t (k + 1))) = _
      rw [show k + 1 = k + 1 + 0 from rfl, Bf_vanish k 0, Bf_vanish k 1]
      show K.add (K.add _ (K.mul K.zero (ch K t k))) (K.mul K.zero (ch K t (k + 1))) = _
      lib_ring
    have hF0 : F K t (k + 1) 0 = K.mul (castN K (Bf k 1)) (ch K t 0) := rfl
    rw [hA, hF0]
    rw [hB2] at hB
    rw [hB]
    generalize sN K (fun n => K.mul (castN K (Bf k (n + 1))) (ch K t (n + 2))) k = A
    generalize sN K (fun n => K.mul (castN K (Bf k (n + 2))) (ch K t (n + 1))) (k + 1) = A2
    lib_ring

theorem chi_two2 : ∀ n, And (ch K (K.add K.one K.one) n = castN K (n + 1)) (ch K (K.add K.one K.one) (n + 1) = castN K (n + 2))
  | 0 => ⟨by show K.one = K.add K.one K.zero; lib_ring,
          by show K.add (K.mul (K.add K.one K.one) K.one) (K.neg (K.mul K.one K.zero)) = K.add K.one (K.add K.one K.zero); lib_ring⟩
  | n + 1 => by
    have ih := chi_two2 n
    refine ⟨ih.2, ?_⟩
    show LibSU2Char.chi K (K.add K.one K.one) K.one (n + 2) = castN K (n + 3)
    rw [LibSU2Char.chi_rec]
    have a := ih.2; have b := ih.1
    unfold ch at a b
    rw [a, b]
    show K.add (K.mul (K.add K.one K.one) (K.add K.one (castN K (n + 1)))) (K.neg (K.mul K.one (castN K (n + 1))))
      = K.add K.one (K.add K.one (castN K (n + 1)))
    lib_ring

/-- **chi_n(2, 1) = n + 1.** -/
theorem chi_two (n : Nat) : ch K (K.add K.one K.one) n = castN K (n + 1) := (chi_two2 K n).1

/-- **Dimension count: 2^k = Σ_n B(k, n) (n + 1).** -/
theorem st_two (k : Nat) :
    LibRing.pw K (K.add K.one K.one) k = sN K (fun n => K.mul (castN K (Bf k n)) (castN K (n + 1))) (k + 1) := by
  rw [st_expand]
  exact sN_congr K _ _ (fun n => by show K.mul _ (ch K _ n) = _; rw [chi_two]) (k + 1)
end

end LibSatoTateExp

#print axioms LibSatoTateExp.Bf_vanish
#print axioms LibSatoTateExp.Bf_diag2
#print axioms LibSatoTateExp.Bf_parity
#print axioms LibSatoTateExp.par_odd
#print axioms LibSatoTateExp.Bf_odd
#print axioms LibSatoTateExp.Bf_catalan
#print axioms LibSatoTateExp.sN_first
#print axioms LibSatoTateExp.sN_congr
#print axioms LibSatoTateExp.sN_add
#print axioms LibSatoTateExp.sN_mul_r
#print axioms LibSatoTateExp.tch_succ
#print axioms LibSatoTateExp.st_expand
#print axioms LibSatoTateExp.chi_two
#print axioms LibSatoTateExp.st_two

#print axioms LibSatoTateExp.Bf_zero_zero
#print axioms LibSatoTateExp.Bf_zero_succ
#print axioms LibSatoTateExp.Bf_succ_zero
#print axioms LibSatoTateExp.Bf_succ_succ
#print axioms LibSatoTateExp.nn
#print axioms LibSatoTateExp.tch_zero
#print axioms LibSatoTateExp.chi_two2
