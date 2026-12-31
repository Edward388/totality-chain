/-
  lib/SU2Char2.lean — T46 shared library, cycle 563 (G260, G263): corollaries for SU(2) characters.

  Any commutative ring:
    cg_char_swap   χ_{j+m} · χ_j = Σ_{i≤j} d^{j−i} χ_{m+2i}        (swapped version)
    cg_su2         d = 1 (SU(2)): χ_j χ_{j+m} = Σ_{i≤j} χ_{m+2i}
    chi_h          t = α + β, d = αβ ⇒ χ_k = h_k(α, β)          (HeckeDiag.u_hS; character = complete homogeneous symmetric polynomial, without diagonalization)
    chi_one_sq     χ₁² = χ₂ + d                                   (j = 1, m = 0 of cg_char)
    pc n k         character coefficients of tⁿ: pc (n+1) 0 = d·pc n 1, pc (n+1) (k+1) = pc n k + d·pc n (k+2)    (G261)
    pow_chi        tⁿ = Σ_{k≤n} pc n k · χ_k    (for d = 1, the χ₁ version of Migdal p ↦ pᵐ; the coefficients are ballot numbers)
  Lean 4 core only, no axioms.
-/
import lib.SU2Char

namespace LibSU2Char2
open DetChain LibRing LibPow2 LibTridiagConst LibSU2Char

variable {R : Type} (K : CRing R) (t d : R)

theorem cg_char_swap (j m : Nat) : K.mul (chi K t d (j + m)) (chi K t d j) = cgS K t d j m := by
  rw [← (cg_char K t d j).1 m]; generalize chi K t d (j + m) = a; generalize chi K t d j = b; lib_ring

/-- The sum for the d = 1 version. -/
def cg1 : Nat → Nat → R
  | 0, m => chi K t K.one m
  | j + 1, m => K.add (cg1 j m) (chi K t K.one (m + (j + 1) + (j + 1)))

theorem cgS_one : ∀ j m, cgS K t K.one j m = cg1 K t j m
  | 0, _ => rfl
  | j + 1, m => by
    show K.add (K.mul K.one (cgS K t K.one j m)) _ = K.add (cg1 K t j m) _
    rw [cgS_one j m]; generalize cg1 K t j m = a; generalize chi K t K.one (m + (j + 1) + (j + 1)) = b; lib_ring

/-- **SU(2): χ_j χ_{j+m} = Σ_{i≤j} χ_{m+2i}.** -/
theorem cg_su2 (j m : Nat) : K.mul (chi K t K.one j) (chi K t K.one (j + m)) = cg1 K t j m :=
  ((cg_char K t K.one j).1 m).trans (cgS_one K t j m)

/-- **χ_k(α+β, αβ) = h_k(α, β).** -/
theorem chi_h (α β : R) (k : Nat) : chi K (K.add α β) (K.mul α β) k = hS K α β k :=
  (LibHeckeDiag.u_hS K α β k).1

/-- **χ₁² = χ₂ + d.** -/
theorem chi_one_sq : K.mul (chi K t d 1) (chi K t d 1) = K.add (chi K t d 2) d := by
  show K.mul (K.add (K.mul t K.one) (K.neg (K.mul d K.zero))) (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))
    = K.add (K.add (K.mul t (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))) (K.neg (K.mul d K.one))) d
  lib_ring

/-- Σ_{k<N} f_k χ_k. -/
def ev (f : Nat → R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (ev f N) (K.mul (f N) (chi K t d N))

/-- Σ_{k<N} f_k χ_{k+1}. -/
def ev1 (f : Nat → R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (ev1 f N) (K.mul (f N) (chi K t d (N + 1)))

theorem t_ev (f : Nat → R) : ∀ N, K.mul t (ev K t d f (N + 1)) = K.add (ev1 K t d f (N + 1)) (K.mul d (ev K t d (fun k => f (k + 1)) N))
  | 0 => by
    show K.mul t (K.add K.zero (K.mul (f 0) K.one)) = K.add (K.add K.zero (K.mul (f 0) (K.add (K.mul t K.one) (K.neg (K.mul d K.zero))))) (K.mul d K.zero)
    lib_ring
  | N + 1 => by
    show K.mul t (K.add (ev K t d f (N + 1)) (K.mul (f (N + 1)) (chi K t d (N + 1))))
      = K.add (K.add (ev1 K t d f (N + 1)) (K.mul (f (N + 1)) (chi K t d (N + 2))))
          (K.mul d (K.add (ev K t d (fun k => f (k + 1)) N) (K.mul (f (N + 1)) (chi K t d N))))
    have h := t_ev f N
    rw [chi_rec]
    generalize ev K t d f (N + 1) = E at h ⊢
    generalize ev1 K t d f (N + 1) = E1 at h ⊢
    generalize ev K t d (fun k => f (k + 1)) N = E2 at h ⊢
    have e : K.mul t E = K.add E1 (K.mul d E2) := h
    rw [show K.mul t (K.add E (K.mul (f (N + 1)) (chi K t d (N + 1)))) = K.add (K.mul t E) (K.mul (f (N + 1)) (K.mul t (chi K t d (N + 1)))) by lib_ring, e]
    generalize chi K t d (N + 1) = c1; generalize chi K t d N = c0
    lib_ring

theorem ev_split (f : Nat → R) : ∀ M, ev K t d f (M + 1) = K.add (f 0) (ev1 K t d (fun k => f (k + 1)) M)
  | 0 => by show K.add K.zero (K.mul (f 0) K.one) = K.add (f 0) K.zero; lib_ring
  | M + 1 => by
    show K.add (ev K t d f (M + 1)) (K.mul (f (M + 1)) (chi K t d (M + 1)))
      = K.add (f 0) (K.add (ev1 K t d (fun k => f (k + 1)) M) (K.mul (f (M + 1)) (chi K t d (M + 1))))
    rw [ev_split f M]
    generalize ev1 K t d (fun k => f (k + 1)) M = E; generalize chi K t d (M + 1) = c; lib_ring

theorem ev1_add (f g : Nat → R) : ∀ M, ev1 K t d (fun k => K.add (f k) (g k)) M = K.add (ev1 K t d f M) (ev1 K t d g M)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | M + 1 => by
    show K.add (ev1 K t d (fun k => K.add (f k) (g k)) M) (K.mul (K.add (f M) (g M)) (chi K t d (M + 1))) = _
    rw [ev1_add f g M]
    show _ = K.add (K.add (ev1 K t d f M) (K.mul (f M) (chi K t d (M + 1)))) (K.add (ev1 K t d g M) (K.mul (g M) (chi K t d (M + 1))))
    generalize ev1 K t d f M = a; generalize ev1 K t d g M = b; generalize chi K t d (M + 1) = c; lib_ring

theorem ev1_smul (c : R) (f : Nat → R) : ∀ M, ev1 K t d (fun k => K.mul c (f k)) M = K.mul c (ev1 K t d f M)
  | 0 => by show K.zero = K.mul c K.zero; lib_ring
  | M + 1 => by
    show K.add (ev1 K t d (fun k => K.mul c (f k)) M) (K.mul (K.mul c (f M)) (chi K t d (M + 1))) = K.mul c (K.add (ev1 K t d f M) (K.mul (f M) (chi K t d (M + 1))))
    rw [ev1_smul c f M]; generalize ev1 K t d f M = a; generalize chi K t d (M + 1) = x; lib_ring

/-- Character coefficients of tⁿ. -/
def pc : Nat → Nat → R
  | 0, 0 => K.one
  | 0, _ + 1 => K.zero
  | n + 1, 0 => K.mul d (pc n 1)
  | n + 1, k + 1 => K.add (pc n k) (K.mul d (pc n (k + 2)))

theorem pc_top : ∀ n k, n < k → pc K d n k = K.zero
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    show K.add (pc K d n k) (K.mul d (pc K d n (k + 2))) = K.zero
    rw [pc_top n k (Nat.lt_of_succ_lt_succ h), pc_top n (k + 2) (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_of_lt (Nat.lt_succ_self k)))]
    lib_ring

/-- **tⁿ = Σ_{k≤n} pc n k · χ_k.** -/
theorem pow_chi : ∀ n, pw K t n = ev K t d (pc K d n) (n + 1)
  | 0 => by show K.one = K.add K.zero (K.mul K.one K.one); lib_ring
  | n + 1 => by
    show K.mul (pw K t n) t = _
    rw [pow_chi n, show K.mul (ev K t d (pc K d n) (n + 1)) t = K.mul t (ev K t d (pc K d n) (n + 1)) by
      generalize ev K t d (pc K d n) (n + 1) = E; lib_ring, t_ev, ev_split]
    -- right side: pc (n+1) 0 + ev1 (k ↦ pc n k + d pc n (k+2)) (n+1)
    show _ = K.add (K.mul d (pc K d n 1)) (ev1 K t d (fun k => K.add (pc K d n k) (K.mul d (pc K d n (k + 2)))) (n + 1))
    rw [ev1_add, ev1_smul]
    -- of the form ev (pc n ∘ s) n = pc n 1 + ev1 (pc n ∘ s ∘ s) (n − 1): split into n = 0 and n+1
    have key : K.mul d (ev K t d (fun k => pc K d n (k + 1)) n)
        = K.add (K.mul d (pc K d n 1)) (K.mul d (ev1 K t d (fun k => pc K d n (k + 2)) (n + 1))) := by
      cases n with
      | zero =>
        show K.mul d K.zero = K.add (K.mul d (pc K d 0 1)) (K.mul d (K.add K.zero (K.mul (pc K d 0 2) (chi K t d 1))))
        show K.mul d K.zero = K.add (K.mul d K.zero) (K.mul d (K.add K.zero (K.mul K.zero (chi K t d 1))))
        lib_ring
      | succ n' =>
        rw [ev_split K t d (fun k => pc K d (n' + 1) (k + 1)) n']
        show _ = K.add (K.mul d (pc K d (n' + 1) 1)) (K.mul d (K.add (K.add (ev1 K t d (fun k => pc K d (n' + 1) (k + 2)) n')
          (K.mul (pc K d (n' + 1) (n' + 2)) (chi K t d (n' + 1)))) (K.mul (pc K d (n' + 1) (n' + 1 + 2)) (chi K t d (n' + 1 + 1)))))
        rw [pc_top K d (n' + 1) (n' + 2) (Nat.lt_succ_self _), pc_top K d (n' + 1) (n' + 1 + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))]
        show K.mul d (K.add (pc K d (n' + 1) 1) (ev1 K t d (fun k => pc K d (n' + 1) (k + 2)) n')) = _
        generalize ev1 K t d (fun k => pc K d (n' + 1) (k + 2)) n' = E
        generalize pc K d (n' + 1) 1 = p
        lib_ring
    rw [key]
    generalize ev1 K t d (pc K d n) (n + 1) = A
    generalize ev1 K t d (fun k => pc K d n (k + 2)) (n + 1) = B
    generalize pc K d n 1 = p
    lib_ring

end LibSU2Char2

#print axioms LibSU2Char2.cg_char_swap
#print axioms LibSU2Char2.cg_su2
#print axioms LibSU2Char2.chi_h
#print axioms LibSU2Char2.chi_one_sq
#print axioms LibSU2Char2.pow_chi

#print axioms LibSU2Char2.cgS_one
#print axioms LibSU2Char2.t_ev
#print axioms LibSU2Char2.ev_split
#print axioms LibSU2Char2.ev1_add
#print axioms LibSU2Char2.ev1_smul
#print axioms LibSU2Char2.pc_top
