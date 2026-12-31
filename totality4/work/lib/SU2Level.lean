/-
  lib/SU2Level.lean — T46 shared library: level-k truncation of SU(2) characters (Verlinde fusion, algebraic form).
  Characters chi_n = chi_n(t, 1) (d = 1) over any commutative ring, under the level-k relation chi_(k+1) = 0.
    pw_one          1^n = 1
    level_refl      i + j = k  ->  chi_(k+2+j) = - chi_i                 (reflection about k+1)
    level_sq        chi_k * chi_k = 1
    level_anti      chi_(n+k+2) = - chi_k * chi_n                        (antiperiodicity)
    level_period    chi_(n+2(k+2)) = chi_n                               (periodicity)
    cgS_split       cgS (a+s+1) m = cgS a m + cgS s (m+2a+2)             (d = 1)
    level_block     m + s = k + 1  ->  cgS s m = 0                       (symmetric block about k+1 cancels)
    level_fusion    chi_j chi_(j+m) = cgS a m when j = a+s+1, m+2a+2+s = k+1  (truncated Clebsch-Gordan)
    ising_*         level 2 (chi_3 = 0): chi_1^2 = 1 + chi_2, chi_1 chi_2 = chi_1, chi_2^2 = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2Cassini

namespace LibSU2Level
open DetChain LibRing LibSU2Char

variable {R : Type} (K : CRing R) (t : R)

theorem pw_one : ∀ n, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul (pw K K.one n) K.one = K.one
    rw [pw_one n]; lib_ring

theorem chi_one : chi K t K.one 1 = t := by
  show K.add (K.mul t K.one) (K.neg (K.mul K.one K.zero)) = t
  lib_ring

theorem rec1 (n : Nat) : chi K t K.one (n + 2) = K.add (K.mul t (chi K t K.one (n + 1))) (K.neg (chi K t K.one n)) := by
  rw [chi_rec]; generalize chi K t K.one (n + 1) = a; generalize chi K t K.one n = b; lib_ring

theorem refl_pair (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) : ∀ j,
    (∀ i, i + j = k → chi K t K.one (k + 2 + j) = K.neg (chi K t K.one i))
    ∧ (∀ i, i + (j + 1) = k → chi K t K.one (k + 2 + (j + 1)) = K.neg (chi K t K.one i))
  | 0 => by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have e : i = k := hi
      subst e
      show chi K t K.one (i + 2) = _
      rw [rec1, hz]; generalize chi K t K.one i = a; lib_ring
    · subst hi
      have h2 : chi K t K.one (i + 2) = K.zero := hz
      have e1 : chi K t K.one (i + 1 + 2 + (0 + 1)) = K.add (K.mul t (chi K t K.one (i + 3))) (K.neg (chi K t K.one (i + 2))) := rec1 K t (i + 2)
      have e2 : chi K t K.one (i + 3) = K.add (K.mul t (chi K t K.one (i + 2))) (K.neg (chi K t K.one (i + 1))) := rec1 K t (i + 1)
      have e3 := rec1 K t i
      rw [h2] at e3
      rw [show i + (0 + 1) + 2 + (0 + 1) = i + 1 + 2 + (0 + 1) by lib_nat, e1, e2, h2]
      have e4 : K.mul t (chi K t K.one (i + 1)) = chi K t K.one i := by
        have e5 : K.mul t (chi K t K.one (i + 1))
            = K.add (K.add (K.mul t (chi K t K.one (i + 1))) (K.neg (chi K t K.one i))) (chi K t K.one i) := by
          generalize K.mul t (chi K t K.one (i + 1)) = a; generalize chi K t K.one i = b; lib_ring
        rw [e5, ← e3]; generalize chi K t K.one i = b; lib_ring
      generalize chi K t K.one (i + 1) = a at *
      generalize chi K t K.one i = b at *
      rw [← e4]; lib_ring
  | j + 1 => by
    have ⟨h0, h1⟩ := refl_pair k hz j
    refine ⟨h1, fun i hi => ?_⟩
    have a1 := h1 (i + 1) (by rw [← hi]; lib_nat)
    have a0 := h0 (i + 2) (by rw [← hi]; lib_nat)
    have r := rec1 K t (k + 2 + j)
    rw [show k + 2 + j + 2 = k + 2 + (j + 1 + 1) by lib_nat, show k + 2 + j + 1 = k + 2 + (j + 1) by lib_nat, a1, a0] at r
    rw [r, rec1 K t i]
    generalize chi K t K.one (i + 1) = a; generalize chi K t K.one i = b; lib_ring

/-- **Reflection about k + 1: i + j = k implies chi_(k+2+j) = - chi_i.** -/
theorem level_refl (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) (i j : Nat) (h : i + j = k) :
    chi K t K.one (k + 2 + j) = K.neg (chi K t K.one i) :=
  (refl_pair K t k hz j).1 i h

/-- **chi_k^2 = 1 at level k.** -/
theorem level_sq (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) : K.mul (chi K t K.one k) (chi K t K.one k) = K.one := by
  have c := LibSU2Cassini.cassini K t K.one k
  rw [pw_one, hz, show k + 2 = k + 2 + 0 from rfl, level_refl K t k hz k 0 rfl] at c
  generalize chi K t K.one k = a at c ⊢
  have e : K.mul a a = K.add (K.mul K.zero K.zero) (K.neg (K.mul a (K.neg a))) := by lib_ring
  rw [e]; exact c

theorem anti_pair (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) : ∀ n,
    chi K t K.one (n + k + 2) = K.neg (K.mul (chi K t K.one k) (chi K t K.one n))
    ∧ chi K t K.one (n + 1 + k + 2) = K.neg (K.mul (chi K t K.one k) (chi K t K.one (n + 1)))
  | 0 => by
    have h0 : chi K t K.one (k + 2 + 0) = K.neg (chi K t K.one k) := level_refl K t k hz k 0 rfl
    refine ⟨?_, ?_⟩
    · rw [show 0 + k + 2 = k + 2 + 0 by lib_nat, h0, chi_zero]
      generalize chi K t K.one k = a; lib_ring
    · rw [show 0 + 1 + k + 2 = k + 1 + 2 by lib_nat, rec1, hz, show k + 1 + 1 = k + 2 + 0 by lib_nat, h0, chi_one]
      generalize chi K t K.one k = a; lib_ring
  | n + 1 => by
    have ⟨h0, h1⟩ := anti_pair k hz n
    refine ⟨h1, ?_⟩
    rw [show n + 1 + 1 + k + 2 = (n + k + 2) + 2 by lib_nat, rec1, show n + k + 2 + 1 = n + 1 + k + 2 by lib_nat, h0, h1,
      rec1 K t n]
    generalize chi K t K.one k = a; generalize chi K t K.one (n + 1) = b; generalize chi K t K.one n = c; lib_ring

/-- **Antiperiodicity: chi_(n+k+2) = - chi_k chi_n.** -/
theorem level_anti (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) (n : Nat) :
    chi K t K.one (n + k + 2) = K.neg (K.mul (chi K t K.one k) (chi K t K.one n)) :=
  (anti_pair K t k hz n).1

/-- **Periodicity: chi_(n+2(k+2)) = chi_n.** -/
theorem level_period (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) (n : Nat) :
    chi K t K.one (n + 2 * (k + 2)) = chi K t K.one n := by
  rw [show n + 2 * (k + 2) = (n + k + 2) + k + 2 by lib_nat, level_anti K t k hz, level_anti K t k hz]
  have s := level_sq K t k hz
  generalize chi K t K.one k = a at *; generalize chi K t K.one n = b
  rw [show K.neg (K.mul a (K.neg (K.mul a b))) = K.mul (K.mul a a) b by lib_ring, s]; lib_ring

/-- cgS with d = 1 adds one term at the top. -/
theorem cgS_succ (s m : Nat) : cgS K t K.one (s + 1) m = K.add (cgS K t K.one s m) (chi K t K.one (m + 2 * s + 2)) := by
  show K.add (K.mul K.one (cgS K t K.one s m)) (chi K t K.one (m + (s + 1) + (s + 1))) = _
  rw [show m + (s + 1) + (s + 1) = m + 2 * s + 2 by lib_nat]; generalize cgS K t K.one s m = a; lib_ring

/-- **Split: cgS (a+s+1) m = cgS a m + cgS s (m+2a+2).** -/
theorem cgS_split (a m : Nat) : ∀ s, cgS K t K.one (a + s + 1) m = K.add (cgS K t K.one a m) (cgS K t K.one s (m + 2 * a + 2))
  | 0 => by
    rw [show a + 0 + 1 = a + 1 from rfl, cgS_succ]; rfl
  | s + 1 => by
    rw [show a + (s + 1) + 1 = (a + s + 1) + 1 by lib_nat, cgS_succ, cgS_split a m s, cgS_succ,
      show m + 2 * (a + s + 1) + 2 = m + 2 * a + 2 + 2 * s + 2 by lib_nat]
    generalize cgS K t K.one a m = x; generalize cgS K t K.one s (m + 2 * a + 2) = y; lib_ring

/-- cgS peels at the bottom. -/
theorem cgS_front (m : Nat) : ∀ s, cgS K t K.one (s + 1) m = K.add (chi K t K.one m) (cgS K t K.one s (m + 2))
  | 0 => by
    show K.add (K.mul K.one (chi K t K.one m)) (chi K t K.one (m + 1 + 1)) = K.add (chi K t K.one m) (chi K t K.one (m + 2))
    generalize chi K t K.one m = a; generalize chi K t K.one (m + 1 + 1) = b; lib_ring
  | s + 1 => by
    rw [cgS_succ, cgS_front m s, cgS_succ, show m + 2 * (s + 1) + 2 = m + 2 + 2 * s + 2 by lib_nat]
    generalize chi K t K.one m = a; generalize cgS K t K.one s (m + 2) = b; lib_ring

theorem block_pair (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) : ∀ s,
    (∀ m, m + s = k + 1 → cgS K t K.one s m = K.zero) ∧ (∀ m, m + (s + 1) = k + 1 → cgS K t K.one (s + 1) m = K.zero)
  | 0 => by
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · show chi K t K.one m = K.zero
      have e : m = k + 1 := hm
      rw [e, hz]
    · have e : m = k := Nat.succ.inj hm
      subst e
      rw [cgS_front]
      show K.add (chi K t K.one m) (chi K t K.one (m + 2)) = K.zero
      rw [show m + 2 = m + 2 + 0 from rfl, level_refl K t m hz m 0 rfl]
      generalize chi K t K.one m = a; lib_ring
  | s + 1 => by
    have ⟨h0, h1⟩ := block_pair k hz s
    refine ⟨h1, fun m hm => ?_⟩
    rw [cgS_front, cgS_succ, h0 (m + 2) (by rw [← hm]; lib_nat)]
    have hk : k = m + (s + 1) := (Nat.succ.inj (show m + (s + 1) + 1 = k + 1 by rw [← hm]; lib_nat)).symm
    have r := level_refl K t k hz m (s + 1) hk.symm
    rw [show m + 2 + 2 * s + 2 = k + 2 + (s + 1) by rw [hk]; lib_nat, r]
    generalize chi K t K.one m = a; lib_ring

/-- **A symmetric block about k + 1 cancels: m + s = k + 1 implies cgS s m = 0.** -/
theorem level_block (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) (s m : Nat) (h : m + s = k + 1) :
    cgS K t K.one s m = K.zero :=
  (block_pair K t k hz s).1 m h

/-- **Truncated Clebsch-Gordan (Verlinde fusion at level k):
    chi_j chi_(j+m) = Σ_(i ≤ a) chi_(m+2i) when j = a + s + 1 and m + 2a + 2 + s = k + 1.** -/
theorem level_fusion (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) (a s m : Nat) (h : m + 2 * a + 2 + s = k + 1) :
    K.mul (chi K t K.one (a + s + 1)) (chi K t K.one (a + s + 1 + m)) = cgS K t K.one a m := by
  rw [(cg_char K t K.one (a + s + 1)).1 m, cgS_split, level_block K t k hz s _ h]
  generalize cgS K t K.one a m = x; lib_ring

/-- Ising fusion (level 2): chi_1^2 = 1 + chi_2. -/
theorem ising_11 : K.mul (chi K t K.one 1) (chi K t K.one 1) = K.add K.one (chi K t K.one 2) := by
  have c := (cg_char K t K.one 1).1 0
  rw [c]
  show K.add (K.mul K.one (chi K t K.one 0)) (chi K t K.one (0 + 1 + 1)) = _
  rw [chi_zero]; generalize chi K t K.one (0 + 1 + 1) = b; lib_ring

/-- Ising fusion (level 2): chi_1 chi_2 = chi_1. -/
theorem ising_12 (hz : chi K t K.one 3 = K.zero) : K.mul (chi K t K.one 1) (chi K t K.one 2) = chi K t K.one 1 := by
  have f := level_fusion K t 2 hz 0 0 1 rfl
  rw [show 0 + 0 + 1 + 1 = 2 from rfl] at f
  rw [f]; rfl

/-- Ising fusion (level 2): chi_2^2 = 1. -/
theorem ising_22 (hz : chi K t K.one 3 = K.zero) : K.mul (chi K t K.one 2) (chi K t K.one 2) = K.one :=
  level_sq K t 2 hz

end LibSU2Level

#print axioms LibSU2Level.level_refl
#print axioms LibSU2Level.level_sq
#print axioms LibSU2Level.level_anti
#print axioms LibSU2Level.level_period
#print axioms LibSU2Level.cgS_split
#print axioms LibSU2Level.level_block
#print axioms LibSU2Level.level_fusion
#print axioms LibSU2Level.ising_11
#print axioms LibSU2Level.ising_12
#print axioms LibSU2Level.ising_22

#print axioms LibSU2Level.pw_one
#print axioms LibSU2Level.chi_one
#print axioms LibSU2Level.rec1
#print axioms LibSU2Level.refl_pair
#print axioms LibSU2Level.anti_pair
#print axioms LibSU2Level.cgS_succ
#print axioms LibSU2Level.cgS_front
#print axioms LibSU2Level.block_pair
