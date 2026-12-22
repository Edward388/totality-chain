/-
  lib/acc/AccSymGlue.lean — T46 shared library, P vs NP cell 5' (round 294, W37: BBR comparison, glue). Avoids W44 and W39
  as AccSymWr. A symmetric polynomial modulo p is w ↦ Σ_i c_i·C(w, j0 + i) (spv). By Lucas periodicity (AccChPer) its zero
  set modulo a prime p = k + 1 is periodic with period p^a once it uses binomials of order < p^a (spv_shift, zero_per_a,
  zero_per_b). Feeding the mod-2 part (period 2^a) and the mod-3 part (period 3^b) into AccSymWr.period_lin gives
  sym_glue: a symmetric MOD_6 polynomial (mod-2 coefficients cs2 with |cs2| ≤ 2^a, mod-3 coefficients cs3 with
  |cs3| ≤ 3^b) that weakly represents MOD_q on counts 0..N has N < q·2^a or N < q·3^b; with 2^a ≤ 2d + 1, 3^b ≤ 3d + 2
  for degree d this is degree ≥ ~N/(3q) — linear, unlike the O(√N) for OR (Barrington–Beigel–Rudich 1994, Thm 2.1).
    spv, md_of_cgp, spv_shift, zero_per_a, zero_per_b, sym_glue
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymWr
import lib.acc.AccSymBlock

namespace LibAccSymGlue
open LibMod LibAccBinom LibAccLucasP LibAccDigitsP LibAccChPer

/-- Σ_i c_i · C(w, j + i). -/
def spv : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | c :: cs, w, j => c * ch w j + spv cs w (j + 1)

theorem md_of_cgp {p x y : Nat} (hp : 0 < p) (h : CgP p x y) : md p x = md p y :=
  match h with
  | ⟨u, v, e⟩ => by
    rw [← md_add_mul hp x u, e, md_add_mul hp y v]

theorem spv_shift (k : Nat) (hp : LibZp.Prime1 k) (a w t : Nat) :
    ∀ cs j, j + cs.length ≤ (k + 1) ^ a → CgP (k + 1) (spv cs (w + (k + 1) ^ a * t) j) (spv cs w j)
  | [], _, _ => cgp_refl _ 0
  | c :: cs, j, h => by
    have h1 : j < (k + 1) ^ a := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right j cs.length)) h
    have h2 : (j + 1) + cs.length ≤ (k + 1) ^ a := by
      have e : (j + 1) + cs.length = j + (cs.length + 1) := by lib_nat
      rw [e]; exact h
    exact cgp_add (LibAccSymBlock.cgp_mulL c (chp_shift k hp a w t j h1)) (spv_shift k hp a w t cs (j + 1) h2)

theorem zero_per_a (k : Nat) (hp : LibZp.Prime1 k) (a : Nat) (cs : List Nat) (hl : cs.length ≤ (k + 1) ^ a) (s : Nat)
    (h : md (k + 1) (spv cs (md ((k + 1) ^ a) s) 0) = 0) : md (k + 1) (spv cs s 0) = 0 := by
  have hP : 0 < (k + 1) ^ a := LibPrimePow.pow_pos (posP k) a
  have e : s = md ((k + 1) ^ a) s + (k + 1) ^ a * dv ((k + 1) ^ a) s := by
    have sp := spec ((k + 1) ^ a) s
    generalize md ((k + 1) ^ a) s = r at sp ⊢
    generalize dv ((k + 1) ^ a) s = d at sp ⊢
    rw [sp]; lib_nat
  have hl' : 0 + cs.length ≤ (k + 1) ^ a := (Nat.zero_add cs.length).symm ▸ hl
  have c := md_of_cgp (posP k) (spv_shift k hp a (md ((k + 1) ^ a) s) (dv ((k + 1) ^ a) s) cs 0 hl')
  rw [← e] at c
  rw [c]; exact h

theorem zero_per_b (k : Nat) (hp : LibZp.Prime1 k) (a : Nat) (cs : List Nat) (hl : cs.length ≤ (k + 1) ^ a) (s : Nat)
    (h : md (k + 1) (spv cs s 0) = 0) : md (k + 1) (spv cs (md ((k + 1) ^ a) s) 0) = 0 := by
  have e : s = md ((k + 1) ^ a) s + (k + 1) ^ a * dv ((k + 1) ^ a) s := by
    have sp := spec ((k + 1) ^ a) s
    generalize md ((k + 1) ^ a) s = r at sp ⊢
    generalize dv ((k + 1) ^ a) s = d at sp ⊢
    rw [sp]; lib_nat
  have hl' : 0 + cs.length ≤ (k + 1) ^ a := (Nat.zero_add cs.length).symm ▸ hl
  have c := md_of_cgp (posP k) (spv_shift k hp a (md ((k + 1) ^ a) s) (dv ((k + 1) ^ a) s) cs 0 hl')
  rw [← e] at c
  rw [← c]; exact h

/-- **Symmetric MOD_6 weak representations of MOD_q need linear period.** -/
theorem sym_glue (cs2 cs3 : List Nat) (a b q N : Nat) (h2 : cs2.length ≤ (1 + 1) ^ a) (h3 : cs3.length ≤ (2 + 1) ^ b)
    (hq0 : 0 < q) (hc : ∀ d, d ∣ q → d ∣ (2 + 1) ^ b → d = 1) (hq : md q ((1 + 1) ^ a) ≠ 0)
    (hz : ∀ s, s ≤ N → md q s = 0 → md (1 + 1) (spv cs2 s 0) = 0 ∧ md (2 + 1) (spv cs3 s 0) = 0)
    (hn : ∀ s, s ≤ N → md (1 + 1) (spv cs2 s 0) = 0 → md (2 + 1) (spv cs3 s 0) = 0 → md q s = 0) :
    N < q * (1 + 1) ^ a ∨ N < q * (2 + 1) ^ b :=
  LibAccSymWr.period_lin (fun s => md (1 + 1) (spv cs2 s 0) = 0) (fun s => md (2 + 1) (spv cs3 s 0) = 0)
    ((1 + 1) ^ a) ((2 + 1) ^ b) q N (LibPrimePow.pow_pos (posP 1) a) (LibPrimePow.pow_pos (posP 2) b) hq0
    (zero_per_a 1 LibAccSymBlock.prime1_one a cs2 h2) (zero_per_a 2 LibAccSymBlock.prime1_two b cs3 h3)
    (zero_per_b 2 LibAccSymBlock.prime1_two b cs3 h3) hz hn hc hq

end LibAccSymGlue

#print axioms LibAccSymGlue.md_of_cgp
#print axioms LibAccSymGlue.spv_shift
#print axioms LibAccSymGlue.zero_per_a
#print axioms LibAccSymGlue.zero_per_b
#print axioms LibAccSymGlue.sym_glue
