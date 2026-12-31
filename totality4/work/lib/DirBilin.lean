/-
  lib/DirBilin.lean — T46 shared library, cycle 835 (G831–G833): bilinearity of Dirichlet convolution and the general unit (no multiplicativity hypothesis).

    dconv_add_l, dconv_add_r, dconv_smul_l, dconv_smul_r
    cof_self        cof n n = 1 (n > 0)
    cof_ge2         d ∣ n, 1 ≤ d < n ⇒ cof n d ≥ 2
    dconv_unit_gen  f ⋆ δ = f   (any f, n > 0)
  Lean 4 core only, no axioms.
-/
import lib.DirTwistDist
import lib.PhiFact

namespace LibDirBilin
open DetChain LibRing LibSum LibNewton LibDirConv

variable {R : Type} (K : CRing R)

def fadd (f g : Nat → R) (n : Nat) : R := K.add (f n) (g n)
def fsm (c : R) (f : Nat → R) (n : Nat) : R := K.mul c (f n)

theorem dconv_add_l (f g h : Nat → R) (n : Nat) :
    dconv K (fadd K f g) h n = K.add (dconv K f h n) (dconv K g h n) := by
  unfold dconv
  refine Eq.trans (sum_ext (toSemi K) _ (fun d => K.add (K.mul (f d) (h (LibDivSum.cof n d))) (K.mul (g d) (h (LibDivSum.cof n d))))
    (fun d => by show K.mul (K.add (f d) (g d)) _ = _; generalize f d = a; generalize g d = b; generalize h (LibDivSum.cof n d) = c; lib_ring) _) ?_
  exact sum_add (toSemi K) _ _ _

theorem dconv_add_r (f g h : Nat → R) (n : Nat) :
    dconv K f (fadd K g h) n = K.add (dconv K f g n) (dconv K f h n) := by
  unfold dconv
  refine Eq.trans (sum_ext (toSemi K) _ (fun d => K.add (K.mul (f d) (g (LibDivSum.cof n d))) (K.mul (f d) (h (LibDivSum.cof n d))))
    (fun d => by show K.mul (f d) (K.add (g _) (h _)) = _; generalize f d = a; generalize g (LibDivSum.cof n d) = b; generalize h (LibDivSum.cof n d) = c; lib_ring) _) ?_
  exact sum_add (toSemi K) _ _ _

theorem dconv_smul_l (c : R) (f g : Nat → R) (n : Nat) : dconv K (fsm K c f) g n = K.mul c (dconv K f g n) := by
  unfold dconv
  refine Eq.trans (sum_ext (toSemi K) _ (fun d => K.mul c (K.mul (f d) (g (LibDivSum.cof n d))))
    (fun d => by show K.mul (K.mul c (f d)) _ = _; generalize f d = a; generalize g (LibDivSum.cof n d) = b; lib_ring) _) ?_
  exact (mul_sum (toSemi K) c _ _).symm

theorem dconv_smul_r (c : R) (f g : Nat → R) (n : Nat) : dconv K f (fsm K c g) n = K.mul c (dconv K f g n) := by
  unfold dconv
  refine Eq.trans (sum_ext (toSemi K) _ (fun d => K.mul c (K.mul (f d) (g (LibDivSum.cof n d))))
    (fun d => by show K.mul (f d) (K.mul c _) = _; generalize f d = a; generalize g (LibDivSum.cof n d) = b; lib_ring) _) ?_
  exact (mul_sum (toSemi K) c _ _).symm

theorem big_mul (m c : Nat) : (m + 1) * (c + 2) ≠ m + 1 := fun h => by
  have e : (m + 1) * (c + 2) = (m + 1) * c + m + 1 + (m + 1) := by lib_nat
  rw [e] at h
  have : (m + 1) * c + m + 1 + (m + 1) = 0 + (m + 1) := h.trans (Nat.zero_add _).symm
  have z := LibPhiFact.add_cancel _ _ _ this
  exact Nat.noConfusion z

theorem cof_self (m : Nat) : LibDivSum.cof (m + 1) (m + 1) = 1 := by
  have e := LibDivSum.cof_spec (Nat.zero_lt_succ m) (⟨1, (Nat.mul_one _).symm⟩ : m + 1 ∣ m + 1)
  cases hc : LibDivSum.cof (m + 1) (m + 1) with
  | zero => rw [hc] at e; exact Nat.noConfusion e.symm
  | succ c =>
    cases c with
    | zero => rfl
    | succ c' => rw [hc] at e; exact absurd e (big_mul m c')

theorem cof_ge2 {n d : Nat} (hn : 0 < n) (h1 : 1 ≤ d) (hlt : d < n) (hd : d ∣ n) : 2 ≤ LibDivSum.cof n d := by
  have e := LibDivSum.cof_spec h1 hd
  have hp := LibDivSum.cof_pos hn h1 hd
  cases hc : LibDivSum.cof n d with
  | zero => rw [hc] at hp; exact absurd hp (Nat.lt_irrefl 0)
  | succ c =>
    cases c with
    | zero => rw [hc, Nat.mul_one] at e; rw [e] at hlt; exact absurd hlt (Nat.lt_irrefl n)
    | succ c' => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le c'))

/-- **General unit: f ⋆ δ = f.** -/
theorem dconv_unit_gen (f : Nat → R) : ∀ n, 0 < n → dconv K f (LibDirInverse.ed K) n = f n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | m + 1, _ => by
    have hq : (LibVal.qr (m + 1) (m + 1)).2 = 0 := by
      rw [(LibVal.qr_spec (Nat.zero_lt_succ m) (m + 1)).2]
      exact LibMod.md_zero_of_dvd (Nat.zero_lt_succ m) (⟨1, (Nat.mul_one _).symm⟩ : m + 1 ∣ m + 1)
    show sum (toSemi K) _ (LibDivs.divsUpTo (m + 1) m ++ cond (Nat.beq (LibVal.qr (m + 1) (m + 1)).2 0) [m + 1] []) = _
    rw [hq, sum_append]
    have z : sum (toSemi K) (fun d => K.mul (f d) (LibDirInverse.ed K (LibDivSum.cof (m + 1) d))) (LibDivs.divsUpTo (m + 1) m) = K.zero := by
      refine (sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun d hd => ?_)).trans (sum_zero (toSemi K) _)
      have ⟨h1, hle, hdv⟩ := LibDivs.mem_divsUpTo hd
      show K.mul (f d) (LibDirInverse.ed K (LibDivSum.cof (m + 1) d)) = K.zero
      rw [LibDirInverse.ed_big K _ (cof_ge2 (Nat.zero_lt_succ m) h1 (Nat.lt_succ_of_le hle) hdv)]; generalize f d = a; lib_ring
    rw [z]
    show K.add K.zero (K.add (K.mul (f (m + 1)) (LibDirInverse.ed K (LibDivSum.cof (m + 1) (m + 1)))) K.zero) = _
    rw [cof_self]; show K.add K.zero (K.add (K.mul (f (m + 1)) K.one) K.zero) = _; generalize f (m + 1) = a; lib_ring

end LibDirBilin

#print axioms LibDirBilin.dconv_add_l
#print axioms LibDirBilin.dconv_smul_r
#print axioms LibDirBilin.cof_self
#print axioms LibDirBilin.dconv_unit_gen

#print axioms LibDirBilin.dconv_add_r
#print axioms LibDirBilin.dconv_smul_l
#print axioms LibDirBilin.big_mul
#print axioms LibDirBilin.cof_ge2
