/-
  lib/LegInv.lean — T46 shared library, cycle 236: reciprocal symmetry (palindromicity) of the Hasse polynomial.

  Commutative ring K, Hv h λ = Σ_{i ≤ h} C(h,i)² λ^i (LibLegSymm.Hv):
    sum_rev       Σ_{i < h+1} f(h − i) = Σ_{i < h+1} f(i)
    pw_split      λμ = 1, i ≤ h ⇒ λ^h μ^i = λ^(h − i)
    hasse_inv     λμ = 1 ⇒ Hv h λ = λ^h · Hv h μ
  (Together with LegSymm: λ ↦ 1 − λ, 1/λ — symmetries among the six values of λ in the Legendre family.)
  Lean 4 core only, no axioms.
-/
import lib.LegSymm
import lib.RangePerm

namespace LibLegInv
open DetChain LibRing LibSum LibSemi LibBinom LibLegSymm

theorem sub_lt (h i : Nat) (_hi : i < h + 1) : h - i < h + 1 :=
  Nat.lt_succ_of_le (Nat.sub_le h i)

theorem sub_sub_self' (h i : Nat) (hi : i ≤ h) : h - (h - i) = i := by
  obtain ⟨d, e⟩ := LibNatSub.le_ex hi
  rw [e, LibNatSub.add_sub_l, show i + d = d + i by lib_nat, LibNatSub.add_sub_l]

section
variable {R : Type} (K : CRing R)

theorem sum_rev (f : Nat → R) (h : Nat) :
    sum (toSemi K) (fun i => f (h - i)) (rng (h + 1)) = sum (toSemi K) f (rng (h + 1)) :=
  LibRangePerm.perm_sum (toSemi K) (h + 1) (fun i => h - i) (fun i => h - i)
    (fun x hx => sub_lt h x hx) (fun x hx => sub_lt h x hx)
    (fun x hx => sub_sub_self' h x (Nat.le_of_lt_succ hx)) (fun x hx => sub_sub_self' h x (Nat.le_of_lt_succ hx)) f

theorem pw_split (lam mu : R) (hlm : K.mul lam mu = K.one) (h i : Nat) (hi : i ≤ h) :
    K.mul (pw K lam h) (pw K mu i) = pw K lam (h - i) := by
  obtain ⟨d, e⟩ := LibNatSub.le_ex hi
  rw [e, LibNatSub.add_sub_l, show i + d = d + i by lib_nat, LibEuler.pw_add_r, K.mul_assoc,
    ← LibCentralBinom2.pw_mul, hlm, LibFermat.pw_one]
  lib_ring

/-- **λμ = 1 ⇒ Hv(λ) = λ^h Hv(μ).** -/
theorem hasse_inv (h : Nat) (lam mu : R) (hlm : K.mul lam mu = K.one) :
    Hv K h lam = K.mul (pw K lam h) (Hv K h mu) := by
  unfold Hv
  rw [LibLegHasse.mulS, ← sum_rev K (fun i => K.mul (K.mul (castN K (C h i)) (castN K (C h i))) (pw K lam i)) h]
  apply sum_ext_mem (toSemi K); intro i hi
  have hih := Nat.le_of_lt_succ (mem_rng hi)
  show K.mul (K.mul (castN K (C h (h - i))) (castN K (C h (h - i)))) (pw K lam (h - i)) = _
  rw [← LibBinomSym.C_symm h i hih, ← pw_split K lam mu hlm h i hih]; lib_ring
end

end LibLegInv

#print axioms LibLegInv.sub_sub_self'
#print axioms LibLegInv.sum_rev
#print axioms LibLegInv.pw_split
#print axioms LibLegInv.hasse_inv

#print axioms LibLegInv.sub_lt
