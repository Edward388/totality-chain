/-
  lib/EisConst.lean — T46 shared library (G1508–G1509, agent1 T51): Hecke operators on the constant term.

    fgcd_zero    gcd(0, n) = n                                  (0 < n)
    tn_zero      (T_n a)(0) = (Σ_{d ∣ n} c(d))·a(0) = (c ⋆ 1)(n)·a(0)
    eis_const    χ completely multiplicative, ẽ(0) = κ, ẽ(x) = (χ ⋆ 1)(x) for x > 0:
                   (T_n ẽ)(x) = (χ ⋆ 1)(n)·ẽ(x) for every x ≥ 0 (factor χ), i.e. the full q-expansion
                   κ + Σ σ_χ(n) qⁿ is a Hecke eigenform (σ_χ = χ ⋆ 1, e.g. χ(d) = d^(k−1))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EisGen
import lib.HeckeOpLin
import lib.HeckeTn

namespace LibEisConst
open DetChain LibRing LibSum LibDivs LibDivSum LibFastGcd LibHeckeOpMul

variable {R : Type} (K : CRing R)

theorem fgcd_zero {n : Nat} (hn : 0 < n) : fgcd 0 n = n :=
  (LibCopDiv.fgcd_eq_bez hn ⟨0, rfl⟩ ⟨1, (Nat.mul_one n).symm⟩ (fun _ _ h => h)).symm

theorem cof_zero (d : Nat) : cof 0 d = 0 := by
  show (LibVal.qr d 0).1 = 0
  cases d with
  | zero => rfl
  | succ d' =>
    rw [(LibVal.qr_spec (Nat.zero_lt_succ d') 0).1]
    exact (LibMod.md_unique (n := d' + 1) (a := 0) (q := 0) (r := 0) (Nat.zero_lt_succ d') rfl).2

theorem tn_zero (c a : Nat → R) {n : Nat} (hn : 0 < n) :
    T K c n a 0 = K.mul (LibDirConv.dconv K c (LibDivFun.one1 K) n) (a 0) := by
  show sum (toSemi K) (fun d => K.mul (c d) (a (cof 0 d * cof n d))) (divs (fgcd 0 n)) = _
  rw [fgcd_zero hn]
  show _ = K.mul (sum (toSemi K) (fun d => K.mul (c d) K.one) (divs n)) (a 0)
  refine Eq.trans ?_ (LibSum.sum_mul (toSemi K) (a 0) _ (divs n)).symm
  exact sum_ext (toSemi K) _ _ (fun d => by
    show K.mul (c d) (a (cof 0 d * cof n d)) = K.mul (K.mul (c d) K.one) (a 0)
    rw [cof_zero, Nat.zero_mul]; generalize c d = C; generalize a 0 = A; lib_ring) _

/-- the full q-expansion: constant term κ, coefficients (χ ⋆ 1)(x) for x > 0. -/
def et (κ : R) (χ : Nat → R) : Nat → R
  | 0 => κ
  | x + 1 => LibEisGen.e K χ (LibDivFun.one1 K) (x + 1)

theorem eis_const (κ : R) (χ : Nat → R) (hχ : LibDirTwist.CMult K χ) {n : Nat} (hn : 0 < n) (x : Nat) :
    T K χ n (et K κ χ) x = K.mul (LibEisGen.e K χ (LibDivFun.one1 K) n) (et K κ χ x) := by
  have h1 : LibDirTwist.CMult K (LibDivFun.one1 K) := ⟨rfl, fun _ _ => by show K.one = K.mul K.one K.one; lib_ring⟩
  cases x with
  | zero => exact tn_zero K χ (et K κ χ) hn
  | succ x' =>
    have hx : 0 < x' + 1 := Nat.zero_lt_succ x'
    rw [LibHeckeOpLin.T_congr K χ hn hx (et K κ χ) (LibEisGen.e K χ (LibDivFun.one1 K)) (fun y hy => by
      cases y with
      | zero => exact absurd hy (Nat.lt_irrefl 0)
      | succ y' => rfl)]
    have heig : ∀ q, LibPrimePow.Prime q → ∀ m, LibHeckeOp.hk K q (χ q) (LibEisGen.e K χ (LibDivFun.one1 K)) m
        = K.mul (LibEisGen.e K χ (LibDivFun.one1 K) q) (LibEisGen.e K χ (LibDivFun.one1 K) m) := fun q hq m => by
      have e := LibEisGen.e_eig K χ (LibDivFun.one1 K) hχ h1 q hq m
      rw [show K.mul (χ q) (LibDivFun.one1 K q) = χ q by show K.mul (χ q) K.one = χ q; generalize χ q = z; lib_ring] at e
      exact e
    exact LibHeckeTn.tn_eig K χ _ heig (LibEisGen.e_one K χ _ hχ h1) hχ.1 hχ.2 hn hx

end LibEisConst

#print axioms LibEisConst.fgcd_zero
#print axioms LibEisConst.cof_zero
#print axioms LibEisConst.tn_zero
#print axioms LibEisConst.eis_const
