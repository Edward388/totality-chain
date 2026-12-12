/-
  hodge/QuadEigen.lean — T41 cycle 13: the quadratic odd eigenvalue of the Fermat Hodge matrix is
  nonzero, for every p = 2h + 1 with h odd (in particular every prime p ≡ 3 mod 4).

  Lean 4 core plus QRChain (legB, par, par_mul, par_double) and FrobChain (sumTo). Hand proofs.

  The matrix A_{tv} = 2⟨tv⟩ − m of hodge/FermatFull is a group matrix of (Z/m)^*; its eigenvalues on
  odd characters χ are Σ_a χ(a)(2a − m) = 2 Σ_a χ(a) a (as Σ χ(a) = 0), and full rank (fermat_F2) is
  the nonvanishing of all of them (B_{1,χ} ≠ 0). For the quadratic character χ = (·|p), p ≡ 3 mod 4
  (odd), this is proved here without L-functions:
      Σ_{QR} a + Σ_{NQR} a = h(2h + 1) is odd, so Σ_{QR} a ≠ Σ_{NQR} a.
    sum_id          2 Σ_{a<n+1} a = n(n + 1)
    split_sum       S_R + S_N = Σ_{a<p} a
    total_odd       h odd ⇒ Σ_{a<2h+1} a = h(2h + 1) is odd
    quad_eigen_ne   h odd ⇒ S_R ≠ S_N  (the χ-eigenvalue of A is nonzero)
-/
import QRChain

namespace QuadEigen
open FTAChain FrobChain QRChain

theorem sum_id : ∀ n, 2 * sumTo (n + 1) (fun a => a) = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
    show 2 * (sumTo (n + 1) (fun a => a) + (n + 1)) = (n + 1) * (n + 1 + 1)
    rw [nleft_distrib, sum_id n, ← nright_distrib, nmul_comm]

def sR (p : Nat) : Nat := sumTo p (fun a => if legB p a = true then a else 0)
def sN (p : Nat) : Nat := sumTo p (fun a => if legB p a = true then 0 else a)

theorem split_sum (p : Nat) : sR p + sN p = sumTo p (fun a => a) := by
  unfold sR sN
  rw [← sum_add]
  apply sum_ext
  intro a _
  cases legB p a with
  | true => rfl
  | false => show 0 + a = a; exact Nat.zero_add a

theorem total (h : Nat) : 2 * sumTo (h + h + 1) (fun a => a) = 2 * (h * (h + h + 1)) := by
  rw [sum_id (h + h)]
  show (h + h) * (h + h + 1) = 2 * (h * (h + h + 1))
  rw [← nmul_assoc, Nat.two_mul]

theorem total' (h : Nat) : sumTo (h + h + 1) (fun a => a) = h * (h + h + 1) :=
  Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) (total h)

theorem total_odd (h : Nat) (hodd : par h = true) : par (sumTo (h + h + 1) (fun a => a)) = true := by
  rw [total', par_mul, hodd]
  show par (h + h + 1) = true
  show (!par (h + h)) = true
  rw [par_double]; rfl

/-- **The quadratic odd eigenvalue is nonzero.** -/
theorem quad_eigen_ne (h : Nat) (hodd : par h = true) : sR (h + h + 1) ≠ sN (h + h + 1) := by
  intro e
  have t := total_odd h hodd
  rw [← split_sum, e, par_double] at t
  exact Bool.noConfusion t

set_option maxRecDepth 100000 in
/-- Instances p = 7, 11: S_R = 7, S_N = 14; S_R = 22, S_N = 33. -/
theorem instances : sR 7 = 7 ∧ sN 7 = 14 ∧ sR 11 = 22 ∧ sN 11 = 33 := ⟨rfl, rfl, rfl, rfl⟩

end QuadEigen

#print axioms QuadEigen.sum_id
#print axioms QuadEigen.split_sum
#print axioms QuadEigen.total
#print axioms QuadEigen.total'
#print axioms QuadEigen.total_odd
#print axioms QuadEigen.quad_eigen_ne
#print axioms QuadEigen.instances
