/-
  lib/ATauHecke.lean — T46 shared library (for agent1/agent2 (divisor counting)):
    tau_sig0     τ(n) = σ_0(n)        (LibARamGlobal.tau = LibDivFun.sig intR 0)
    ck0          c_0(d) = 1
    tau_hecke    0 < m, 0 < n:  τ(m) τ(n) = Σ_{d ∣ gcd(m,n)} τ((m/d)(n/d))
    tau_pp       p prime:  τ(p^e) = e + 1   (via σ_0(p^e) = geo 1 e)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigmaLe

namespace LibATauHecke
open DetChain LibInt LibASigmaHecke

theorem tau_sig0_pt (n : Nat) : LibARamGlobal.tau n = LibDivFun.sig intR 0 n := rfl

theorem ck0 (d : Nat) : ck 0 d = 1 := rfl

theorem sum_congr (f g : Nat → Int) (h : ∀ x, f x = g x) :
    ∀ l : List Nat, LibSum.sum (LibSum.toSemi intR) f l = LibSum.sum (LibSum.toSemi intR) g l
  | [] => rfl
  | a :: l => by
    show f a + LibSum.sum (LibSum.toSemi intR) f l = g a + LibSum.sum (LibSum.toSemi intR) g l
    rw [h a, sum_congr f g h l]

/-- **Hecke relation for the divisor-counting function.** -/
theorem tau_hecke {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    LibARamGlobal.tau m * LibARamGlobal.tau n =
      LibSum.sum (LibSum.toSemi intR) (fun d => LibARamGlobal.tau (LibDivSum.cof m d * LibDivSum.cof n d))
        (LibDivs.divs (LibFastGcd.fgcd m n)) := by
  rw [tau_sig0_pt m, tau_sig0_pt n, sigk_hecke 0 hm hn]
  exact sum_congr _ _ (fun d => by
    show ck 0 d * LibDivFun.sig intR 0 (LibDivSum.cof m d * LibDivSum.cof n d) = LibDivFun.sig intR 0 (LibDivSum.cof m d * LibDivSum.cof n d)
    rw [ck0]; generalize LibDivFun.sig intR 0 (LibDivSum.cof m d * LibDivSum.cof n d) = X; lib_int) _

theorem geo_one : ∀ e, LibAFusionCount.geo 1 e = ((e + 1 : Nat) : Int)
  | 0 => rfl
  | e + 1 => by
    show 1 + 1 * LibAFusionCount.geo 1 e = ((e + 1 + 1 : Nat) : Int)
    rw [geo_one e]; show 1 + 1 * ((e + 1 : Nat) : Int) = ((e + 1 : Nat) : Int) + 1
    generalize ((e + 1 : Nat) : Int) = X; lib_int

theorem tau_pp {p : Nat} (hp : LibPrimePow.Prime p) (e : Nat) : LibARamGlobal.tau (p ^ e) = ((e + 1 : Nat) : Int) := by
  rw [tau_sig0_pt, LibAFusionSigmaK.sigk_geo hp 0 e]; exact geo_one e

end LibATauHecke

#print axioms LibATauHecke.tau_sig0_pt
#print axioms LibATauHecke.ck0
#print axioms LibATauHecke.sum_congr
#print axioms LibATauHecke.tau_hecke
#print axioms LibATauHecke.geo_one
#print axioms LibATauHecke.tau_pp
