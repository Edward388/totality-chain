/-
  lib/ARamSym.lean — T46 shared library (G2576, for agent1 (the ramified prime d in the Sym^n L-functions)):
    idv_pow         d ∣ d^{m+1} (Int)
    aJ_dpow         aJ_j(d^{m+1}) = 0
    comp_dpow       n^i aJ_j(n) at d^m is δ₀
    gOf_dpow        the odd Sym^n coefficients at d^m are δ₀ (trivial Euler factor at d)
    chiD_dpow       χ_d(d^m) = μ(d^m) (the normalized count vanishes at d^{m+1})
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AChi

namespace LibARamSym
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibASymNL LibASymNG LibAChi LibDirConv LibDirConvPow LibAJMult2 LibAMult

theorem idv_pow (d m : Nat) : IDv (d : Int) ((d ^ (m + 1) : Nat) : Int) :=
  ⟨((d ^ m : Nat) : Int), by show ((d ^ m * d : Nat) : Int) = (d : Int) * ((d ^ m : Nat) : Int)
                             show ((d ^ m : Nat) : Int) * (d : Int) = _; lib_int⟩

theorem aJ_dpow (k e j : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (m : Nat) :
    aJ k e j ((e + 1) ^ (m + 1)) = (0, 0) :=
  aJ_ram k e j (prime_of_table h1 hp) hK _ (idv_pow (e + 1) m)

theorem comp_dpow (k e i j : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hn : negT (e + 1) = true) :
    ∀ m, comp k e i j ((e + 1) ^ m) = dl intR 1 m
  | 0 => by
    show powZ ((1 : Nat) : Int) i * (aJ k e j 1).1 = 1
    rw [aJ_one' k e j h1 hn]
    show powZ 1 i * 1 = 1
    induction i with
    | zero => rfl
    | succ i ih => show 1 * powZ 1 i * 1 = 1; rw [show (1 : Int) * powZ 1 i * 1 = powZ 1 i * 1 by lib_int]; exact ih
  | m + 1 => by
    show powZ _ i * (aJ k e j ((e + 1) ^ (m + 1))).1 = 0
    rw [aJ_dpow k e j h1 hp hK m]
    show powZ _ i * 0 = 0; lib_int

/-- **The odd Sym^n L-functions have trivial Euler factor at d.** -/
theorem gOf_dpow (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hn : negT (e + 1) = true)
    (hpd : LibPrimePow.Prime (e + 1)) : ∀ r i m, gOf k e i r ((e + 1) ^ m) = dl intR 1 m
  | 0, i, m => comp_dpow k e i 1 h1 hp hK hn m
  | r + 1, i, m => by
    show dconv intR _ _ _ = _
    rw [dconv_pow intR hpd, cv_ext intR m _ (dl intR 1) _ (dl intR 1) (comp_dpow k e i _ h1 hp hK hn)
      (gOf_dpow k e h1 hp hK hn hpd r (i + 1))]
    exact dl_dl m

/-- **χ_d at the ramified prime (our normalization).** -/
theorem chiD_dpow (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hn : negT (e + 1) = true)
    (hpd : LibPrimePow.Prime (e + 1)) (m : Nat) : chiD k e ((e + 1) ^ m) = poly2 1 0 m := by
  rw [chiD_pow k e hpd, cv_ext intR m _ (dl intR 1) _ (poly2 1 0) (fun t => by
    rw [pN_pow]; have h := comp_dpow k e 0 0 h1 hp hK hn t
    show (aJ k e 0 ((e + 1) ^ t)).1 = _
    refine Eq.trans ?_ h
    show _ = powZ (((e + 1) ^ t : Nat) : Int) 0 * _
    show _ = 1 * _
    generalize (aJ k e 0 ((e + 1) ^ t)).1 = A
    lib_int) (fun _ => rfl), cv_comm, cv_dl_r]
  show poly2 1 0 m * 1 = _
  generalize poly2 1 0 m = A
  lib_int

end LibARamSym

#print axioms LibARamSym.aJ_dpow
#print axioms LibARamSym.comp_dpow
#print axioms LibARamSym.gOf_dpow
#print axioms LibARamSym.chiD_dpow

#print axioms LibARamSym.idv_pow
