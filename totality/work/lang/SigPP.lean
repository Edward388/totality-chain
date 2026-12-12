/-
  lang/SigPP — T51 / G4 (b1) at all n, (pp3) step (w4): **σ at a prime power is PPConv.sg**:
    sig_pp   σ(p^e) = sg p e = Σ_{j ≤ e} p^j      (p = l + 2 prime)
  via lang/PPDiv.pp_div (f = 1, g = id), lang/DpWl.dp_wl, and the antidiagonal sum wl_pw: Σ_{y ∈ Wl e} p^(y₂) = sg p e.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.SigmaMult
import lang.PPDiv
import lang.DpWl
import lang.PPConv

namespace SigPP

open FTAChain DetChain YMChain FiniteRecChain ConvMult HeckePrime SigmaMult

local notation "Z" => LibInt.intR

theorem idn_pow (P : Nat) : ∀ j, idn (P ^ j) = PPConv.pw (Int.ofNat P) j
  | 0 => rfl
  | j + 1 => by
    show Int.ofNat (P ^ j) * Int.ofNat P = Int.ofNat P * PPConv.pw (Int.ofNat P) j
    rw [show Int.ofNat (P ^ j) = PPConv.pw (Int.ofNat P) j from idn_pow P j]
    lib_int

theorem wl_pw (p : Int) : ∀ e, sumK Z (fun y => PPConv.pw p y.2) (Wl e) = PPConv.sg p e
  | 0 => by
    show PPConv.pw p 0 + 0 = 1
    rfl
  | e + 1 => by
    rw [PPConv.split]
    show sumK Z (fun y => PPConv.pw p y.2) (Wl e) + PPConv.pw p (e + 1) = PPConv.sg p e + p * PPConv.pw p e
    rw [wl_pw p e] <;> rfl

theorem sig_pp (l e : Nat) (hp : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) :
    sig ((l + 1 + 1) ^ e) = PPConv.sg (Int.ofNat (l + 1 + 1)) e := by
  show cv one idn ((l + 1 + 1) ^ e) = _
  rw [PPDiv.pp_div one idn l e hp,
    DpWl.dp_wl (fun (ij : Nat × Nat) => (Z).mul (one ((l + 1 + 1) ^ ij.1)) (idn ((l + 1 + 1) ^ ij.2))) e,
    sumK_ext Z (fun (ij : Nat × Nat) => (Z).mul (one ((l + 1 + 1) ^ ij.1)) (idn ((l + 1 + 1) ^ ij.2)))
      (fun (y : Nat × Nat) => PPConv.pw (Int.ofNat (l + 1 + 1)) y.2)
      (fun y => by
        rw [idn_pow]
        show (1 : Int) * PPConv.pw (Int.ofNat (l + 1 + 1)) y.2 = _
        lib_int),
    wl_pw]

end SigPP

#print axioms SigPP.idn_pow
#print axioms SigPP.wl_pw
#print axioms SigPP.sig_pp
