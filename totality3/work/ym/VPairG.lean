/-
  ym/VPairG — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e8′): the pair tail in the R2a7 form.
  With a = L+1, w = Z^{2a} and P(e) = (A − B·a²) − 2a·B·e − B·e²:
      pwR_mulN  x^{m·k} = (x^m)^k
      g_shift   h_{A,B}(a + k) = Z^{a²}·g[P](w, Z)_k            (R2aDiff.gq: g[P]_e = P(e)·w^e·Z^{e²})
  so 2·Alt_{n+1}(G(a+·)) = Z^{a²}·2·Alt_{n+1}(g[P]) and R2a7Rem.rem1/rem2, R2a7Rem0.rem0 bound its Boole-8 remainder.
  Lean 4 core only, no axioms.
-/
import ym.VThetaAB
import ym.R2aLin

namespace VPairG

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

theorem pwR_mulN (x : R) (m : Nat) : ∀ k, pwR K x (m * k) = pwR K (pwR K x m) k
  | 0 => rfl
  | k + 1 => by
    show pwR K x (m * k + m) = K.mul (pwR K (pwR K x m) k) (pwR K x m)
    rw [GKS.pwR_add K x (m * k) m, pwR_mulN x m k]

/-- P(e) = (A − B·a²) − 2a·B·e − B·e² -/
def P (A B : R) (a e : Nat) : R :=
  K.add (K.add (K.add A (K.neg (K.mul B (K.mul (cN K a) (cN K a)))))
    (K.neg (K.mul (K.mul (cN K 2) (cN K a)) (K.mul B (cN K e))))) (K.neg (K.mul B (K.mul (cN K e) (cN K e))))

theorem g_shift (Z A B : R) (a k : Nat) :
    VThetaAB.hAB K Z A B (a + k)
      = K.mul (pwR K Z (a * a)) (R2aDiff.gq K (P K A B a) (pwR K Z (2 * a)) Z k) := by
  unfold VThetaAB.hAB R2aDiff.gq P
  rw [show (a + k) * (a + k) = a * a + (2 * a * k + k * k) by lib_nat,
    GKS.pwR_add K Z (a * a), GKS.pwR_add K Z (2 * a * k), pwR_mulN K Z (2 * a) k,
    SU2Char.cN_add K a k, show cN K 2 = K.add K.one K.one by unfold SU2Char.cN; lib_ring]
  generalize pwR K Z (a * a) = p0
  generalize pwR K (pwR K Z (2 * a)) k = p1
  generalize pwR K Z (k * k) = p2
  generalize cN K a = ca
  generalize cN K k = ck
  lib_ring

end VPairG

#print axioms VPairG.pwR_mulN
#print axioms VPairG.g_shift
