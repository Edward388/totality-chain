/-
  lib/ARSPair2.lean — T46 shared library (G2604–G2606, for agent1 (Rankin–Selberg of two CM forms; f ⊗ ψ^j)):
    mul_mult         pointwise product of multiplicative functions is multiplicative
    pair_mult        n ↦ aZ₁(n) aZ₂(n) is multiplicative (two class-number-one CM forms)
    rs_cm_pair       p prime, p ≠ d₁, d₂:  Q ∗ (aZ₁(p^m) aZ₂(p^m))_m = 1 − p²X²   (L_p(f₁ × f₂) local factor)
    rs_f_psi         split p (for d), any j:  Q ∗ (aZ(p^m) aJ_j(p^m))_m = 1 − p^{j+1}X²   (L_p(f × ψ^j))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARSPair
import lib.ARSSelf2
import lib.AJRec

namespace LibARSPair2
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibASym3L LibARSPair LibAHeckeRel LibARat LibAEuler LibDirConv
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAMult LibInertA
  LibFactorStrict LibNormSplit LibAJRec LibAHeckeJ LibHeckeS LibAWeil

theorem mul_mult (f g : Nat → Int) (hf : Mult intR f) (hg : Mult intR g) : Mult intR (fun n => f n * g n) :=
  fun a b ha hb hc => by
    show f (a * b) * g (a * b) = (f a * g a) * (f b * g b)
    rw [hf a b ha hb hc, hg a b ha hb hc]
    show f a * f b * (g a * g b) = _
    generalize f a = A; generalize f b = B; generalize g a = C; generalize g b = D
    lib_int

theorem aZ_mult' (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : MultStmt k e) :
    Mult intR (aZ k e) := fun a b ha _ hc => aZ_mult k e hK hM a b ha hc

theorem pair_mult (k1 e1 k2 e2 : Nat) (hK1 : 4 * ((k1 + 2 : Nat) : Int) - 1 = ((e1 + 1 : Nat) : Int)) (hM1 : MultStmt k1 e1)
    (hK2 : 4 * ((k2 + 2 : Nat) : Int) - 1 = ((e2 + 1 : Nat) : Int)) (hM2 : MultStmt k2 e2) :
    Mult intR (fun n => aZ k1 e1 n * aZ k2 e2 n) :=
  mul_mult _ _ (aZ_mult' k1 e1 hK1 hM1) (aZ_mult' k2 e2 hK2 hM2)

/-- **Local Rankin–Selberg factor of two CM forms.** -/
theorem rs_cm_pair (k1 e1 k2 e2 : Nat) (h1 : 1 < e1 + 1) (hn1 : negT (e1 + 1) = true) (hE1 : EulerStmt k1 e1)
    (h2 : 1 < e2 + 1) (hn2 : negT (e2 + 1) = true) (hE2 : EulerStmt k2 e2)
    (p : Nat) (hq : LibPrimePow.Prime p) (hpd1 : p ≠ e1 + 1) (hpd2 : p ≠ e2 + 1) (j : Nat) :
    cv intR (poly4 (aZ k1 e1 p * aZ k2 e2 p)
        ((p : Int) * (aZ k2 e2 p * aZ k2 e2 p) + (p : Int) * (aZ k1 e1 p * aZ k1 e1 p) - 2 * ((p : Int) * (p : Int)))
        ((p : Int) * (p : Int) * (aZ k1 e1 p * aZ k2 e2 p)) ((p : Int) * (p : Int) * ((p : Int) * (p : Int))))
      (fun m => aZ k1 e1 (pN p m) * aZ k2 e2 (pN p m)) j = numPQ ((p : Int) * (p : Int)) j := by
  rw [cv_ext intR j _ _ _ (w (aZ k1 e1 p) (p : Int) (aZ k2 e2 p) (p : Int)) (fun _ => rfl)
    (fun m => by
      show _ = V (aZ k1 e1 p) (p : Int) m * V (aZ k2 e2 p) (p : Int) m
      rw [aZ_pow_all k1 e1 h1 hn1 hE1 p hq hpd1 m, aZ_pow_all k2 e2 h2 hn2 hE2 p hq hpd2 m])]
  exact rs_pair _ _ _ _ j

/-- **Local factor of f ⊗ ψ^j at a split prime.** -/
theorem rs_f_psi (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (j i : Nat) :
    cv intR (poly4 ((2 * x + y) * lucas (2 * x + y) (p : Int) j)
        ((p : Int) * (lucas (2 * x + y) (p : Int) j * lucas (2 * x + y) (p : Int) j) + powI (p : Int) j * ((2 * x + y) * (2 * x + y))
          - 2 * ((p : Int) * powI (p : Int) j))
        ((p : Int) * powI (p : Int) j * ((2 * x + y) * lucas (2 * x + y) (p : Int) j))
        ((p : Int) * (p : Int) * (powI (p : Int) j * powI (p : Int) j)))
      (fun m => aZ k e (pN p m) * (aJ k e j (pN p m)).1) i = numPQ ((p : Int) * powI (p : Int) j) i := by
  rw [cv_ext intR i _ _ _ (w (2 * x + y) (p : Int) (lucas (2 * x + y) (p : Int) j) (powI (p : Int) j)) (fun _ => rfl)
    (fun m => by
      show _ = V (2 * x + y) (p : Int) m * V (lucas (2 * x + y) (p : Int) j) (powI (p : Int) j) m
      rw [aJ_pow k e j h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m]
      have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ)
      rw [aZ_pow k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m, ea])]
  exact rs_pair _ _ _ _ i

end LibARSPair2

#print axioms LibARSPair2.mul_mult
#print axioms LibARSPair2.aZ_mult'
#print axioms LibARSPair2.pair_mult
#print axioms LibARSPair2.rs_cm_pair
#print axioms LibARSPair2.rs_f_psi
