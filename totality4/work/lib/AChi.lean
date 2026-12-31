/-
  lib/AChi.lean — T46 shared library (G2575a, for agent1 (the quadratic character of the CM field as a multiplicative function)):
    mu_local        μ(p^t) = (1, −1, 0, 0, …)_t   (p prime)
    poly10_tail, cv_mu_succ   (g ∗ μ(p^·))_{m+1} = g(m+1) − g m
    chiD_pow, alt_V
    chiD            χ_d := aJ₀ ⋆ μ        (aJ₀(n) = number of normalized elements of norm n = Σ_{a ∣ n} χ_d(a))
    chiD_mult       χ_d is multiplicative
    chiD_split      split p:  χ_d(p^m) = 1
    chiD_inert      inert q (aZ(q²) = −q):  χ_d(q^m) = (−1)^m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymNG
import lib.DirMobius
import lib.ASU2Dim

namespace LibAChi
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibASym2L LibASymNL LibASymNQ LibASym3G LibASymNG LibInertA LibDirConv LibDirConvPow LibAJMult2 LibAMult

theorem mu_local {p : Nat} (hp : LibPrimePow.Prime p) : ∀ t, LibMobius.mu intR (p ^ t) = poly2 1 0 t
  | 0 => rfl
  | 1 => by rw [LibDirMobius.pow1]; exact LibMobiusPrime.mu_prime intR hp
  | t + 2 => by
    have h := LibMobiusPow.mu_pow intR hp t
    exact h.trans (by cases t <;> rfl)

theorem poly10_tail : ∀ i, poly2 1 0 (i + 2) = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem cv_mu_succ (g : Nat → Int) (m : Nat) : cv intR g (poly2 1 0) (m + 1) = g (m + 1) - g m := by
  rw [cv_comm]
  show 1 * g (m + 1) + cv intR (fun i => poly2 1 0 (i + 1)) g m = _
  rw [cv_head m (fun i => poly2 1 0 (i + 1)) g (fun i => poly10_tail i)]
  show 1 * g (m + 1) + -1 * g m = _
  generalize g (m + 1) = A
  generalize g m = B
  lib_int

def chiD (k e : Nat) : Nat → Int := dconv intR (fun n => (aJ k e 0 n).1) (LibMobius.mu intR)

theorem chiD_mult (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : MultJStmt k e 0) :
    Mult intR (chiD k e) := fun a b ha hb hc =>
  dconv_mult intR _ _ (aJ_mult_int k e 0 hK hM) (LibDirMobius.mu_mult intR) a b ha hb hc

theorem chiD_pow (k e : Nat) {p : Nat} (hp : LibPrimePow.Prime p) (m : Nat) :
    chiD k e (p ^ m) = cv intR (fun t => (aJ k e 0 (pN p t)).1) (poly2 1 0) m := by
  unfold chiD
  rw [dconv_pow intR hp]
  exact cv_ext intR m _ _ _ _ (fun t => by show (aJ k e 0 (p ^ t)).1 = _; rw [pN_pow]) (mu_local hp)

/-- **χ_d = 1 at split primes.** -/
theorem chiD_split (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    chiD k e (p ^ m) = 1 := by
  rw [chiD_pow k e hpP]
  have hv : ∀ t, (aJ k e 0 (pN p t)).1 = ((t : Nat) : Int) + 1 := fun t => by
    rw [aJ_pow k e 0 h1 hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ t]
    exact LibASU2Dim.chi_two_dim t
  cases m with
  | zero => show (aJ k e 0 (pN p 0)).1 * 1 = 1; rw [hv]; rfl
  | succ m =>
    rw [cv_mu_succ, hv, hv]
    show ((m : Int) + 1 + 1) - ((m : Int) + 1) = 1
    generalize (m : Int) = M
    lib_int

theorem alt_V : ∀ m, V 0 (-1) (m + 1) - V 0 (-1) m = -powZ (-1) m
  | 0 => rfl
  | m + 1 => by
    have ih := alt_V m
    show 0 * V 0 (-1) (m + 1) - -1 * V 0 (-1) m - V 0 (-1) (m + 1) = -(-1 * powZ (-1) m)
    have e1 : 0 * V 0 (-1) (m + 1) - -1 * V 0 (-1) m - V 0 (-1) (m + 1) = -(V 0 (-1) (m + 1) - V 0 (-1) m) := by
      generalize V 0 (-1) (m + 1) = A
      generalize V 0 (-1) m = B
      lib_int
    rw [e1, ih]
    generalize powZ (-1) m = P
    lib_int

/-- **χ_d(q^m) = (−1)^m at inert primes.** -/
theorem chiD_inert (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (m : Nat) :
    chiD k e (q ^ m) = powZ (-1) m := by
  rw [chiD_pow k e hqP]
  have hv : ∀ t, (aJ k e 0 (pN q t)).1 = V 0 (-1) t := fun t => by
    rw [aJ_inert_Vj k e 0 h1d hp hn hpm hK q hqP.1 hI hqd hneg t]
    rfl
  cases m with
  | zero => show (aJ k e 0 (pN q 0)).1 * 1 = 1; rw [hv]; rfl
  | succ m =>
    rw [cv_mu_succ, hv, hv, alt_V]
    show _ = -1 * powZ (-1) m
    generalize powZ (-1) m = P
    lib_int

end LibAChi

#print axioms LibAChi.mu_local
#print axioms LibAChi.cv_mu_succ
#print axioms LibAChi.chiD_mult
#print axioms LibAChi.chiD_split
#print axioms LibAChi.chiD_inert

#print axioms LibAChi.poly10_tail
#print axioms LibAChi.chiD_pow
#print axioms LibAChi.alt_V
