/-
  lib/ASym3Ram.lean — T46 shared library (G2637–G2638, for agent1 (size of the Sym³ coefficients)):
    pw_add          p^(i + j) = p^i p^j
    cvA_sq          (|f_i||g_j|)² ≤ B² Q whenever i + j = k  ⇒  (Σ |f_i||g_{k−i}|)² ≤ ((k + 1) B)² Q
                    (the squared form, for odd weights where √p is not an integer)
    sym3_pp         every prime p:  |a_{Sym³ f}(p^m)|² ≤ ((m + 1)³)² (p^m)³
    sym3_ram        class number one, every prime split or inert:  |a_{Sym³ f}(n)|² ≤ (τ(n)³)² n³   (all n > 0)
    sym3_ram7, sym3_ram163
  Here a_{Sym³ f} = sym3c = aJ₃ ⋆ (n aZ(n)) (LibASym3G).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym2Ram
import lib.ASym3G

namespace LibASym3Ram
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibARamanujan LibDirConv LibDirConvPow
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAMult LibARat LibAEuler
  LibAHeckeRel LibFactorStrict LibARSPair2 LibARamGlobal LibARamGen LibASym2Ram LibASym3G LibAJMult2 LibAHeckeJ LibHeckeS LibAJRec LibASym3L

theorem pw_add (p i : Nat) : ∀ j, p ^ (i + j) = p ^ i * p ^ j
  | 0 => by show p ^ i = p ^ i * 1; rw [Nat.mul_one]
  | j + 1 => by
    show p ^ (i + j) * p = p ^ i * (p ^ j * p)
    rw [pw_add p i j]; lib_nat

theorem cvA_sq (B Q : Nat) : ∀ (k : Nat) (f g : Nat → Int),
    (∀ i j, i + j = k → (f i).natAbs * (g j).natAbs * ((f i).natAbs * (g j).natAbs) ≤ B * B * Q) →
    cvA f g k * cvA f g k ≤ (k + 1) * B * ((k + 1) * B) * Q
  | 0, f, g, h => by
    show (f 0).natAbs * (g 0).natAbs * ((f 0).natAbs * (g 0).natAbs) ≤ (0 + 1) * B * ((0 + 1) * B) * Q
    rw [show (0 + 1) * B * ((0 + 1) * B) * Q = B * B * Q by lib_nat]
    exact h 0 0 rfl
  | k + 1, f, g, h => by
    show ((f 0).natAbs * (g (k + 1)).natAbs + cvA (fun i => f (i + 1)) g k) *
      ((f 0).natAbs * (g (k + 1)).natAbs + cvA (fun i => f (i + 1)) g k) ≤ (k + 1 + 1) * B * ((k + 1 + 1) * B) * Q
    have h0 := h 0 (k + 1) (Nat.zero_add _)
    have hr := cvA_sq B Q k (fun i => f (i + 1)) g (fun i j hij => h (i + 1) j (by rw [← hij]; lib_nat))
    have hs := add_bound h0 hr
    rw [show (k + 1 + 1) * B = B + (k + 1) * B by lib_nat]
    exact hs

theorem natAbs_powZ_nat (p i : Nat) : (powZ (p : Int) i).natAbs = p ^ i := by
  rw [powZ_nat]; rfl

/-- **Sym³ coefficients at prime powers (squared).** -/
theorem sym3_pp (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hDich : Dich ((k + 2 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) (m : Nat) :
    (sym3c k e (p ^ m)).natAbs * (sym3c k e (p ^ m)).natAbs ≤
      (m + 1) * ((m + 1) * (m + 1)) * ((m + 1) * ((m + 1) * (m + 1))) * (p ^ m) ^ 3 := by
  rw [sym3c_pow k e hpP m]
  have ha := cv_abs m (fun i => (aJ k e 3 (pN p i)).1) (fun i => powZ (p : Int) i * aZ k e (pN p i))
  refine Nat.le_trans (Nat.mul_le_mul ha ha) ?_
  apply cvA_sq ((m + 1) * (m + 1)) ((p ^ m) ^ 3) m
  intro i j hij
  have bf := local_bound (fun n => (aJ k e 3 n).1) 3 hpP (localJ k e 3 h1d hp hn hpm hK hE hDich p hpP) i
  have bg := ram_pp k e h1d hp hn hpm hK hE hDich hpP j
  have hGf : ramGw 3 (p ^ i) = (i + 1) * (i + 1) * (p ^ i) ^ 3 := by unfold ramGw; rw [tau_pow hpP i]; rfl
  rw [hGf] at bf
  rw [ramG_pow hpP] at bg
  unfold ramF at bg
  show (aJ k e 3 (pN p i)).1.natAbs * (powZ (p : Int) j * aZ k e (pN p j)).natAbs *
    ((aJ k e 3 (pN p i)).1.natAbs * (powZ (p : Int) j * aZ k e (pN p j)).natAbs) ≤ _
  rw [natAbs_mul, natAbs_powZ_nat, pN_pow, pN_pow]
  generalize hA : (aJ k e 3 (p ^ i)).1.natAbs = A at bf
  generalize hC : (aZ k e (p ^ j)).natAbs = C at bg
  have hi : i + 1 ≤ m + 1 := Nat.succ_le_succ (by rw [← hij]; exact Nat.le_add_right i j)
  have hj : j + 1 ≤ m + 1 := Nat.succ_le_succ (by rw [← hij]; exact Nat.le_add_left j i)
  have hpm' : (p ^ m) ^ 3 = (p ^ i) ^ 3 * ((p ^ j * p ^ j) * p ^ j) := by
    rw [← hij, pw_add]
    show (p ^ i * p ^ j) ^ 3 = _
    rw [mul_pow']
    show (p ^ i) ^ 3 * (1 * p ^ j * p ^ j * p ^ j) = _
    rw [Nat.one_mul]
  rw [hpm']
  have bf' : A * A ≤ (m + 1) * (m + 1) * (p ^ i) ^ 3 :=
    Nat.le_trans bf (Nat.mul_le_mul_right _ (Nat.mul_le_mul hi hi))
  have bg' : (p ^ j * C) * (p ^ j * C) ≤ (m + 1) * (m + 1) * (p ^ j * p ^ j * p ^ j) := by
    rw [show p ^ j * C * (p ^ j * C) = p ^ j * p ^ j * (C * C) by lib_nat,
      show (m + 1) * (m + 1) * (p ^ j * p ^ j * p ^ j) = p ^ j * p ^ j * ((m + 1) * (m + 1) * p ^ j) by lib_nat]
    exact Nat.mul_le_mul_left _ (Nat.le_trans bg (Nat.mul_le_mul_right _ (Nat.mul_le_mul hj hj)))
  have hh := Nat.mul_le_mul bf' bg'
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hh (Nat.le_of_eq ?_))
  · lib_nat
  · lib_nat

def ramG6 (n : Nat) : Nat :=
  (tau n).natAbs * ((tau n).natAbs * (tau n).natAbs) * ((tau n).natAbs * ((tau n).natAbs * (tau n).natAbs)) * n ^ 3

theorem ramG6_mult : NMult ramG6 := fun a b ha hb hc => by
  unfold ramG6
  rw [tau_mult a b ha hb hc]
  show (tau a * tau b).natAbs * ((tau a * tau b).natAbs * (tau a * tau b).natAbs) *
    ((tau a * tau b).natAbs * ((tau a * tau b).natAbs * (tau a * tau b).natAbs)) * (a * b) ^ 3 = _
  rw [natAbs_mul, mul_pow']
  generalize (tau a).natAbs = A; generalize (tau b).natAbs = B; generalize a ^ 3 = X; generalize b ^ 3 = Y
  lib_nat

theorem ramG6_pow {p : Nat} (hp : LibPrimePow.Prime p) (m : Nat) :
    ramG6 (p ^ m) = (m + 1) * ((m + 1) * (m + 1)) * ((m + 1) * ((m + 1) * (m + 1))) * (p ^ m) ^ 3 := by
  unfold ramG6; rw [tau_pow hp m]; rfl

/-- **Size of the Sym³ coefficients.** -/
theorem sym3_ram (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM : MultStmt k e) (hMJ : MultJStmt k e 3) (hDich : Dich ((k + 2 : Nat) : Int)) :
    ∀ n, 0 < n → (sym3c k e n).natAbs * (sym3c k e n).natAbs ≤ ramG6 n := fun n hn0 =>
  mult_dom (fun n => (sym3c k e n).natAbs * (sym3c k e n).natAbs) ramG6
    (fun x y hx hy hc => by
      show (sym3c k e (x * y)).natAbs * (sym3c k e (x * y)).natAbs =
        (sym3c k e x).natAbs * (sym3c k e x).natAbs * ((sym3c k e y).natAbs * (sym3c k e y).natAbs)
      rw [sym3c_mult k e hK hM hMJ x y hx hy hc]
      show (sym3c k e x * sym3c k e y).natAbs * (sym3c k e x * sym3c k e y).natAbs = _
      rw [natAbs_mul]
      generalize (sym3c k e x).natAbs = A; generalize (sym3c k e y).natAbs = B; lib_nat)
    ramG6_mult
    (by
      have h := sym3_pp k e h1d hp hn hpm hK hE hDich LibMultUnique.prime2 0
      have hG := ramG6_pow LibMultUnique.prime2 0
      rw [Nat.pow_zero] at h hG
      show (sym3c k e 1).natAbs * (sym3c k e 1).natAbs ≤ ramG6 1
      rw [hG]; exact h)
    (fun _ j hpP => by
      have h := sym3_pp k e h1d hp hn hpm hK hE hDich hpP (j + 1)
      show _ ≤ ramG6 _
      rw [ramG6_pow hpP]; exact h) n n (Nat.le_refl n) hn0

open LibNormAll in
theorem sym3_ram7 : ∀ n, 0 < n → (sym3c 0 6 n).natAbs * (sym3c 0 6 n).natAbs ≤ ramG6 n :=
  sym3_ram 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amult7 (amultJ7 3) dich7

theorem sym3_ram163 : ∀ n, 0 < n → (sym3c 39 162 n).natAbs * (sym3c 39 162 n).natAbs ≤ ramG6 n :=
  sym3_ram 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amult163
    (amultJ163 3) (dich_Kodd 19 LibRepClassOne.rep163)

end LibASym3Ram

#print axioms LibASym3Ram.pw_add
#print axioms LibASym3Ram.cvA_sq
#print axioms LibASym3Ram.natAbs_powZ_nat
#print axioms LibASym3Ram.sym3_pp
#print axioms LibASym3Ram.ramG6_mult
#print axioms LibASym3Ram.ramG6_pow
#print axioms LibASym3Ram.sym3_ram
#print axioms LibASym3Ram.sym3_ram7
#print axioms LibASym3Ram.sym3_ram163
