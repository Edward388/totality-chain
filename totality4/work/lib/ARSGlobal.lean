/-
  lib/ARSGlobal.lean — T46 shared library (G2599c, for agent1 (L(f × f, s) ζ(2s − 2) = ζ(s − 1) L(Sym² f, s) as Dirichlet series)):
    inv_eq         P ∗ A = δ and P ∗ B = δ ⇒ A = B          (uniqueness of power series inverses)
    v0_neg         V_{2i}(0, −q) = q^i,  V_{2i+1}(0, −q) = 0
    nu_pow         ν(p^j) = V_j(0, −p²)                    (local factor of ζ(2s − 2))
    idN            n ↦ n  (multiplicative; local factor of ζ(s − 1) is V(p, 0))
    rsL, rsR       rsL = aZ² ⋆ ν,  rsR = Sym² ⋆ id   (gEf k e 0 1 = aJ₂ ⋆ χ_d n)
    rsL_mult, rsR_mult   both multiplicative
    rs_split       split p:  rsL(p^m) = rsR(p^m)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARSSelf2
import lib.SqInd
import lib.ASymNE

namespace LibARSGlobal
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibASym2L LibASymNL LibASymNQ LibASym3G LibASymNG LibAChi LibInertA LibDirConv LibDirConvPow LibAJMult2 LibAMult
  LibASymNE LibARSSelf LibARSSelf2 LibSqInd LibAHeckeRel LibAEuler

/-- **Uniqueness of inverses of power series.** -/
theorem inv_eq (P A B : Nat → Int) (hA : ∀ k, cv intR P A k = dl intR 1 k) (hB : ∀ k, cv intR P B k = dl intR 1 k)
    (k : Nat) : A k = B k := by
  have e1 : A k = cv intR A (dl intR 1) k := by rw [cv_dl_r]; show A k = A k * 1; generalize A k = X; lib_int
  have e2 : B k = cv intR B (dl intR 1) k := by rw [cv_dl_r]; show B k = B k * 1; generalize B k = X; lib_int
  rw [e1, e2]
  rw [cv_ext intR k A A (dl intR 1) (fun i => cv intR P B i) (fun _ => rfl) (fun i => (hB i).symm)]
  rw [← cv_assoc intR k A P B]
  rw [cv_ext intR k _ (dl intR 1) B B (fun i => by rw [cv_comm intR i A P]; exact hA i) (fun _ => rfl)]
  rw [cv_comm intR k (dl intR 1) B]

theorem v0_neg (q : Int) : ∀ i, V 0 (-q) (2 * i) = powZ q i ∧ V 0 (-q) (2 * i + 1) = 0
  | 0 => ⟨rfl, rfl⟩
  | i + 1 => by
    obtain ⟨h0, h1⟩ := v0_neg q i
    have e1 : 2 * (i + 1) = 2 * i + 1 + 1 := by lib_nat
    rw [e1]
    refine ⟨?_, ?_⟩
    · show 0 * V 0 (-q) (2 * i + 1) - -q * V 0 (-q) (2 * i) = q * powZ q i
      rw [h0, h1]; generalize powZ q i = P; lib_int
    · show 0 * V 0 (-q) (2 * i + 1 + 1) - -q * V 0 (-q) (2 * i + 1) = 0
      rw [h1]; generalize V 0 (-q) (2 * i + 1 + 1) = A; lib_int

theorem powZ_sq (a : Int) : ∀ i, powZ (a * a) i = powZ a (2 * i)
  | 0 => rfl
  | i + 1 => by
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by lib_nat]
    show a * a * powZ (a * a) i = a * (a * powZ a (2 * i))
    rw [powZ_sq a i]; generalize powZ a (2 * i) = P; lib_int

theorem parity : ∀ j : Nat, ∃ i, j = 2 * i ∨ j = 2 * i + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | j + 1 => by
    obtain ⟨i, h⟩ := parity j
    cases h with
    | inl h => exact ⟨i, Or.inr (by rw [h])⟩
    | inr h => exact ⟨i + 1, Or.inl (by rw [h]; lib_nat)⟩

/-- **ν(p^j) = V_j(0, −p²).** -/
theorem nu_pow {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (j : Nat) :
    nu (p ^ j) = V 0 (-((p : Int) * (p : Int))) j := by
  obtain ⟨i, h⟩ := parity j
  cases h with
  | inl h =>
    rw [h, nu_even p i, (v0_neg _ i).1, powZ_sq, powZ_nat]
  | inr h =>
    rw [h, nu_odd hP hp1 i, (v0_neg _ i).2]

def idN (n : Nat) : Int := (n : Int)

theorem idN_mult : Mult intR idN := fun _ _ _ _ _ => rfl

theorem nu_mult' : Mult intR nu := fun a b _ _ hc => nu_mult a b hc

def rsL (k e : Nat) : Nat → Int := dconv intR (fun n => aZ k e n * aZ k e n) nu

def rsR (k e : Nat) : Nat → Int := dconv intR (gEf k e 0 1) idN

theorem rsL_mult (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : MultStmt k e) :
    Mult intR (rsL k e) := fun a b ha hb hc =>
  dconv_mult intR _ _ (sq_mult k e hK hM) nu_mult' a b ha hb hc

theorem rsR_mult (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : ∀ j, MultJStmt k e j) :
    Mult intR (rsR k e) := fun a b ha hb hc =>
  dconv_mult intR _ _ (gEf_mult k e hK hM 1 0) idN_mult a b ha hb hc

/-- Local value of rsL as a convolution. -/
theorem rsL_pow (k e : Nat) {p : Nat} (hpP : LibPrimePow.Prime p) (m : Nat) :
    rsL k e (p ^ m) = cv intR (fun i => aZ k e (pN p i) * aZ k e (pN p i)) (V 0 (-((p : Int) * (p : Int)))) m := by
  unfold rsL
  rw [dconv_pow intR hpP]
  exact cv_ext intR m _ _ _ _ (fun i => by show aZ k e (p ^ i) * aZ k e (p ^ i) = _; rw [pN_pow])
    (fun i => nu_pow hpP.2 hpP.1 i)

theorem rsL_inv (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) (hE : EulerStmt k e)
    {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (m : Nat) :
    cv intR (fun i => cv intR (fun i => cv intR (poly2 (aZ k e p * aZ k e p - 2 * (p : Int)) ((p : Int) * (p : Int)))
        (poly2 (p : Int) 0) i) (poly2 (p : Int) 0) i) (fun j => rsL k e (p ^ j)) m = dl intR 1 m := by
  rw [cv_ext intR m _ _ _ _ (fun _ => rfl) (fun j => rsL_pow k e hpP j)]
  exact rs_zeta_local k e h1d hn hE p hpP hpd m

theorem id_inv (p : Nat) (k : Nat) : cv intR (poly2 (p : Int) 0) (fun j => idN (p ^ j)) k = dl intR 1 k := by
  rw [cv_ext intR k _ _ _ (V (p : Int) 0) (fun _ => rfl) (fun j => by
    show ((p ^ j : Nat) : Int) = _; rw [← powZ_nat]; exact (geo_V _ j).1)]
  exact inv_V _ _ k

/-- **Split primes: L(f × f)ζ(2s − 2) and L(Sym² f)ζ(s − 1) have the same p-part.** -/
theorem rs_split (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    rsL k e (p ^ m) = rsR k e (p ^ m) := by
  have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1 hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ)
  have hL := rsL_inv k e h1 hn hE hpP hpd
  rw [ea] at hL
  refine inv_eq _ _ (fun j => rsR k e (p ^ j)) hL (fun n => ?_) m
  -- the right side: (Sym² factor ∗ (1 − pX)) ∗ (gEf local ∗ id local) = δ
  have hS := symE_global_split k e h1 hp hn hpm hK hpP hpd x y hxy hπ 1
  have hR := inv_prod _ _ _ _ hS (id_inv p)
  have hRv : ∀ j, rsR k e (p ^ j) = cv intR (fun m => gEf k e 0 1 (p ^ m)) (fun m => idN (p ^ m)) j := fun j => by
    unfold rsR; rw [dconv_pow intR hpP]
  rw [cv_ext intR n _ _ _ _ (fun _ => rfl) hRv]
  rw [← hR n]
  refine cv_ext intR n _ _ _ _ (fun i => ?_) (fun _ => rfl)
  -- polynomial identity: (P2 ∗ P1) ∗ P1 = prodF (compsE … 1 1) ∗ P1
  show cv intR (fun i => cv intR (poly2 ((2 * x + y) * (2 * x + y) - 2 * (p : Int)) ((p : Int) * (p : Int))) (poly2 (p : Int) 0) i)
      (poly2 (p : Int) 0) i =
    cv intR (fun i => cv intR (poly2 (1 * lucas (2 * x + y) (p : Int) 2) (1 * 1 * powI (p : Int) 2))
      (fun i => cv intR (poly2 (1 * (p : Int)) 0) (dl intR 1) i) i) (poly2 (p : Int) 0) i
  have e1 : 1 * lucas (2 * x + y) (p : Int) 2 = (2 * x + y) * (2 * x + y) - 2 * (p : Int) := by
    show 1 * ((2 * x + y) * (2 * x + y) - (p : Int) * 2) = _; generalize 2 * x + y = T; lib_int
  have e2 : 1 * 1 * powI (p : Int) 2 = (p : Int) * (p : Int) := by
    show 1 * 1 * ((p : Int) * ((p : Int) * 1)) = _; lib_int
  have e3 : 1 * (p : Int) = (p : Int) := by lib_int
  rw [e1, e2, e3]
  refine cv_ext intR i _ _ _ _ (fun j => cv_ext intR j _ _ _ _ (fun _ => rfl) (fun l => ?_)) (fun _ => rfl)
  rw [cv_dl_r]; show _ = poly2 (p : Int) 0 l * 1; generalize poly2 (p : Int) 0 l = X; lib_int

theorem lin_shift (a : Int) (g : Nat → Int) (k : Nat) : cv intR (poly2 a 0) g (k + 1) = g (k + 1) - a * g k := by
  show 1 * g (k + 1) + cv intR (fun i => poly2 a 0 (i + 1)) g k = _
  rw [cv_head k (fun i => poly2 a 0 (i + 1)) g (fun i => by cases i <;> rfl)]
  show 1 * g (k + 1) + -a * g k = g (k + 1) - a * g k
  generalize g (k + 1) = A; generalize g k = B; lib_int

/-- (1 − aX)(1 − bX) = 1 − (a + b)X + abX². -/
theorem lin_mul (a b : Int) : ∀ k, cv intR (poly2 a 0) (poly2 b 0) k = poly2 (a + b) (a * b) k
  | 0 => by show 1 * 1 = (1 : Int); lib_int
  | 1 => by rw [lin_shift]; show -b - a * 1 = -(a + b); lib_int
  | 2 => by rw [lin_shift]; show (0 : Int) - a * -b = a * b; lib_int
  | k + 3 => by
    rw [lin_shift]
    have h2 : poly2 b 0 (k + 2) = 0 := by cases k <;> rfl
    rw [h2]; show (0 : Int) - a * 0 = 0; lib_int

theorem poly2_congr {a b a' b' : Int} (ha : a = a') (hb : b = b') (k : Nat) : poly2 a b k = poly2 a' b' k := by
  rw [ha, hb]

/-- **Inert primes: L(f × f)ζ(2s − 2) and L(Sym² f)ζ(s − 1) have the same q-part.** -/
theorem rs_inert (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hqd' : q ≠ e + 1) (hneg : aZ k e (q * q) = -(q : Int)) (m : Nat) :
    rsL k e (q ^ m) = rsR k e (q ^ m) := by
  have h0 : aZ k e q = 0 := aZ_inert k e q hqP.1 hI
  have hL := rsL_inv k e h1d hn hE hqP hqd'
  rw [h0] at hL
  refine inv_eq _ _ (fun j => rsR k e (q ^ j)) hL (fun n => ?_) m
  have hS := symE_global_inert k e h1d hp hn hpm hK hqP hI hqd hneg 1
  have hR := inv_prod _ _ _ _ hS (id_inv q)
  have hRv : ∀ j, rsR k e (q ^ j) = cv intR (fun m => gEf k e 0 1 (q ^ m)) (fun m => idN (q ^ m)) j := fun j => by
    unfold rsR; rw [dconv_pow intR hqP]
  rw [cv_ext intR n _ _ _ _ (fun _ => rfl) hRv]
  rw [← hR n]
  refine cv_ext intR n _ _ _ _ (fun i => ?_) (fun _ => rfl)
  -- A = 1 + qX, B = 1 − qX
  show cv intR (fun i => cv intR (poly2 (0 * 0 - 2 * (q : Int)) ((q : Int) * (q : Int))) (poly2 (q : Int) 0) i)
      (poly2 (q : Int) 0) i =
    cv intR (fun i => cv intR (poly2 (1 * 0) (1 * 1 * -powZ (-(q : Int)) 2))
      (fun i => cv intR (poly2 (1 * -(q : Int)) 0) (dl intR 1) i) i) (poly2 (q : Int) 0) i
  have eL : ∀ j, poly2 (0 * 0 - 2 * (q : Int)) ((q : Int) * (q : Int)) j = cv intR (poly2 (-(q : Int)) 0) (poly2 (-(q : Int)) 0) j :=
    fun j => by rw [lin_mul]; exact poly2_congr (by lib_int) (by lib_int) j
  have eR : ∀ j, poly2 (1 * 0) (1 * 1 * -powZ (-(q : Int)) 2) j = cv intR (poly2 (q : Int) 0) (poly2 (-(q : Int)) 0) j :=
    fun j => by
      rw [lin_mul]
      exact poly2_congr (by lib_int) (by show 1 * 1 * -(-(q : Int) * (-(q : Int) * 1)) = (q : Int) * -(q : Int); lib_int) j
  have eA : ∀ j, cv intR (poly2 (1 * -(q : Int)) 0) (dl intR 1) j = poly2 (-(q : Int)) 0 j := fun j => by
    rw [cv_dl_r, poly2_congr (show 1 * -(q : Int) = -(q : Int) by lib_int) rfl j]
    generalize poly2 (-(q : Int)) 0 j = X; show X * 1 = X; lib_int
  refine cv_ext intR i _ _ _ _ (fun j => ?_) (fun _ => rfl)
  rw [cv_ext intR j _ _ _ _ eL (fun _ => rfl), cv_ext intR j _ _ _ _ eR eA]
  rw [cv_comm intR j _ (poly2 (q : Int) 0), ← cv_assoc]

end LibARSGlobal

#print axioms LibARSGlobal.inv_eq
#print axioms LibARSGlobal.v0_neg
#print axioms LibARSGlobal.powZ_sq
#print axioms LibARSGlobal.parity
#print axioms LibARSGlobal.nu_pow
#print axioms LibARSGlobal.idN_mult
#print axioms LibARSGlobal.rsL_mult
#print axioms LibARSGlobal.rsR_mult
#print axioms LibARSGlobal.rsL_pow
#print axioms LibARSGlobal.rsL_inv
#print axioms LibARSGlobal.id_inv
#print axioms LibARSGlobal.rs_split
#print axioms LibARSGlobal.lin_shift
#print axioms LibARSGlobal.lin_mul
#print axioms LibARSGlobal.rs_inert

#print axioms LibARSGlobal.nu_mult'
#print axioms LibARSGlobal.poly2_congr
