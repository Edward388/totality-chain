/-
  lang/CycAut — the automorphisms σ_a : ζ ↦ ζ^a of ℚ(ζ_p) (P1b'). In ℤ[y] (ZPRing.polyR), with u = y^a, P = y^p,
  Φ = 1 + y + … + y^(p−1) and ab = 1 + pk:
      (u − 1) Φ(u) = (P − 1)(1 + P + … + P^(a−1)),   (u − 1)(1 + u + … + u^(b−1)) = y (P − 1)(1 + … + P^(k−1)) + (y − 1),
      (y − 1) Φ = P − 1,
  so (y − 1) Φ(u) = (y − 1) Φ Q (key, a ring identity), y − 1 cancels in ℤ[y] (cancel1), and Φ | Φ(y^a): the class of
  y^a is again a root of Φ_p, i.e. y ↦ y^a is an automorphism of ℚ(ζ_p) (DvdZero).
    pw_add, pw_pw, gs, geo, gs_front    powers and geometric sums in a commutative ring
    key                                  the ring identity above
    Y, cancel1                           y in ℤ[y]; (y − 1) Z = 0 ⇒ Z = 0
    nz_mul, nz_add, nz_pow, nz_mono, nz_rep, hcomp_rep   ZP operations in ℤ[y]
    phi_dvd                              Φ_n(y^a) = Φ_n · Q when ab = 1 + nk
    sigA                                 σ_a ∈ Aut ℚ(ζ_p)
  Lean 4 core plus lang/ZPRing, lang/CycloIrr, lang/DvdZero; proofs by hand (lib_ring), no axioms.
-/
import lang.ZPRing
import lang.CycloIrr
import lang.DvdZero

namespace CycAut

open NumField ZPDeg ZPDeg2 ZPRed ZPMod GalFin ZPRing

section
variable {R : Type} (K : DetChain.CRing R)

theorem pw_add (x : R) (a : Nat) : ∀ b, Frobenius.pw K x (a + b) = K.mul (Frobenius.pw K x a) (Frobenius.pw K x b)
  | 0 => ((K.mul_comm _ _).trans (K.one_mul _)).symm
  | b + 1 => by
    show K.mul (Frobenius.pw K x (a + b)) x = K.mul (Frobenius.pw K x a) (K.mul (Frobenius.pw K x b) x)
    rw [pw_add x a b, K.mul_assoc]

theorem pw_pw (x : R) (a : Nat) : ∀ b, Frobenius.pw K (Frobenius.pw K x a) b = Frobenius.pw K x (a * b)
  | 0 => rfl
  | b + 1 => by
    show K.mul (Frobenius.pw K (Frobenius.pw K x a) b) (Frobenius.pw K x a) = Frobenius.pw K x (a * b + a)
    rw [pw_pw x a b, pw_add]

/-- 1 + x + … + x^(m−1). -/
def gs (x : R) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (gs x m) (Frobenius.pw K x m)

/-- (x − 1)(1 + x + … + x^(m−1)) = x^m − 1. -/
theorem geo (x : R) : ∀ m, K.mul (K.add x (K.neg K.one)) (gs K x m) = K.add (Frobenius.pw K x m) (K.neg K.one)
  | 0 => by
    show K.mul (K.add x (K.neg K.one)) K.zero = K.add K.one (K.neg K.one)
    lib_ring
  | m + 1 => by
    show K.mul (K.add x (K.neg K.one)) (K.add (gs K x m) (Frobenius.pw K x m))
      = K.add (K.mul (Frobenius.pw K x m) x) (K.neg K.one)
    calc K.mul (K.add x (K.neg K.one)) (K.add (gs K x m) (Frobenius.pw K x m))
        = K.add (K.mul (K.add x (K.neg K.one)) (gs K x m)) (K.mul (K.add x (K.neg K.one)) (Frobenius.pw K x m)) := by
          lib_ring
      _ = K.add (K.add (Frobenius.pw K x m) (K.neg K.one)) (K.mul (K.add x (K.neg K.one)) (Frobenius.pw K x m)) := by
          rw [geo x m]
      _ = K.add (K.mul (Frobenius.pw K x m) x) (K.neg K.one) := by lib_ring

/-- 1 + x + … + x^n = 1 + x (1 + … + x^(n−1)). -/
theorem gs_front (x : R) : ∀ n, gs K x (n + 1) = K.add K.one (K.mul x (gs K x n))
  | 0 => by
    show K.add K.zero K.one = K.add K.one (K.mul x K.zero)
    lib_ring
  | n + 1 => by
    show K.add (gs K x (n + 1)) (K.mul (Frobenius.pw K x n) x) = K.add K.one (K.mul x (K.add (gs K x n) (Frobenius.pw K x n)))
    rw [gs_front x n]
    lib_ring

/-- **the ring identity**: (X − 1) S = (X − 1) F (A B − X C S). -/
theorem key (X u P F S A B C : R)
    (h1 : K.mul (K.add u (K.neg K.one)) S = K.mul (K.add P (K.neg K.one)) B)
    (h2 : K.mul (K.add u (K.neg K.one)) A = K.add (K.mul X (K.mul (K.add P (K.neg K.one)) C)) (K.add X (K.neg K.one)))
    (h3 : K.mul (K.add X (K.neg K.one)) F = K.add P (K.neg K.one)) :
    K.mul (K.add X (K.neg K.one)) S
      = K.mul (K.add X (K.neg K.one)) (K.mul F (K.add (K.mul A B) (K.neg (K.mul X (K.mul C S))))) :=
  calc K.mul (K.add X (K.neg K.one)) S
      = K.mul (K.add (K.mul (K.add u (K.neg K.one)) A) (K.neg (K.mul X (K.mul (K.add P (K.neg K.one)) C)))) S := by
        rw [h2]; lib_ring
    _ = K.add (K.mul A (K.mul (K.add u (K.neg K.one)) S)) (K.neg (K.mul X (K.mul C (K.mul (K.add P (K.neg K.one)) S)))) := by
        lib_ring
    _ = K.add (K.mul A (K.mul (K.add P (K.neg K.one)) B)) (K.neg (K.mul X (K.mul C (K.mul (K.add P (K.neg K.one)) S)))) := by
        rw [h1]
    _ = K.mul (K.add P (K.neg K.one)) (K.add (K.mul A B) (K.neg (K.mul X (K.mul C S)))) := by lib_ring
    _ = K.mul (K.mul (K.add X (K.neg K.one)) F) (K.add (K.mul A B) (K.neg (K.mul X (K.mul C S)))) := by rw [h3]
    _ = K.mul (K.add X (K.neg K.one)) (K.mul F (K.add (K.mul A B) (K.neg (K.mul X (K.mul C S))))) := by lib_ring

theorem mul_sub_zero (x a b : R) (h : K.mul x a = K.mul x b) : K.mul x (K.add a (K.neg b)) = K.zero :=
  calc K.mul x (K.add a (K.neg b)) = K.add (K.mul x a) (K.neg (K.mul x b)) := by lib_ring
    _ = K.add (K.mul x b) (K.neg (K.mul x b)) := by rw [h]
    _ = K.zero := by lib_ring

theorem eq_of_sub (a b : R) (h : K.add a (K.neg b) = K.zero) : a = b :=
  calc a = K.add (K.add a (K.neg b)) b := by lib_ring
    _ = K.add K.zero b := by rw [h]
    _ = b := by lib_ring

end

/-- y in ℤ[y]. -/
def Y : T := nz [0, 1]

theorem cf_ym1 : PEq (polyR.add Y (polyR.neg polyR.one)).1 [-1, 1] := fun i => by
  show cf (add (nz [0, 1]) (neg (nz [1]))).1 i = cf [-1, 1] i
  rw [cfA, cfN, cf_nz, cf_nz]
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      show cf [] i + - cf [] (i + 1) = cf [] i
      rw [cf_nil, cf_nil]
      lib_int

/-- **y − 1 cancels in ℤ[y]**. -/
theorem cancel1 (Z : T) (h : polyR.mul (polyR.add Y (polyR.neg polyR.one)) Z = polyR.zero) : Z = polyR.zero := by
  have hc : ∀ k, cf (mulZ [-1, 1] Z.1) k = 0 := fun k =>
    (mul_congr_l Z.1 _ _ cf_ym1 k).symm.trans ((cfM _ Z k).symm.trans
      ((congrArg (fun t : T => cf t.1 k) h).trans (cf0 k)))
  have hz : ∀ k, cf Z.1 k = 0 := fun k => by
    induction k with
    | zero =>
      have e : -1 * cf Z.1 0 + 0 = 0 := (cf_mul_cons (-1) [1] Z.1 0).symm.trans (hc 0)
      calc cf Z.1 0 = -(-1 * cf Z.1 0 + 0) := by lib_int
        _ = -0 := by rw [e]
        _ = 0 := rfl
    | succ k ih =>
      have e : -1 * cf Z.1 (k + 1) + cf (mulZ [1] Z.1) k = 0 := (cf_mul_cons (-1) [1] Z.1 (k + 1)).symm.trans (hc (k + 1))
      rw [CompY1.cf_one, ih] at e
      calc cf Z.1 (k + 1) = -(-1 * cf Z.1 (k + 1) + 0) := by lib_int
        _ = -0 := by rw [e]
        _ = 0 := rfl
  exact eqT Z zero (fun k => (hz k).trans (cf0 k).symm)

theorem nz_peq (p q : ZP) (h : PEq p q) : nz p = nz q :=
  eqT _ _ fun i => (cf_nz p i).trans ((h i).trans (cf_nz q i).symm)

theorem nz_mul (p q : ZP) : nz (mulZ p q) = polyR.mul (nz p) (nz q) := eqT _ _ fun i => by
  show cf (nz (mulZ p q)).1 i = cf (mul (nz p) (nz q)).1 i
  rw [cf_nz, cfM, mul_congr_l (nz q).1 (nz p).1 p (cf_nz p) i, mul_comm_cf p (nz q).1 i,
    mul_congr_l p (nz q).1 q (cf_nz q) i, mul_comm_cf q p i]

theorem nz_add (p q : ZP) : nz (addZ p q) = polyR.add (nz p) (nz q) := eqT _ _ fun i => by
  show cf (nz (addZ p q)).1 i = cf (add (nz p) (nz q)).1 i
  rw [cf_nz, cfA, cf_nz p i, cf_nz q i, cf_addZ]

theorem nz_pow (s : ZP) : ∀ k, nz (powZ s k) = Frobenius.pw polyR (nz s) k
  | 0 => rfl
  | k + 1 => by
    show nz (mulZ s (powZ s k)) = polyR.mul (Frobenius.pw polyR (nz s) k) (nz s)
    rw [nz_mul, nz_pow s k]
    exact mul_comm' _ _

/-- y^a. -/
def mono : Nat → ZP
  | 0 => [1]
  | a + 1 => 0 :: mono a

theorem nz_cons0 (q : ZP) : nz (0 :: q) = polyR.mul Y (nz q) := eqT _ _ fun i => by
  show cf (nz (0 :: q)).1 i = cf (mul (nz [0, 1]) (nz q)).1 i
  rw [cf_nz, cfM, mul_congr_l (nz q).1 (nz [0, 1]).1 [0, 1] (cf_nz _) i, cf_mul_cons]
  cases i with
  | zero =>
    show (0 : Int) = 0 * cf (nz q).1 0 + 0
    lib_int
  | succ k =>
    show cf q k = 0 * cf (nz q).1 (k + 1) + cf (mulZ [1] (nz q).1) k
    rw [CompY1.cf_one, cf_nz q k]
    lib_int

theorem nz_mono : ∀ a, nz (mono a) = Frobenius.pw polyR Y a
  | 0 => rfl
  | a + 1 => by
    show nz (0 :: mono a) = polyR.mul (Frobenius.pw polyR Y a) Y
    rw [nz_cons0, nz_mono a]
    exact mul_comm' _ _

theorem cons_peq (c : Int) (q : ZP) : PEq (c :: q) (addZ [c] (0 :: q)) := fun i => by
  rw [cf_addZ]
  cases i with
  | zero =>
    show c = c + 0
    lib_int
  | succ k =>
    show cf q k = cf [] k + cf q k
    rw [cf_nil]
    lib_int

theorem nz_rep : ∀ n, nz (CycloIrr.rep n) = gs polyR Y n
  | 0 => rfl
  | n + 1 => by
    show nz (1 :: CycloIrr.rep n) = gs polyR Y (n + 1)
    (rw [nz_peq _ _ (cons_peq 1 (CycloIrr.rep n)), nz_add, nz_cons0, nz_rep n, gs_front]) <;> rfl

theorem ipow1 : ∀ n : Nat, Int.ofNat 1 ^ n = 1
  | 0 => rfl
  | n + 1 => by
    show Int.ofNat 1 ^ n * Int.ofNat 1 = 1
    (rw [ipow1 n]) <;> rfl

theorem nz_sc1 (m : Nat) (p : ZP) : nz (scZ (1 * Int.ofNat 1 ^ m) p) = nz p := nz_peq _ _ fun i => by
  rw [cf_scZ, ipow1]
  lib_int

/-- the numerator of Φ_n(s) with denominator 1, in ℤ[y]. -/
theorem hcomp_rep (s : ZP) : ∀ n i, nz (hcompAux s (Int.ofNat 1) (CycloIrr.rep n) i)
    = polyR.mul (Frobenius.pw polyR (nz s) i) (gs polyR (nz s) n)
  | 0, i => by
    show polyR.zero = polyR.mul (Frobenius.pw polyR (nz s) i) polyR.zero
    lib_ring
  | n + 1, i => by
    show nz (addZ (scZ (1 * Int.ofNat 1 ^ (CycloIrr.rep n).length) (powZ s i)) (hcompAux s (Int.ofNat 1) (CycloIrr.rep n) (i + 1)))
      = polyR.mul (Frobenius.pw polyR (nz s) i) (gs polyR (nz s) (n + 1))
    rw [nz_add, nz_sc1, nz_pow, hcomp_rep s n (i + 1), gs_front]
    show polyR.add (Frobenius.pw polyR (nz s) i)
        (polyR.mul (polyR.mul (Frobenius.pw polyR (nz s) i) (nz s)) (gs polyR (nz s) n))
      = polyR.mul (Frobenius.pw polyR (nz s) i) (polyR.add polyR.one (polyR.mul (nz s) (gs polyR (nz s) n)))
    lib_ring

/-- the cofactor Q with Φ_n(y^a) = Φ_n Q. -/
def Qd (n a b k : Nat) : T :=
  polyR.add (polyR.mul (gs polyR (Frobenius.pw polyR Y a) b) (gs polyR (Frobenius.pw polyR Y n) a))
    (polyR.neg (polyR.mul Y (polyR.mul (gs polyR (Frobenius.pw polyR Y n) k) (gs polyR (Frobenius.pw polyR Y a) n))))

/-- **Φ_n(y^a) = Φ_n · Q in ℤ[y]** when ab = 1 + nk. -/
theorem phi_dvd (n a b k : Nat) (hab : a * b = 1 + n * k) :
    gs polyR (Frobenius.pw polyR Y a) n = polyR.mul (gs polyR Y n) (Qd n a b k) := by
  have e1 : Frobenius.pw polyR (Frobenius.pw polyR Y a) n = Frobenius.pw polyR (Frobenius.pw polyR Y n) a := by
    rw [pw_pw, pw_pw, (by lib_nat : a * n = n * a)]
  have h1 : polyR.mul (polyR.add (Frobenius.pw polyR Y a) (polyR.neg polyR.one)) (gs polyR (Frobenius.pw polyR Y a) n)
      = polyR.mul (polyR.add (Frobenius.pw polyR Y n) (polyR.neg polyR.one)) (gs polyR (Frobenius.pw polyR Y n) a) :=
    (geo polyR _ n).trans ((congrArg (fun t => polyR.add t (polyR.neg polyR.one)) e1).trans (geo polyR _ a).symm)
  have e2 : Frobenius.pw polyR (Frobenius.pw polyR Y a) b
      = polyR.mul (Frobenius.pw polyR Y 1) (Frobenius.pw polyR (Frobenius.pw polyR Y n) k) := by
    rw [pw_pw, pw_pw, hab, pw_add]
  have h2 : polyR.mul (polyR.add (Frobenius.pw polyR Y a) (polyR.neg polyR.one)) (gs polyR (Frobenius.pw polyR Y a) b)
      = polyR.add (polyR.mul Y (polyR.mul (polyR.add (Frobenius.pw polyR Y n) (polyR.neg polyR.one))
          (gs polyR (Frobenius.pw polyR Y n) k))) (polyR.add Y (polyR.neg polyR.one)) := by
    rw [geo polyR _ b, geo polyR _ k, e2]
    show polyR.add (polyR.mul (polyR.mul polyR.one Y) (Frobenius.pw polyR (Frobenius.pw polyR Y n) k)) (polyR.neg polyR.one)
      = polyR.add (polyR.mul Y (polyR.add (Frobenius.pw polyR (Frobenius.pw polyR Y n) k) (polyR.neg polyR.one)))
          (polyR.add Y (polyR.neg polyR.one))
    lib_ring
  have hk := key polyR Y (Frobenius.pw polyR Y a) (Frobenius.pw polyR Y n) (gs polyR Y n)
    (gs polyR (Frobenius.pw polyR Y a) n) (gs polyR (Frobenius.pw polyR Y a) b) (gs polyR (Frobenius.pw polyR Y n) a)
    (gs polyR (Frobenius.pw polyR Y n) k) h1 h2 (geo polyR Y n)
  exact eq_of_sub polyR _ _ (cancel1 _ (mul_sub_zero polyR _ _ _ hk))

/-- **σ_a : ζ ↦ ζ^a is an automorphism of ℚ(ζ_p)**, p = j + 2 prime, ab = 1 + pk. -/
def sigA (j : Nat) (hp : PrimeN (j + 1 + 1)) (a b k : Nat) (hab : a * b = 1 + (j + 1 + 1) * k) :
    Aut (CycloIrr.nfCyc j hp) where
  s := mono a
  d := 1
  pos := Nat.le_refl 1
  root := by
    have E : nz (hcomp (CycloIrr.rep (j + 1 + 1)) (mono a) (Int.ofNat 1))
        = polyR.mul (nz (CycloIrr.rep (j + 1 + 1))) (Qd (j + 1 + 1) a b k) := by
      show nz (hcompAux (mono a) (Int.ofNat 1) (CycloIrr.rep (j + 1 + 1)) 0) = _
      rw [hcomp_rep, nz_mono, nz_rep]
      show polyR.mul polyR.one (gs polyR (Frobenius.pw polyR Y a) (j + 1 + 1)) = _
      rw [polyR.one_mul]
      exact phi_dvd (j + 1 + 1) a b k hab
    exact DvdZero.dvd_zero (CycloIrr.rep (j + 1 + 1)) _ (CycloIrr.phi_monic (j + 1)) (Qd (j + 1 + 1) a b k).1
      (fun i => (cf_nz _ i).symm.trans ((congrArg (fun t : T => cf t.1 i) E).trans ((cfM _ _ i).trans
        ((mul_congr_l (Qd (j + 1 + 1) a b k).1 _ _ (cf_nz (CycloIrr.rep (j + 1 + 1))) i).trans (mul_comm_cf _ _ i)))))

end CycAut

#print axioms CycAut.pw_add
#print axioms CycAut.pw_pw
#print axioms CycAut.gs
#print axioms CycAut.geo
#print axioms CycAut.gs_front
#print axioms CycAut.key
#print axioms CycAut.mul_sub_zero
#print axioms CycAut.eq_of_sub
#print axioms CycAut.Y
#print axioms CycAut.cf_ym1
#print axioms CycAut.cancel1
#print axioms CycAut.nz_peq
#print axioms CycAut.nz_mul
#print axioms CycAut.nz_add
#print axioms CycAut.nz_pow
#print axioms CycAut.mono
#print axioms CycAut.nz_cons0
#print axioms CycAut.nz_mono
#print axioms CycAut.cons_peq
#print axioms CycAut.nz_rep
#print axioms CycAut.ipow1
#print axioms CycAut.nz_sc1
#print axioms CycAut.hcomp_rep
#print axioms CycAut.Qd
#print axioms CycAut.phi_dvd
#print axioms CycAut.sigA
