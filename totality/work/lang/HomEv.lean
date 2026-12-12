/-
  lang/HomEv — homogeneous evaluation f(x : D) = Σ_j c_j x^j D^(len f − 1 − j) of a coefficient list, and the composition
  numerator hcomp f s d as s^i · f(s : d) for any denominator (P1j tool J5b-1). For Φ_(p^(k+1)) the list
  SL N q = Σ_(t ≤ q) y^(Nt) (padded to length Nq + 1) has f(x : D) = Σ_(k ≤ q) (x^N)^k (D^N)^(q−k) = hgs (x^N) (D^N) (q + 1).
    hgs_back                                  hgs X D (n + 1) = D · hgs X D n + X^n
    evH, zeros, len_zeros, len_app, len_addZ  the evaluation; zero lists; lengths
    evH_add, evH_zl, evH_zr, evH_one, evH_peq evaluation of sums of equal length, of zeros in front / behind, of [1]
    cst_pow, hcomp_evH                        nz (hcompAux s d f i) = s^i · f(s : d)
    SL, len_SL, evH_SL                        the padded list of Φ_p(y^N) and its value
    cf_zeros, cf_zr, cf_zl1, cf_SL            coefficients: cf (SL N q) = cf (Σ_(t ≤ q) y^(Nt))
    len_F, hcomp_phi                          hcomp Φ_(p^(k+1)) s d = Σ_(k<p) (s^N)^k (d^N)^(p−1−k)
  Lean 4 core plus lang/CycPk, lang/CycAll; proofs by hand (lib_ring, lib_nat, lib_int), no axioms.
-/
import lang.CycPk
import lang.CycAll
import lang.PolyEv

namespace HomEv

open NumField ZPDeg ZPRing PDiv CycAut GalFin

section
variable {R : Type} (K : DetChain.CRing R)

theorem hgs_back (X D : R) : ∀ n, CycRoots.hgs K X D (n + 1) = K.add (K.mul D (CycRoots.hgs K X D n)) (Frobenius.pw K X n)
  | 0 => by
    show K.add K.one (K.mul X K.zero) = K.add (K.mul D K.zero) K.one
    lib_ring
  | n + 1 => by
    show K.add (Frobenius.pw K D (n + 1)) (K.mul X (CycRoots.hgs K X D (n + 1)))
      = K.add (K.mul D (K.add (Frobenius.pw K D n) (K.mul X (CycRoots.hgs K X D n)))) (Frobenius.pw K X (n + 1))
    rw [hgs_back X D n]
    show K.add (K.mul (Frobenius.pw K D n) D) (K.mul X (K.add (K.mul D (CycRoots.hgs K X D n)) (Frobenius.pw K X n)))
      = K.add (K.mul D (K.add (Frobenius.pw K D n) (K.mul X (CycRoots.hgs K X D n)))) (K.mul (Frobenius.pw K X n) X)
    lib_ring
end

/-- f(x : D), Horner form with the matching power of D. -/
def evH (x D : T) : ZP → T
  | [] => polyR.zero
  | c :: e => polyR.add (polyR.mul (cst c) (Frobenius.pw polyR D e.length)) (polyR.mul x (evH x D e))

def zeros : Nat → ZP
  | 0 => []
  | n + 1 => 0 :: zeros n

theorem len_zeros : ∀ n, (zeros n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_zeros n)

theorem len_app : ∀ f g : ZP, (f ++ g).length = f.length + g.length
  | [], g => (by lib_nat : g.length = 0 + g.length)
  | _ :: f, g => by
    show (f ++ g).length + 1 = (f.length + 1) + g.length
    rw [len_app f g]
    lib_nat

theorem len_addZ : ∀ f g : ZP, f.length = g.length → (addZ f g).length = f.length
  | [], _, h => h.symm
  | _ :: _, [], _ => rfl
  | _ :: f, _ :: g, h => congrArg Nat.succ (len_addZ f g (Nat.succ.inj h))

theorem evH_add (x D : T) : ∀ f g : ZP, f.length = g.length → evH x D (addZ f g) = polyR.add (evH x D f) (evH x D g)
  | [], g, _ => by
    show evH x D g = polyR.add polyR.zero (evH x D g)
    lib_ring
  | a :: f, [], _ => by
    show evH x D (a :: f) = polyR.add (evH x D (a :: f)) polyR.zero
    lib_ring
  | a :: f, b :: g, h => by
    have hl : f.length = g.length := Nat.succ.inj h
    show polyR.add (polyR.mul (cst (a + b)) (Frobenius.pw polyR D (addZ f g).length)) (polyR.mul x (evH x D (addZ f g)))
      = polyR.add (polyR.add (polyR.mul (cst a) (Frobenius.pw polyR D f.length)) (polyR.mul x (evH x D f)))
          (polyR.add (polyR.mul (cst b) (Frobenius.pw polyR D g.length)) (polyR.mul x (evH x D g)))
    rw [len_addZ f g hl, evH_add x D f g hl, ← hl, FpPoly.cst_addF]
    lib_ring

theorem evH_zeros (x D : T) : ∀ n, evH x D (zeros n) = polyR.zero
  | 0 => rfl
  | n + 1 => by
    show polyR.add (polyR.mul (cst 0) (Frobenius.pw polyR D (zeros n).length)) (polyR.mul x (evH x D (zeros n))) = polyR.zero
    rw [evH_zeros x D n, PolyEv.cst_zero]
    lib_ring

/-- zeros in front multiply by x^n. -/
theorem evH_zl (x D : T) (f : ZP) : ∀ n, evH x D (zeros n ++ f) = polyR.mul (Frobenius.pw polyR x n) (evH x D f)
  | 0 => by
    show evH x D f = polyR.mul polyR.one (evH x D f)
    lib_ring
  | n + 1 => by
    show polyR.add (polyR.mul (cst 0) (Frobenius.pw polyR D (zeros n ++ f).length)) (polyR.mul x (evH x D (zeros n ++ f)))
      = polyR.mul (polyR.mul (Frobenius.pw polyR x n) x) (evH x D f)
    rw [evH_zl x D f n, PolyEv.cst_zero]
    lib_ring

/-- zeros behind multiply by D^n. -/
theorem evH_zr (x D : T) (n : Nat) : ∀ f : ZP, evH x D (f ++ zeros n) = polyR.mul (Frobenius.pw polyR D n) (evH x D f)
  | [] => by
    show evH x D (zeros n) = polyR.mul (Frobenius.pw polyR D n) polyR.zero
    rw [evH_zeros]
    lib_ring
  | c :: e => by
    show polyR.add (polyR.mul (cst c) (Frobenius.pw polyR D (e ++ zeros n).length)) (polyR.mul x (evH x D (e ++ zeros n)))
      = polyR.mul (Frobenius.pw polyR D n) (polyR.add (polyR.mul (cst c) (Frobenius.pw polyR D e.length)) (polyR.mul x (evH x D e)))
    rw [len_app, len_zeros, CycAut.pw_add polyR, evH_zr x D n e]
    lib_ring

theorem evH_one (x D : T) : evH x D [1] = polyR.one := by
  show polyR.add (polyR.mul (cst 1) polyR.one) (polyR.mul x polyR.zero) = polyR.one
  rw [PolyEv.cst_one]
  lib_ring

theorem evH_zero_list (x D : T) : ∀ f : ZP, (∀ i, cf f i = 0) → evH x D f = polyR.zero
  | [], _ => rfl
  | a :: f, h => by
    have ha : a = 0 := h 0
    show polyR.add (polyR.mul (cst a) (Frobenius.pw polyR D f.length)) (polyR.mul x (evH x D f)) = polyR.zero
    rw [ha, PolyEv.cst_zero, evH_zero_list x D f (fun i => h (i + 1))]
    lib_ring

theorem evH_peq (x D : T) : ∀ f g : ZP, PEq f g → f.length = g.length → evH x D f = evH x D g
  | [], [], _, _ => rfl
  | [], _ :: _, _, hl => Nat.noConfusion hl
  | _ :: _, [], _, hl => Nat.noConfusion hl
  | a :: f, b :: g, h, hl => by
    have hab : a = b := h 0
    have hfl : f.length = g.length := Nat.succ.inj hl
    show polyR.add (polyR.mul (cst a) (Frobenius.pw polyR D f.length)) (polyR.mul x (evH x D f))
      = polyR.add (polyR.mul (cst b) (Frobenius.pw polyR D g.length)) (polyR.mul x (evH x D g))
    rw [hab, hfl, evH_peq x D f g (fun i => h (i + 1)) hfl]

theorem cst_pow (dn : Nat) (n : Nat) : cst (Int.ofNat dn ^ n) = Frobenius.pw polyR (cst (Int.ofNat dn)) n :=
  (congrArg cst (by lib_int : Int.ofNat dn ^ n = 1 * Int.ofNat dn ^ n)).trans (CycAll.cst1pow dn n)

/-- **nz (hcompAux s d f i) = s^i · f(s : d)**. -/
theorem hcomp_evH (s : ZP) (dn : Nat) : ∀ (f : ZP) (i : Nat), nz (hcompAux s (Int.ofNat dn) f i)
    = polyR.mul (Frobenius.pw polyR (nz s) i) (evH (nz s) (cst (Int.ofNat dn)) f)
  | [], i => by
    show polyR.zero = polyR.mul (Frobenius.pw polyR (nz s) i) polyR.zero
    lib_ring
  | c :: f, i => by
    show nz (addZ (scZ (c * Int.ofNat dn ^ f.length) (powZ s i)) (hcompAux s (Int.ofNat dn) f (i + 1)))
      = polyR.mul (Frobenius.pw polyR (nz s) i)
          (polyR.add (polyR.mul (cst c) (Frobenius.pw polyR (cst (Int.ofNat dn)) f.length))
            (polyR.mul (nz s) (evH (nz s) (cst (Int.ofNat dn)) f)))
    rw [nz_add, nz_sc, nz_pow, hcomp_evH s dn f (i + 1), cst_mul, cst_pow]
    show polyR.add (polyR.mul (polyR.mul (cst c) (Frobenius.pw polyR (cst (Int.ofNat dn)) f.length)) (Frobenius.pw polyR (nz s) i))
        (polyR.mul (polyR.mul (Frobenius.pw polyR (nz s) i) (nz s)) (evH (nz s) (cst (Int.ofNat dn)) f)) = _
    lib_ring

/-- Σ_(t ≤ q) y^(Nt), padded to length Nq + 1. -/
def SL (N : Nat) : Nat → ZP
  | 0 => [1]
  | q + 1 => addZ (SL N q ++ zeros N) (zeros (N * (q + 1)) ++ [1])

theorem len_SL (N : Nat) : ∀ q, (SL N q).length = N * q + 1
  | 0 => rfl
  | q + 1 => by
    show (addZ (SL N q ++ zeros N) (zeros (N * (q + 1)) ++ [1])).length = N * (q + 1) + 1
    rw [len_addZ _ _ (by rw [len_app, len_app, len_SL N q, len_zeros, len_zeros]; show N * q + 1 + N = N * (q + 1) + 1; lib_nat),
      len_app, len_SL N q, len_zeros]
    show N * q + 1 + N = N * (q + 1) + 1
    lib_nat

/-- **f(x : D) for Φ_p(y^N)**: Σ_(k ≤ q) (x^N)^k (D^N)^(q−k). -/
theorem evH_SL (x D : T) (N : Nat) : ∀ q, evH x D (SL N q)
    = CycRoots.hgs polyR (Frobenius.pw polyR x N) (Frobenius.pw polyR D N) (q + 1)
  | 0 => by
    show evH x D [1] = _
    rw [evH_one]
    show polyR.one = polyR.add polyR.one (polyR.mul (Frobenius.pw polyR x N) polyR.zero)
    lib_ring
  | q + 1 => by
    show evH x D (addZ (SL N q ++ zeros N) (zeros (N * (q + 1)) ++ [1])) = _
    rw [evH_add x D _ _ (by rw [len_app, len_app, len_SL N q, len_zeros, len_zeros]; show N * q + 1 + N = N * (q + 1) + 1; lib_nat),
      evH_zr, evH_zl, evH_one, evH_SL x D N q, hgs_back polyR _ _ (q + 1), CycAut.pw_pw polyR x N (q + 1)]
    lib_ring

theorem cf_zeros : ∀ (n i : Nat), cf (zeros n) i = 0
  | 0, i => cf_nil i
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => cf_zeros n i

theorem cf_zr (n : Nat) : ∀ (f : ZP) (i : Nat), cf (f ++ zeros n) i = cf f i
  | [], i => (cf_zeros n i).trans (cf_nil i).symm
  | _ :: _, 0 => rfl
  | _ :: f, i + 1 => cf_zr n f i

theorem cf_zl1 : ∀ (m i : Nat), cf (zeros m ++ [1]) i = cf (mono m) i
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | m + 1, i + 1 => cf_zl1 m i

/-- the coefficients of SL N q are those of Σ_(t ≤ q) y^(Nt). -/
theorem cf_SL (N : Nat) : ∀ (q i : Nat), cf (SL N q) i = cf (gs polyR (Frobenius.pw polyR Y N) (q + 1)).1 i
  | 0, i => by
    show cf [1] i = cf (polyR.add polyR.zero polyR.one).1 i
    rw [FpPoly.cfAddT, CycPk.cf_zeroT]
    show cf [1] i = 0 + cf (nz [1]).1 i
    (rw [cf_nz]) <;> lib_int
  | q + 1, i => by
    show cf (addZ (SL N q ++ zeros N) (zeros (N * (q + 1)) ++ [1])) i
      = cf (polyR.add (gs polyR (Frobenius.pw polyR Y N) (q + 1)) (Frobenius.pw polyR (Frobenius.pw polyR Y N) (q + 1))).1 i
    rw [cf_addZ, cf_zr, cf_zl1, cf_SL N q i, FpPoly.cfAddT, CycAut.pw_pw polyR Y N (q + 1), CycPk.cfPw]

/-- the length of Φ_(p^(k+1)) as a trimmed list. -/
theorem len_F (j k : Nat) : (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1.length = ((j + 1 + 1) ^ k) * (j + 1) + 1 := by
  have hd : (trimZ (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1).length - 1 = ((j + 1 + 1) ^ k) * (j + 1) := CycPk.phiPk_deg j k
  rw [(gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).2] at hd
  have ht := CycPk.phiPk_top j k
  revert hd ht
  generalize (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1 = F
  intro hd ht
  match F, hd, ht with
  | [], _, ht => exact absurd ((cf_nil _).symm.trans ht) (fun e => ZPDeg2.zero_ne_one' e)
  | _ :: l, hd, _ => exact congrArg Nat.succ hd

/-- **hcomp Φ_(p^(k+1)) s d = Σ_(k ≤ p−1) (s^N)^k (d^N)^(p−1−k)**. -/
theorem hcomp_phi (j k : Nat) (s : ZP) (dn : Nat) :
    nz (hcomp (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1 s (Int.ofNat dn))
      = CycRoots.hgs polyR (Frobenius.pw polyR (nz s) ((j + 1 + 1) ^ k)) (Frobenius.pw polyR (cst (Int.ofNat dn)) ((j + 1 + 1) ^ k)) (j + 1 + 1) :=
  (hcomp_evH s dn _ 0).trans (by
    show polyR.mul polyR.one (evH (nz s) (cst (Int.ofNat dn)) (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1) = _
    rw [evH_peq _ _ _ (SL ((j + 1 + 1) ^ k) (j + 1)) (fun i => (cf_SL ((j + 1 + 1) ^ k) (j + 1) i).symm) ((len_F j k).trans (len_SL ((j + 1 + 1) ^ k) (j + 1)).symm),
      evH_SL]
    lib_ring)

end HomEv

#print axioms HomEv.hgs_back
#print axioms HomEv.evH
#print axioms HomEv.zeros
#print axioms HomEv.len_zeros
#print axioms HomEv.len_app
#print axioms HomEv.len_addZ
#print axioms HomEv.evH_add
#print axioms HomEv.evH_zeros
#print axioms HomEv.evH_zl
#print axioms HomEv.evH_zr
#print axioms HomEv.evH_one
#print axioms HomEv.evH_zero_list
#print axioms HomEv.evH_peq
#print axioms HomEv.cst_pow
#print axioms HomEv.hcomp_evH
#print axioms HomEv.SL
#print axioms HomEv.len_SL
#print axioms HomEv.evH_SL
#print axioms HomEv.cf_zeros
#print axioms HomEv.cf_zr
#print axioms HomEv.cf_zl1
#print axioms HomEv.cf_SL
#print axioms HomEv.len_F
#print axioms HomEv.hcomp_phi
