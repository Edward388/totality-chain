/-
  lang/CycPkSqf — Φ = Φ_(p^(k+1)) is squarefree modulo every prime ℓ ≠ p, so ℚ(ζ_(p^(k+1))) has a prime over ℓ
  (P1j tool J5d-2). With h = y^N − 1, h Φ = y^n − 1 (n = p^(k+1)) and D(hΦ) = n y^(n−1) (PolyDer), so for
  c n = 1 + ℓ t (c = b^(k+1), p b = 1 + ℓ t'):
    (−c n h + c y D h) Φ + (c y h) D Φ = −c n (y^n − 1) + c y n y^(n−1) = c n.
    powInv                     b^m p^m = 1 + ℓ t for every m when p b = 1 + ℓ t'
    hPhi, dg                   h Φ = y^n − 1;  D h · Φ + h · D Φ = n y^(n−1)
    uK, vK, bezK               the Bézout pair and the identity u Φ + v Φ' = c n
    sqfPk, place_pk            SqfreeMod ℓ Φ; ∃ a place P of ℚ(ζ_(p^(k+1))) with P.p = ℓ
  Lean 4 core plus lang/PolyDer, lang/CycPkGal, lang/IrrEx; proofs by hand (lib_ring, lib_nat, lib_int), no axioms.
-/
import lang.PolyDer
import lang.CycPkGal
import lang.IrrEx

namespace CycPkSqf

open NumField ZPDeg ZPRing PDiv CycAut PolyDer

theorem powInv (P b L t : Nat) (h : P * b = 1 + L * t) : ∀ m, Exists fun t' : Nat => b ^ m * P ^ m = 1 + L * t'
  | 0 => ⟨0, by show 1 * 1 = 1 + L * 0; lib_nat⟩
  | m + 1 => match powInv P b L t h m with
    | ⟨t', ht⟩ => ⟨t' + t + L * t' * t, by
        show b ^ m * b * (P ^ m * P) = 1 + L * (t' + t + L * t' * t)
        rw [(by generalize b ^ m = B; generalize P ^ m = Q; lib_nat : b ^ m * b * (P ^ m * P) = (b ^ m * P ^ m) * (P * b)),
          ht, h]
        lib_nat⟩

/-- h Φ = y^n − 1. -/
theorem hPhi (j k : Nat) : polyR.mul (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one)) (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)) = polyR.add (Frobenius.pw polyR Y (((j + 1 + 1) ^ k) * (j + 1 + 1))) (polyR.neg polyR.one) := by
  rw [geo polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1), CycRoots.pw_pw]

/-- D h · Φ + h · D Φ = n y^(n−1). -/
theorem dg (j k n : Nat) (hn : ((j + 1 + 1) ^ k) * (j + 1 + 1) = n + 1) :
    polyR.add (polyR.mul (D (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one))) (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1))) (polyR.mul (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one)) (D (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)))) = polyR.mul (cst (Int.ofNat (n + 1))) (Frobenius.pw polyR Y n) := by
  rw [← D_mul, hPhi, hn, D_add, D_pwY, D_neg, D_one]
  lib_ring

/-- the Bézout pair. -/
def uK (j k c n : Nat) : T :=
  polyR.add (polyR.neg (polyR.mul (cst (Int.ofNat (c * (n + 1)))) (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one)))) (polyR.mul (polyR.mul (cst (Int.ofNat c)) Y) (D (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one))))

def vK (j k c : Nat) : T := polyR.mul (polyR.mul (cst (Int.ofNat c)) Y) (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one))

/-- **u Φ + v Φ' = c n**. -/
theorem bezK (j k c n : Nat) (hn : ((j + 1 + 1) ^ k) * (j + 1 + 1) = n + 1) :
    polyR.add (polyR.mul (uK j k c n) (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1))) (polyR.mul (vK j k c) (D (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)))) = cst (Int.ofNat (c * (n + 1))) := by
  have e1 := hPhi j k
  rw [hn] at e1
  have e2 := dg j k n hn
  show polyR.add (polyR.mul (polyR.add (polyR.neg (polyR.mul (cst (Int.ofNat (c * (n + 1)))) (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one))))
      (polyR.mul (polyR.mul (cst (Int.ofNat c)) Y) (D (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one))))) (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)))
    (polyR.mul (polyR.mul (polyR.mul (cst (Int.ofNat c)) Y) (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one))) (D (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)))) = _
  rw [(by lib_ring : polyR.add (polyR.mul (polyR.add (polyR.neg (polyR.mul (cst (Int.ofNat (c * (n + 1)))) (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one))))
      (polyR.mul (polyR.mul (cst (Int.ofNat c)) Y) (D (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one))))) (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)))
    (polyR.mul (polyR.mul (polyR.mul (cst (Int.ofNat c)) Y) (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one))) (D (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1))))
      = polyR.add (polyR.neg (polyR.mul (cst (Int.ofNat (c * (n + 1)))) (polyR.mul (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one)) (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)))))
          (polyR.mul (polyR.mul (cst (Int.ofNat c)) Y) (polyR.add (polyR.mul (D (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one))) (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1))) (polyR.mul (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one)) (D (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1))))))),
    e1, e2, (show Int.ofNat (c * (n + 1)) = Int.ofNat c * Int.ofNat (n + 1) from rfl), cst_mul, CycSqf.pw_s Y n]
  lib_ring

/-- **Φ_(p^(k+1)) is squarefree modulo every prime ℓ ≠ p**. -/
theorem sqfPk (j k : Nat) (hp : PrimeN (j + 1 + 1)) (L : Nat) (hL : PrimeN L) (hne : L = (j + 1 + 1) → False) :
    SqfreeMod L (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1 :=
  match CycSqf.inv_p j hp L hL hne, CycPkGal.npS j k with
  | ⟨b, t, hbt⟩, ⟨n, hn⟩ =>
    match powInv (j + 1 + 1) b L t hbt (k + 1) with
    | ⟨t', ht'⟩ =>
      have hc : b ^ (k + 1) * (n + 1) = 1 + L * t' := by
        rw [← hn]
        exact ht'
      have hN : nz (addZ (mulZ (uK j k (b ^ (k + 1)) n).1 (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1) (mulZ (vK j k (b ^ (k + 1))).1 (derZ (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1)))
          = cst (Int.ofNat (1 + L * t')) := by
        rw [nz_add, nz_mul, nz_mul, CycSqf.nz_val, CycSqf.nz_val, CycSqf.nz_val, ← hc]
        exact bezK j k (b ^ (k + 1)) n hn
      have hcf : ∀ i, cf (addZ (mulZ (uK j k (b ^ (k + 1)) n).1 (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1) (mulZ (vK j k (b ^ (k + 1))).1 (derZ (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1))) i
          = cf [Int.ofNat (1 + L * t')] i := fun i => by
        rw [← cf_nz _ i, hN]
        exact cf_nz _ i
      ⟨(uK j k (b ^ (k + 1)) n).1, (vK j k (b ^ (k + 1))).1, fun i =>
        match i with
        | 0 => ⟨Int.ofNat t', by
            rw [hcf 0]
            show Int.ofNat (1 + L * t') - 1 = Int.ofNat L * Int.ofNat t'
            rw [(show Int.ofNat (1 + L * t') = 1 + Int.ofNat L * Int.ofNat t' from rfl)]
            lib_int⟩
        | i + 1 => ⟨0, by
            rw [hcf (i + 1)]
            show cf [] i - cf [] i = Int.ofNat L * 0
            rw [cf_nil]
            lib_int⟩⟩

/-- **a prime of ℚ(ζ_(p^(k+1))) over every prime ℓ ≠ p**. -/
theorem place_pk (j k : Nat) (hp : PrimeN (j + 1 + 1)) (L : Nat) (hL : PrimeN L) (hne : L = (j + 1 + 1) → False) :
    Exists fun P : Place (CycPk.nfCycPk j k hp) => P.p = L :=
  IrrEx.place_ex (CycPk.nfCycPk j k hp) L hL (sqfPk j k hp L hL hne)

end CycPkSqf

#print axioms CycPkSqf.powInv
#print axioms CycPkSqf.hPhi
#print axioms CycPkSqf.dg
#print axioms CycPkSqf.uK
#print axioms CycPkSqf.vK
#print axioms CycPkSqf.bezK
#print axioms CycPkSqf.sqfPk
#print axioms CycPkSqf.place_pk
