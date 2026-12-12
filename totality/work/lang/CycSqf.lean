/-
  lang/CycSqf — Φ_p is squarefree modulo every prime ℓ ≠ p (tool E3 of P1e').
  With D_m = Φ_m' (derZ), D_(m+1) = Φ_m + y D_m, and by induction Φ_(m+1) + (y − 1) D_(m+1) = (m + 1) y^m. With
  y^p = 1 + (y − 1) Φ_p this gives (y − p (y − 1)) Φ_p + y (y − 1) Φ_p' = p, and multiplying by p⁻¹ mod ℓ
  (p b = 1 + ℓ t) gives u Φ_p + v Φ_p' ≡ 1 (mod ℓ).
    cst_one, cst_succ, nz_cons    constants and c :: q = c + y q in ℤ[y]
    der_aux, drep                 derAux k p = k p + y p'; Φ_(m+1)' = Φ_m + y Φ_m'
    key                           Φ_(m+1) + (y − 1) Φ_(m+1)' = (m + 1) y^m
    bez_p                         (y − p (y − 1)) Φ_p + y (y − 1) Φ_p' = p
    inv_p                         p b = 1 + ℓ t for a prime ℓ ≠ p
    nz_val, uS, vS, bez_b         u Φ_p + v Φ_p' = p b
    sqf_cyc                       SqfreeMod ℓ Φ_p
  Lean 4 core plus lang/CycAll; proofs by hand (lib_ring), no axioms.
-/
import lang.CycAll

namespace CycSqf

open NumField ZPDeg ZPDeg2 ZPRed ZPRed2 GalFin ZPRing PDiv CycAut CycAll

theorem cst_one : cst (Int.ofNat 1) = polyR.one := rfl

theorem cst_succ (k : Nat) : cst (Int.ofNat (k + 1)) = polyR.add (cst (Int.ofNat k)) polyR.one :=
  eqT _ _ fun i => by
    show cf (nz [Int.ofNat (k + 1)]).1 i = cf (add (nz [Int.ofNat k]) (nz [1])).1 i
    rw [cfA, cf_nz, cf_nz, cf_nz]
    cases i <;> rfl

theorem nz_cons (c : Int) (q : ZP) : nz (c :: q) = polyR.add (cst c) (polyR.mul Y (nz q)) := by
  (rw [nz_peq _ _ (cons_peq c q), nz_add, nz_cons0]) <;> rfl

theorem pw_s (x : T) (n : Nat) : Frobenius.pw polyR x (n + 1) = polyR.mul (Frobenius.pw polyR x n) x := rfl

/-- derAux k p = k p + y p'. -/
theorem der_aux : ∀ (p : ZP) (k : Nat), nz (derAux k p)
    = polyR.add (polyR.mul (cst (Int.ofNat k)) (nz p)) (polyR.mul Y (nz (derZ p)))
  | [], _ => by
    show polyR.zero = polyR.add (polyR.mul (cst (Int.ofNat _)) polyR.zero) (polyR.mul Y polyR.zero)
    lib_ring
  | a :: q, k => by
    show nz ((Int.ofNat k * a) :: derAux (k + 1) q)
      = polyR.add (polyR.mul (cst (Int.ofNat k)) (nz (a :: q))) (polyR.mul Y (nz (derAux 1 q)))
    rw [nz_cons, nz_cons, der_aux q (k + 1), der_aux q 1, cst_succ k, cst_mul, cst_one]
    lib_ring

/-- Φ_(m+1)' = Φ_m + y Φ_m'. -/
theorem drep (m : Nat) : nz (derZ (CycloIrr.rep (m + 1)))
    = polyR.add (gs polyR Y m) (polyR.mul Y (nz (derZ (CycloIrr.rep m)))) := by
  show nz (derAux 1 (CycloIrr.rep m)) = _
  rw [der_aux, nz_rep, cst_one]
  lib_ring

/-- **Φ_(m+1) + (y − 1) Φ_(m+1)' = (m + 1) y^m**. -/
theorem key : ∀ m, polyR.add (gs polyR Y (m + 1))
    (polyR.mul (polyR.add Y (polyR.neg polyR.one)) (nz (derZ (CycloIrr.rep (m + 1)))))
    = polyR.mul (cst (Int.ofNat (m + 1))) (Frobenius.pw polyR Y m)
  | 0 => by
    show polyR.add (polyR.add polyR.zero polyR.one) (polyR.mul (polyR.add Y (polyR.neg polyR.one)) polyR.zero)
      = polyR.mul (cst (Int.ofNat 1)) polyR.one
    rw [cst_one]
    lib_ring
  | m + 1 => by
    have ih := key m
    have g := geo polyR Y (m + 1)
    rw [drep (m + 1), gs_front polyR Y (m + 1), cst_succ (m + 1)]
    calc polyR.add (polyR.add polyR.one (polyR.mul Y (gs polyR Y (m + 1))))
          (polyR.mul (polyR.add Y (polyR.neg polyR.one))
            (polyR.add (gs polyR Y (m + 1)) (polyR.mul Y (nz (derZ (CycloIrr.rep (m + 1)))))))
        = polyR.add (polyR.add polyR.one (polyR.mul (polyR.add Y (polyR.neg polyR.one)) (gs polyR Y (m + 1))))
            (polyR.mul Y (polyR.add (gs polyR Y (m + 1))
              (polyR.mul (polyR.add Y (polyR.neg polyR.one)) (nz (derZ (CycloIrr.rep (m + 1))))))) := by lib_ring
      _ = polyR.add (polyR.add polyR.one (polyR.add (Frobenius.pw polyR Y (m + 1)) (polyR.neg polyR.one)))
            (polyR.mul Y (polyR.mul (cst (Int.ofNat (m + 1))) (Frobenius.pw polyR Y m))) := by rw [g, ih]
      _ = polyR.mul (polyR.add (cst (Int.ofNat (m + 1))) polyR.one) (Frobenius.pw polyR Y (m + 1)) := by
        rw [pw_s Y m]
        lib_ring

/-- **(y − p (y − 1)) Φ_p + y (y − 1) Φ_p' = p**. -/
theorem bez_p (j : Nat) :
    polyR.add (polyR.mul (polyR.add Y (polyR.neg (polyR.mul (cst (Int.ofNat (j + 1 + 1))) (polyR.add Y (polyR.neg polyR.one)))))
        (nz (CycloIrr.rep (j + 1 + 1))))
      (polyR.mul (polyR.mul Y (polyR.add Y (polyR.neg polyR.one))) (nz (derZ (CycloIrr.rep (j + 1 + 1)))))
    = cst (Int.ofNat (j + 1 + 1)) := by
  rw [nz_rep]
  have k := key (j + 1)
  have g := geo polyR Y (j + 1 + 1)
  calc polyR.add (polyR.mul (polyR.add Y (polyR.neg (polyR.mul (cst (Int.ofNat (j + 1 + 1)))
          (polyR.add Y (polyR.neg polyR.one))))) (gs polyR Y (j + 1 + 1)))
        (polyR.mul (polyR.mul Y (polyR.add Y (polyR.neg polyR.one))) (nz (derZ (CycloIrr.rep (j + 1 + 1)))))
      = polyR.add (polyR.mul Y (polyR.add (gs polyR Y (j + 1 + 1))
            (polyR.mul (polyR.add Y (polyR.neg polyR.one)) (nz (derZ (CycloIrr.rep (j + 1 + 1)))))))
          (polyR.neg (polyR.mul (cst (Int.ofNat (j + 1 + 1)))
            (polyR.mul (polyR.add Y (polyR.neg polyR.one)) (gs polyR Y (j + 1 + 1))))) := by lib_ring
    _ = polyR.add (polyR.mul Y (polyR.mul (cst (Int.ofNat (j + 1 + 1))) (Frobenius.pw polyR Y (j + 1))))
          (polyR.neg (polyR.mul (cst (Int.ofNat (j + 1 + 1)))
            (polyR.add (Frobenius.pw polyR Y (j + 1 + 1)) (polyR.neg polyR.one)))) := by rw [k, g]
    _ = cst (Int.ofNat (j + 1 + 1)) := by
      rw [pw_s Y (j + 1)]
      lib_ring

/-- p b = 1 + ℓ t for a prime ℓ ≠ p. -/
theorem inv_p (j : Nat) (hp : PrimeN (j + 1 + 1)) (L : Nat) (hL : PrimeN L) (hne : L = j + 1 + 1 → False) :
    Exists fun b : Nat => Exists fun t : Nat => (j + 1 + 1) * b = 1 + L * t :=
  match le_ex hL.1 with
  | ⟨l0, hl0⟩ =>
    have hl : L = l0 + 1 + 1 := hl0.trans (by lib_nat)
    have hL' : PrimeN (l0 + 1 + 1) := by rw [← hl]; exact hL
    match FTAChain.rem_spec (l0 + 1) (j + 1 + 1) with
    | ⟨q, 0, _, hv, _, _⟩ =>
      have hv' : (l0 + 1 + 1) * q = j + 1 + 1 := (hv.trans (by lib_nat)).symm
      match hp.2 (l0 + 1 + 1) q hv' with
      | Or.inl e => absurd (Nat.succ.inj e) (fun e' => Nat.noConfusion e')
      | Or.inr e =>
        have e2 : l0 + 1 + 1 = j + 1 + 1 := by
          rw [← hv', e]
          lib_nat
        absurd (hl.trans e2) hne
    | ⟨q, r + 1, k, hv, hk, _⟩ =>
      have hlt : r + 1 < l0 + 1 + 1 :=
        Nat.le.intro (show r + 1 + 1 + k = l0 + 1 + 1 from (by lib_nat : r + 1 + 1 + k = r + 1 + (k + 1)).trans hk)
      match CycSig.inv_mod l0 hL' (r + 1) (Nat.succ_le_succ (Nat.zero_le r)) hlt with
      | ⟨b, k2, hab⟩ => ⟨b, q * b + k2,
          calc (j + 1 + 1) * b = q * (l0 + 1 + 1) * b + (r + 1) * b := by rw [hv]; lib_nat
            _ = q * (l0 + 1 + 1) * b + (1 + (l0 + 1 + 1) * k2) := by rw [hab]
            _ = 1 + L * (q * b + k2) := by rw [hl]; lib_nat⟩

theorem nz_val (x : T) : nz x.1 = x := eqT _ _ fun i => cf_nz x.1 i

/-- the Bézout pair u = b (y − p (y − 1)), v = b y (y − 1). -/
def uS (j b : Nat) : T :=
  polyR.mul (cst (Int.ofNat b))
    (polyR.add Y (polyR.neg (polyR.mul (cst (Int.ofNat (j + 1 + 1))) (polyR.add Y (polyR.neg polyR.one)))))

def vS (b : Nat) : T := polyR.mul (cst (Int.ofNat b)) (polyR.mul Y (polyR.add Y (polyR.neg polyR.one)))

theorem bez_b (j b c : Nat) (hbt : (j + 1 + 1) * b = c) :
    polyR.add (polyR.mul (uS j b) (nz (CycloIrr.rep (j + 1 + 1))))
      (polyR.mul (vS b) (nz (derZ (CycloIrr.rep (j + 1 + 1))))) = cst (Int.ofNat c) := by
  rw [← hbt, (show Int.ofNat ((j + 1 + 1) * b) = Int.ofNat (j + 1 + 1) * Int.ofNat b from rfl), cst_mul, ← bez_p j]
  show polyR.add (polyR.mul (polyR.mul (cst (Int.ofNat b))
      (polyR.add Y (polyR.neg (polyR.mul (cst (Int.ofNat (j + 1 + 1))) (polyR.add Y (polyR.neg polyR.one))))))
      (nz (CycloIrr.rep (j + 1 + 1))))
    (polyR.mul (polyR.mul (cst (Int.ofNat b)) (polyR.mul Y (polyR.add Y (polyR.neg polyR.one))))
      (nz (derZ (CycloIrr.rep (j + 1 + 1))))) = _
  lib_ring

/-- **Φ_p is squarefree modulo every prime ℓ ≠ p**. -/
theorem sqf_cyc (j : Nat) (hp : PrimeN (j + 1 + 1)) (L : Nat) (hL : PrimeN L) (hne : L = j + 1 + 1 → False) :
    SqfreeMod L (CycloIrr.rep (j + 1 + 1)) :=
  match inv_p j hp L hL hne with
  | ⟨b, t, hbt⟩ =>
    have hN : nz (addZ (mulZ (uS j b).1 (CycloIrr.rep (j + 1 + 1))) (mulZ (vS b).1 (derZ (CycloIrr.rep (j + 1 + 1)))))
        = cst (Int.ofNat (1 + L * t)) := by
      rw [nz_add, nz_mul, nz_mul, nz_val, nz_val]
      exact bez_b j b (1 + L * t) hbt
    have hc : ∀ i, cf (addZ (mulZ (uS j b).1 (CycloIrr.rep (j + 1 + 1)))
        (mulZ (vS b).1 (derZ (CycloIrr.rep (j + 1 + 1))))) i = cf [Int.ofNat (1 + L * t)] i := fun i => by
      rw [← cf_nz _ i, hN]
      exact cf_nz _ i
    ⟨(uS j b).1, (vS b).1, fun i =>
      match i with
      | 0 => ⟨Int.ofNat t, by
          rw [hc 0]
          show Int.ofNat (1 + L * t) - 1 = Int.ofNat L * Int.ofNat t
          rw [(show Int.ofNat (1 + L * t) = 1 + Int.ofNat L * Int.ofNat t from rfl)]
          lib_int⟩
      | i + 1 => ⟨0, by
          rw [hc (i + 1)]
          show cf [] i - cf [] i = Int.ofNat L * 0
          rw [cf_nil]
          lib_int⟩⟩

end CycSqf

#print axioms CycSqf.cst_one
#print axioms CycSqf.cst_succ
#print axioms CycSqf.nz_cons
#print axioms CycSqf.pw_s
#print axioms CycSqf.der_aux
#print axioms CycSqf.drep
#print axioms CycSqf.key
#print axioms CycSqf.bez_p
#print axioms CycSqf.inv_p
#print axioms CycSqf.nz_val
#print axioms CycSqf.uS
#print axioms CycSqf.vS
#print axioms CycSqf.bez_b
#print axioms CycSqf.sqf_cyc
