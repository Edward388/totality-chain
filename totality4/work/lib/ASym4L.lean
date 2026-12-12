/-
  lib/ASym4L.lean — T46 shared library (G2560–G2561, for agent1 (Sym⁴ of CM forms: L(Sym⁴ f) = L(ψ⁴) L(ψ², s − 1) L(χ_d², s − 2), local)):
    sym4_split    split p:  (1 − W₄X + p⁴X²)(1 − pW₂X + p⁴X²)(1 − p²X) inverts aJ₄(p^·) ⋆ p^·aJ₂(p^·) ⋆ p^{2·}
    sym4_inert    inert q:  (1 − q⁴X²)(1 − q⁴X²)(1 − q²X) inverts aJ₄(q^·) ⋆ q^·aJ₂(q^·) ⋆ q^{2·}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym2L

namespace LibASym4L
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibASym2L LibInertA

/-- **Sym⁴ at a split prime.** -/
theorem sym4_split (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (n : Nat) :
    cv intR (fun i => cv intR (fun i => cv intR (poly2 (lucas (2 * x + y) (p : Int) 4) (powI (p : Int) 4))
          (poly2 ((p : Int) * lucas (2 * x + y) (p : Int) 2) ((p : Int) * (p : Int) * powI (p : Int) 2)) i)
        (poly2 ((p : Int) * (p : Int)) 0) i)
      (fun i => cv intR (fun i => cv intR (fun m => (aJ k e 4 (pN p m)).1) (fun m => powZ (p : Int) m * (aJ k e 2 (pN p m)).1) i)
        (fun m => powZ ((p : Int) * (p : Int)) m) i) n = dl intR 1 n := by
  apply inv_prod
  · apply inv_prod
    · intro j
      rw [cv_ext intR j _ _ (fun m => (aJ k e 4 (pN p m)).1) (V (lucas (2 * x + y) (p : Int) 4) (powI (p : Int) 4))
        (fun _ => rfl) (fun m => by rw [aJ_pow k e 4 h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m])]
      exact inv_V _ _ j
    · intro j
      rw [cv_ext intR j _ _ (fun m => powZ (p : Int) m * (aJ k e 2 (pN p m)).1)
        (V ((p : Int) * lucas (2 * x + y) (p : Int) 2) ((p : Int) * (p : Int) * powI (p : Int) 2)) (fun _ => rfl) (fun m => by
          show powZ (p : Int) m * (aJ k e 2 (pN p m)).1 = _
          rw [aJ_pow k e 2 h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m]
          exact (v_scale (p : Int) _ _ m).1)]
      exact inv_V _ _ j
  · intro j
    rw [cv_ext intR j _ _ (fun m => powZ ((p : Int) * (p : Int)) m) (V ((p : Int) * (p : Int)) 0) (fun _ => rfl)
      (fun m => (geo_V _ m).1)]
    exact inv_V _ _ j

/-- **Sym⁴ at an inert prime.** -/
theorem sym4_inert (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (n : Nat) :
    cv intR (fun i => cv intR (fun i => cv intR (poly2 0 (-powZ (-(q : Int)) 4))
          (poly2 ((q : Int) * 0) ((q : Int) * (q : Int) * -powZ (-(q : Int)) 2)) i)
        (poly2 ((q : Int) * (q : Int)) 0) i)
      (fun i => cv intR (fun i => cv intR (fun m => (aJ k e 4 (pN q m)).1) (fun m => powZ (q : Int) m * (aJ k e 2 (pN q m)).1) i)
        (fun m => powZ ((q : Int) * (q : Int)) m) i) n = dl intR 1 n := by
  apply inv_prod
  · apply inv_prod
    · intro j
      rw [cv_ext intR j _ _ _ (V 0 (-powZ (-(q : Int)) 4)) (fun _ => rfl) (aJ_inert_Vj k e 4 h1d hp hn hpm hK q h1 hI hqd hneg)]
      exact inv_V _ _ j
    · intro j
      rw [cv_ext intR j _ _ (fun m => powZ (q : Int) m * (aJ k e 2 (pN q m)).1)
        (V ((q : Int) * 0) ((q : Int) * (q : Int) * -powZ (-(q : Int)) 2)) (fun _ => rfl) (fun m => by
          show powZ (q : Int) m * (aJ k e 2 (pN q m)).1 = _
          rw [aJ_inert_Vj k e 2 h1d hp hn hpm hK q h1 hI hqd hneg m]
          exact (v_scale (q : Int) _ _ m).1)]
      exact inv_V _ _ j
  · intro j
    rw [cv_ext intR j _ _ (fun m => powZ ((q : Int) * (q : Int)) m) (V ((q : Int) * (q : Int)) 0) (fun _ => rfl)
      (fun m => (geo_V _ m).1)]
    exact inv_V _ _ j

theorem sym4_inert_poly (q : Int) : -powZ (-q) 4 = -(q * q * q * q) ∧ q * 0 = 0 ∧
    q * q * -powZ (-q) 2 = -(q * q * q * q) := by
  refine ⟨?_, by lib_int, ?_⟩
  · show -((-q) * ((-q) * ((-q) * ((-q) * 1)))) = _; lib_int
  · show q * q * -((-q) * ((-q) * 1)) = _; lib_int

end LibASym4L

#print axioms LibASym4L.sym4_split
#print axioms LibASym4L.sym4_inert
#print axioms LibASym4L.sym4_inert_poly
