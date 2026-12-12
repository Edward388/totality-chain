/-
  lib/ASym2L.lean — T46 shared library (G2557, for agent1 (Sym² of CM forms: L(Sym² f) = L(ψ²) L(χ_d, s − 1), local)):
    geo_V          c^m = V_m(c, 0)
    aJ_inert_Vj    q inert, aZ(q²) = −q:  aJ_j(q^m) = V_m(0, −(−q)^j)
    sym2_split     split p:  (1 − W₂X + p²X²)(1 − pX) inverts aJ₂(p^·) ⋆ p^·
    sym2_inert     inert q:  (1 − q²X²)(1 + qX) inverts aJ₂(q^·) ⋆ (−q)^·
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym3Q

namespace LibASym2L
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibAJMult2 LibALocal LibInertA LibPiDvd

theorem geo_V (c : Int) : ∀ m, powZ c m = V c 0 m ∧ powZ c (m + 1) = V c 0 (m + 1)
  | 0 => ⟨rfl, by show c * 1 = c; lib_int⟩
  | m + 1 => by
    obtain ⟨h0, h1⟩ := geo_V c m
    refine ⟨h1, ?_⟩
    show c * powZ c (m + 1) = c * V c 0 (m + 1) - 0 * V c 0 m
    rw [h1]
    generalize V c 0 (m + 1) = A
    generalize V c 0 m = B
    lib_int

theorem aJ_inert_Vj (k e j : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) : ∀ m, (aJ k e j (pN q m)).1 = V 0 (-powZ (-(q : Int)) j) m
  | 0 => by rw [show pN q 0 = 1 from rfl, aJ_one' k e j h1d hn]; rfl
  | 1 => by
    show (aJ k e j (q * 1)).1 = 0
    rw [Nat.mul_one, aJ_inert k e j q h1 hI]
  | m + 2 => by
    have hS : aS k e (q * q) = (-(q : Int), 0) := by rw [a_rat k e hK (q * q)]; show (aZ k e (q * q), (0 : Int)) = _; rw [hneg]
    have hr := LibAJRec.aJ_rat k e j hK (pN q m)
    rw [show pN q (m + 2) = q * q * pN q m by show q * (q * pN q m) = _; lib_nat,
      aJ_qqn k e j h1d hp hn hpm hK q h1 hI hqd (pN q m), hS, pw_real]
    show _ = 0 * V 0 (-powZ (-(q : Int)) j) (m + 1) - -powZ (-(q : Int)) j * V 0 (-powZ (-(q : Int)) j) m
    rw [← aJ_inert_Vj k e j h1d hp hn hpm hK q h1 hI hqd hneg m]
    generalize aJ k e j (pN q m) = w at hr ⊢
    obtain ⟨b1, b2⟩ := w
    have hb2 : b2 = 0 := hr
    rw [hb2]
    generalize V 0 (-powZ (-(q : Int)) j) (m + 1) = A
    show powZ (-(q : Int)) j * b1 - ((k + 2 : Nat) : Int) * (0 * 0) = 0 * A - -powZ (-(q : Int)) j * b1
    generalize ((k + 2 : Nat) : Int) = K
    generalize powZ (-(q : Int)) j = P
    lib_int

/-- **Sym² at a split prime.** -/
theorem sym2_split (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (n : Nat) :
    cv intR (fun i => cv intR (poly2 (lucas (2 * x + y) (p : Int) 2) (powI (p : Int) 2)) (poly2 (p : Int) 0) i)
      (fun i => cv intR (fun m => (aJ k e 2 (pN p m)).1) (fun m => powZ (p : Int) m) i) n = dl intR 1 n := by
  apply inv_prod
  · intro j
    rw [cv_ext intR j _ _ (fun m => (aJ k e 2 (pN p m)).1) (V (lucas (2 * x + y) (p : Int) 2) (powI (p : Int) 2))
      (fun _ => rfl) (fun m => by rw [aJ_pow k e 2 h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m])]
    exact inv_V _ _ j
  · intro j
    rw [cv_ext intR j _ _ (fun m => powZ (p : Int) m) (V (p : Int) 0) (fun _ => rfl) (fun m => (geo_V _ m).1)]
    exact inv_V _ _ j

/-- **Sym² at an inert prime.** -/
theorem sym2_inert (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (n : Nat) :
    cv intR (fun i => cv intR (poly2 0 (-((q : Int) * (q : Int)))) (poly2 (-(q : Int)) 0) i)
      (fun i => cv intR (fun m => (aJ k e 2 (pN q m)).1) (fun m => powZ (-(q : Int)) m) i) n = dl intR 1 n := by
  apply inv_prod
  · intro j
    rw [cv_ext intR j _ _ _ (V 0 (-powZ (-(q : Int)) 2)) (fun _ => rfl) (aJ_inert_Vj k e 2 h1d hp hn hpm hK q h1 hI hqd hneg)]
    have e2 : -powZ (-(q : Int)) 2 = -((q : Int) * (q : Int)) := by
      show -((-(q : Int)) * ((-(q : Int)) * 1)) = _
      generalize (q : Int) = Q
      lib_int
    rw [e2]
    exact inv_V _ _ j
  · intro j
    rw [cv_ext intR j _ _ (fun m => powZ (-(q : Int)) m) (V (-(q : Int)) 0) (fun _ => rfl) (fun m => (geo_V _ m).1)]
    exact inv_V _ _ j

end LibASym2L

#print axioms LibASym2L.geo_V
#print axioms LibASym2L.aJ_inert_Vj
#print axioms LibASym2L.sym2_split
#print axioms LibASym2L.sym2_inert
