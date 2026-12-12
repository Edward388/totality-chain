/-
  lib/ASym3Q.lean — T46 shared library (G2556, for agent1 (Sym³ of CM forms at inert primes)):
  for an inert prime q with aZ(q²) = −q (lib/AQSign, lib/AEuler):
    aZ_inert_V     aZ(q^m) = V_m(0, q)
    aJ3_inert_V    aJ₃(q^m) = V_m(0, q³)
    sym3_inert_local   (1 + q³X²)² inverts aJ₃(q^·) ⋆ q^· aZ(q^·)      (L(Sym³ f) = L(ψ³) L(ψ, s − 1) at q)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym3L
import lib.AJMult2
import lib.ALocal

namespace LibASym3Q
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibAJMult2 LibALocal LibInertA LibPiDvd

theorem aZ_inert_V (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) : ∀ m, aZ k e (pN q m) = V 0 (q : Int) m
  | 0 => aZ_one k e h1d hn
  | 1 => by
    show aZ k e (q * 1) = 0
    rw [Nat.mul_one]; exact aZ_inert k e q h1 hI
  | m + 2 => by
    rw [aZ_qrec k e h1d hp hn hpm hK q h1 hI hqd m, hneg, aZ_inert_V k e h1d hp hn hpm hK q h1 hI hqd hneg m]
    show _ = 0 * V 0 (q : Int) (m + 1) - (q : Int) * V 0 (q : Int) m
    generalize V 0 (q : Int) (m + 1) = A
    generalize V 0 (q : Int) m = B
    lib_int

theorem aJ3_inert_V (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) : ∀ m, (aJ k e 3 (pN q m)).1 = V 0 ((q : Int) * (q : Int) * (q : Int)) m
  | 0 => by rw [show pN q 0 = 1 from rfl, aJ_one' k e 3 h1d hn]; rfl
  | 1 => by
    show (aJ k e 3 (q * 1)).1 = 0
    rw [Nat.mul_one, aJ_inert k e 3 q h1 hI]
  | m + 2 => by
    have hS : aS k e (q * q) = (-(q : Int), 0) := by rw [a_rat k e hK (q * q)]; show (aZ k e (q * q), (0 : Int)) = _; rw [hneg]
    have hr := LibAJRec.aJ_rat k e 3 hK (pN q m)
    rw [show pN q (m + 2) = q * q * pN q m by show q * (q * pN q m) = _; lib_nat,
      aJ_qqn k e 3 h1d hp hn hpm hK q h1 hI hqd (pN q m), hS, pw_real]
    show _ = 0 * V 0 ((q : Int) * (q : Int) * (q : Int)) (m + 1) - (q : Int) * (q : Int) * (q : Int) * V 0 ((q : Int) * (q : Int) * (q : Int)) m
    rw [← aJ3_inert_V k e h1d hp hn hpm hK q h1 hI hqd hneg m]
    generalize aJ k e 3 (pN q m) = w at hr ⊢
    obtain ⟨b1, b2⟩ := w
    have hb2 : b2 = 0 := hr
    rw [hb2]
    show mulA _ (powZ (-(q : Int)) 3) 0 b1 0 = 0 * V 0 _ (m + 1) - (q : Int) * (q : Int) * (q : Int) * (b1, (0 : Int)).1
    unfold mulA
    show (-(q : Int)) * ((-(q : Int)) * ((-(q : Int)) * 1)) * b1 - ((k + 2 : Nat) : Int) * 0 * 0 = _
    generalize V 0 ((q : Int) * (q : Int) * (q : Int)) (m + 1) = A
    show (-(q : Int)) * ((-(q : Int)) * ((-(q : Int)) * 1)) * b1 - ((k + 2 : Nat) : Int) * 0 * 0 = 0 * A - (q : Int) * (q : Int) * (q : Int) * b1
    generalize ((k + 2 : Nat) : Int) = K
    generalize (q : Int) = Q
    lib_int

/-- **Sym³ of a CM form at an inert prime.** -/
theorem sym3_inert_local (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (n : Nat) :
    cv intR (fun i => cv intR (poly2 0 ((q : Int) * (q : Int) * (q : Int))) (poly2 0 ((q : Int) * (q : Int) * (q : Int))) i)
      (fun i => cv intR (fun m => (aJ k e 3 (pN q m)).1) (fun m => powZ (q : Int) m * aZ k e (pN q m)) i) n
      = dl intR 1 n := by
  apply inv_prod
  · intro j
    rw [cv_ext intR j _ _ _ (V 0 ((q : Int) * (q : Int) * (q : Int))) (fun _ => rfl)
      (aJ3_inert_V k e h1d hp hn hpm hK q h1 hI hqd hneg)]
    exact inv_V _ _ j
  · intro j
    rw [cv_ext intR j _ _ (fun m => powZ (q : Int) m * aZ k e (pN q m)) (V 0 ((q : Int) * (q : Int) * (q : Int)))
      (fun _ => rfl) (fun m => by
        show powZ (q : Int) m * aZ k e (pN q m) = _
        rw [aZ_inert_V k e h1d hp hn hpm hK q h1 hI hqd hneg m, (v_scale (q : Int) 0 (q : Int) m).1]
        rw [show (q : Int) * 0 = 0 by lib_int])]
    exact inv_V _ _ j

end LibASym3Q

#print axioms LibASym3Q.aZ_inert_V
#print axioms LibASym3Q.aJ3_inert_V
#print axioms LibASym3Q.sym3_inert_local
