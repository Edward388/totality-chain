/-
  lang/MonicCof — a monic cofactor for an approximate factorization (LGL P2d-0, T4, Tr23f-3g, K6d-3: the recursion
  of the ℓ-adic factorization needs both factors monic of the right degrees). Over ℤ, if
      h = G1 G2 + M e     (G1 = g1 ++ [1] monic, M = j + 2)
  and h = q G1 + ρ is the division of h by G1 (lang/MonicDiv, ρ of length g1.length), then ρ ≡ 0 modulo M, so
      h = q G1 + M e′                                                                             (monic_cof)
  Modulo M: (Ḡ2 − q̄) Ḡ1 = ρ̄ vanishes in degrees ≥ deg G1, so it vanishes (lang/MonicUniq, no field needed), and
  ρ = M ρ′ (IntRed.red_list).
    red_ext_int, monic_cof
  Lean 4 core plus lang/LiftFac, lang/MonicUniq, lang/MonicTest, lang/MonicDiv; proofs by hand (lib_ring), no axioms.
-/
import lang.LiftFac
import lang.MonicUniq
import lang.MonicTest
import lang.MonicDiv
import lang.OneHotIdx
import lang.FixFp
import lib.RingTac

namespace MonicCof

open DetChain LibRing
open LibInt (intR)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (addR negR scal mulR coef_add coef_scal add_congr)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open HenselDeg (mk_add mk_mul ext_of_mk)

/-- reduction modulo j + 2 of a polynomial identity h = X + M e. -/
theorem red_ext_int (j : Nat) (h X e : List Int)
    (hh : Ext intR h (addR intR X (scal intR (Int.ofNat (j + 1 + 1)) e))) :
    Ext (ZMod.ring (j + 1)) (h.map (IntRed.rho (j + 1)).f) (X.map (IntRed.rho (j + 1)).f) := fun i => by
  rw [FactorRoot.coef_mapH intR _ (IntRed.rho (j + 1)) h i, FactorRoot.coef_mapH intR _ (IntRed.rho (j + 1)) X i,
    hh i, coef_add intR, coef_scal intR, (IntRed.rho (j + 1)).add]
  have hz : (IntRed.rho (j + 1)).f (intR.mul (Int.ofNat (j + 1 + 1)) (coef intR e i)) = (ZMod.ring (j + 1)).zero :=
    IntRed.red_mul (j + 1) (coef intR e i)
  rw [hz]
  exact DetChain.add_zero' (ZMod.ring (j + 1)) _

/-- **the monic cofactor.** -/
theorem monic_cof (j : Nat) (g1 G2 e h : List Int)
    (hh : Ext intR h (addR intR (mulR intR (g1 ++ [intR.one]) G2) (scal intR (Int.ofNat (j + 1 + 1)) e))) :
    Exists fun e' : List Int => Ext intR h (addR intR (mulR intR (MonicDiv.divM intR g1 h).1 (g1 ++ [intR.one]))
      (scal intR (Int.ofNat (j + 1 + 1)) e')) := by
  have hG1 : (g1 ++ [intR.one]).map (IntRed.rho (j + 1)).f = g1.map (IntRed.rho (j + 1)).f ++ [(ZMod.ring (j + 1)).one] := by
    rw [OneHotIdx.map_app, (IntRed.rho (j + 1)).one]
  -- h̄ = Ḡ1 Ḡ2
  have e1 : Ext (ZMod.ring (j + 1)) (h.map (IntRed.rho (j + 1)).f)
      (mulR (ZMod.ring (j + 1)) (g1.map (IntRed.rho (j + 1)).f ++ [(ZMod.ring (j + 1)).one]) (G2.map (IntRed.rho (j + 1)).f)) :=
    ext_trans _ _ _ _ (red_ext_int j h _ e hh) (fun i => by
      have m := FactorRoot.map_mulR intR _ (IntRed.rho (j + 1)) G2 (g1 ++ [intR.one]) i
      rw [hG1] at m
      exact m)
  -- h̄ = q̄ Ḡ1 + ρ̄
  have hd := MonicDiv.divM_ext intR g1 h
  have e2 : Ext (ZMod.ring (j + 1)) (h.map (IntRed.rho (j + 1)).f)
      (addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) ((MonicDiv.divM intR g1 h).1.map (IntRed.rho (j + 1)).f)
        (g1.map (IntRed.rho (j + 1)).f ++ [(ZMod.ring (j + 1)).one])) ((MonicDiv.divM intR g1 h).2.map (IntRed.rho (j + 1)).f)) :=
    fun i => by
      rw [FactorRoot.coef_mapH intR _ (IntRed.rho (j + 1)) h i, hd i, coef_add intR, (IntRed.rho (j + 1)).add,
        coef_add (ZMod.ring (j + 1)),
        ← FactorRoot.coef_mapH intR _ (IntRed.rho (j + 1)) _ i, ← FactorRoot.coef_mapH intR _ (IntRed.rho (j + 1)) _ i,
        FactorRoot.map_mulR intR _ (IntRed.rho (j + 1)) (g1 ++ [intR.one]) _ i, hG1]
  -- in polRing over ℤ/M
  have m1 := mk_eq (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) _ _ e1
  have m2 := mk_eq (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) _ _ e2
  rw [mk_mul] at m1
  rw [mk_add, mk_mul] at m2
  have key : mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))
      (mulR (ZMod.ring (j + 1)) ((polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).add
        (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (G2.map (IntRed.rho (j + 1)).f))
        ((polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).neg
          (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((MonicDiv.divM intR g1 h).1.map (IntRed.rho (j + 1)).f)))).1
        (g1.map (IntRed.rho (j + 1)).f ++ [(ZMod.ring (j + 1)).one]))
      = mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((MonicDiv.divM intR g1 h).2.map (IntRed.rho (j + 1)).f) := by
    rw [mk_mul, mk_val]
    have m3 : mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((MonicDiv.divM intR g1 h).2.map (IntRed.rho (j + 1)).f)
        = (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).add
          (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h.map (IntRed.rho (j + 1)).f))
          ((polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).neg
            ((polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).mul
              (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((MonicDiv.divM intR g1 h).1.map (IntRed.rho (j + 1)).f))
              (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))
                (g1.map (IntRed.rho (j + 1)).f ++ [(ZMod.ring (j + 1)).one])))) := by
      rw [m2]
      lib_ring
    rw [m3, m1]
    lib_ring
  have hext := ext_of_mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) _ _ key
  have hlen : ((MonicDiv.divM intR g1 h).2.map (IntRed.rho (j + 1)).f).length = (g1.map (IntRed.rho (j + 1)).f).length :=
    (FixFp.len_map _ _).trans ((MonicDiv.divM_len intR g1 h).trans (FixFp.len_map _ g1).symm)
  have hall := MonicUniq.monic_mul_zero (ZMod.ring (j + 1)) (g1.map (IntRed.rho (j + 1)).f) _
    (fun i hi => (hext i).trans (MonicTest.coef_ge (ZMod.ring (j + 1))
      ((MonicDiv.divM intR g1 h).2.map (IntRed.rho (j + 1)).f) i (Nat.le_trans (Nat.le_of_eq hlen) hi)))
  have hz : ∀ i, castZ (ZMod.ring (j + 1)) (coef intR (MonicDiv.divM intR g1 h).2 i) = (ZMod.ring (j + 1)).zero :=
    fun i => (FactorRoot.coef_mapH intR _ (IntRed.rho (j + 1)) _ i).symm.trans ((hext i).symm.trans (hall i))
  obtain ⟨ρ', hρ⟩ := IntRed.red_list (j + 1) _ hz
  exact ⟨ρ', ext_trans _ _ _ _ hd (add_congr intR _ _ _ _ (fun _ => rfl) hρ)⟩

end MonicCof

#print axioms MonicCof.red_ext_int
#print axioms MonicCof.monic_cof
