/-
  lang/IntBez — the integer Bézout identity of a separable integer polynomial and its derivative (LGL P2d-0, T4,
  Tr23f-3d, K2). If h ∈ ℤ[x] is separable over ℚ (A h + u h′ = 1 with rational lists A, u), clearing denominators
  gives integer lists A′, B′ and d > 0 with
      A′ h + B′ h′ = d     coefficientwise over ℤ.                                              (int_bez)
    den_mul       d_q · q = n_q for a reduced fraction q = n_q / d_q
    clearL        every rational list times some d > 0 is integral
    clear2        one d for two lists
    int_bez
  Lean 4 core plus lang/KronDivZ, lang/SepUnit, lang/DerProd; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.KronDivZ
import lang.DerProd

namespace IntBez

open DetChain
open LibInt (intR)
open LibRat (Q ratR normQ)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open HenselDeg (mk_add mk_mul mk_scal ext_of_mk)
open HenselPoly (derivP)
open KronCast (castQ castQ_mul castQ_inj)
open KronDivZ (castH)
open RatFieldT (ratFT)

/-- **d_q · q = n_q.** -/
theorem den_mul (q : Q) : ratR.mul (castQ (Int.ofNat q.den)) q = castQ q.num := by
  show LibRat.mulQ (normQ (Int.ofNat q.den) 1 (Nat.succ_pos 0)) q = normQ q.num 1 (Nat.succ_pos 0)
  have e3 : Int.ofNat q.den * q.num * Int.ofNat 1 = q.num * Int.ofNat (1 * q.den) := by
    rw [show (1 : Nat) * q.den = q.den from Nat.one_mul q.den]
    show Int.ofNat q.den * q.num * 1 = q.num * Int.ofNat q.den
    lib_int
  calc LibRat.mulQ (normQ (Int.ofNat q.den) 1 (Nat.succ_pos 0)) q
      = LibRat.mulQ (normQ (Int.ofNat q.den) 1 (Nat.succ_pos 0)) (normQ q.num q.den q.den_pos) :=
        congrArg _ (LibRat.self_norm q)
    _ = normQ (Int.ofNat q.den * q.num) (1 * q.den) (LibRat.mul_pos' (Nat.succ_pos 0) q.den_pos) :=
        LibRat.mul_nn _ _ _ _ _ _
    _ = normQ q.num 1 (Nat.succ_pos 0) := (LibRat.normQ_eq_iff _ _ _ _ _ _).mpr e3

theorem coef_mapc (c : Int) : ∀ (g : List Int) (i : Nat),
    coef intR (g.map (fun z => c * z)) i = c * coef intR g i
  | [], _ => by
    show (0 : Int) = c * 0
    lib_int
  | _ :: _, 0 => rfl
  | _ :: g, i + 1 => coef_mapc c g i

/-- **clearing denominators**: some d > 0 makes d · qs integral. -/
theorem clearL : ∀ qs : List Q, Exists fun d : Nat => 0 < d ∧ Exists fun g : List Int =>
    ∀ i, coef ratR (scal ratR (castQ (Int.ofNat d)) qs) i = castQ (coef intR g i)
  | [] => ⟨1, Nat.succ_pos 0, [], fun i => by
      show coef ratR [] i = castQ 0
      cases i <;> rfl⟩
  | q :: qs => by
    obtain ⟨d, hd, g, hg⟩ := clearL qs
    refine ⟨q.den * d, LibRat.mul_pos' q.den_pos hd, Int.ofNat d * q.num :: g.map (fun z => Int.ofNat q.den * z), ?_⟩
    have hc : castQ (Int.ofNat (q.den * d)) = ratR.mul (castQ (Int.ofNat d)) (castQ (Int.ofNat q.den)) := by
      rw [← castQ_mul]
      exact congrArg castQ (show Int.ofNat (q.den * d) = Int.ofNat d * Int.ofNat q.den by
        rw [LibRat.ofNat_mul_split]; lib_int)
    intro i
    cases i with
    | zero =>
      show ratR.mul (castQ (Int.ofNat (q.den * d))) q = castQ (Int.ofNat d * q.num)
      rw [hc, ratR.mul_assoc, den_mul, castQ_mul]
    | succ i =>
      show coef ratR (scal ratR (castQ (Int.ofNat (q.den * d))) qs) i
        = castQ (coef intR (g.map (fun z => Int.ofNat q.den * z)) i)
      rw [coef_scal, hc, coef_mapc, castQ_mul, ← hg i, coef_scal]
      lib_ring

/-- one d for two lists. -/
theorem clear2 (A u : List Q) : Exists fun d : Nat => 0 < d ∧ Exists fun gA : List Int => Exists fun gu : List Int =>
    (∀ i, coef ratR (scal ratR (castQ (Int.ofNat d)) A) i = castQ (coef intR gA i)) ∧
    (∀ i, coef ratR (scal ratR (castQ (Int.ofNat d)) u) i = castQ (coef intR gu i)) := by
  obtain ⟨dA, hdA, gA, hA⟩ := clearL A
  obtain ⟨du, hdu, gu, hu⟩ := clearL u
  have hc : castQ (Int.ofNat (dA * du)) = ratR.mul (castQ (Int.ofNat dA)) (castQ (Int.ofNat du)) := by
    rw [← castQ_mul, LibRat.ofNat_mul_split]
  refine ⟨dA * du, LibRat.mul_pos' hdA hdu, gA.map (fun z => Int.ofNat du * z), gu.map (fun z => Int.ofNat dA * z),
    fun i => ?_, fun i => ?_⟩
  · rw [coef_scal, hc, coef_mapc, castQ_mul, ← hA i, coef_scal]
    lib_ring
  · rw [coef_scal, hc, coef_mapc, castQ_mul, ← hu i, coef_scal]
    lib_ring

theorem mk_cast (g : List Int) (c : Q) (A : List Q) (h : ∀ i, coef ratR (scal ratR c A) i = castQ (coef intR g i)) :
    mk ratR ratFT.Z (g.map castH.f) = (polRing ratR ratFT.Z).mul (mk ratR ratFT.Z [c]) (mk ratR ratFT.Z A) := by
  rw [← mk_scal]
  exact mk_eq ratR ratFT.Z _ _ (fun i => (FactorRoot.coef_mapH intR ratR castH g i).trans (h i).symm)

/-- **the integer Bézout identity**: A′ h + B′ h′ = d with d > 0. -/
theorem int_bez (h : List Int) (A u : List Q)
    (hs : Ext ratR (addR ratR (mulR ratR A (h.map castH.f)) (mulR ratR u (derivP ratR (h.map castH.f)))) [ratR.one]) :
    Exists fun A' : List Int => Exists fun B' : List Int => Exists fun d : Nat => 0 < d ∧
      Ext intR (addR intR (mulR intR A' h) (mulR intR B' (derivP intR h))) [Int.ofNat d] := by
  obtain ⟨d, hd, gA, gu, hA, hu⟩ := clear2 A u
  refine ⟨gA, gu, d, hd, ?_⟩
  have key : mk ratR ratFT.Z ((addR intR (mulR intR gA h) (mulR intR gu (derivP intR h))).map castH.f)
      = mk ratR ratFT.Z [castQ (Int.ofNat d)] := by
    rw [mk_eq ratR ratFT.Z _ _ (FactorRoot.map_addR intR ratR castH _ _), mk_add,
      mk_eq ratR ratFT.Z _ _ (FactorRoot.map_mulR intR ratR castH h gA),
      mk_eq ratR ratFT.Z _ _ (FactorRoot.map_mulR intR ratR castH (derivP intR h) gu), mk_mul, mk_mul,
      ← SepUnit.derivP_map intR ratR castH h, mk_cast gA _ A hA, mk_cast gu _ u hu]
    have e := mk_eq ratR ratFT.Z _ _ hs
    rw [mk_add, mk_mul, mk_mul] at e
    have e1 : mk ratR ratFT.Z [ratR.one] = (polRing ratR ratFT.Z).one := rfl
    rw [e1] at e
    have e2 : (polRing ratR ratFT.Z).mul (mk ratR ratFT.Z [castQ (Int.ofNat d)])
        ((polRing ratR ratFT.Z).add ((polRing ratR ratFT.Z).mul (mk ratR ratFT.Z A) (mk ratR ratFT.Z (h.map castH.f)))
          ((polRing ratR ratFT.Z).mul (mk ratR ratFT.Z u) (mk ratR ratFT.Z (derivP ratR (h.map castH.f)))))
        = (polRing ratR ratFT.Z).mul (mk ratR ratFT.Z [castQ (Int.ofNat d)]) (polRing ratR ratFT.Z).one := by
      rw [e]
    refine Eq.trans ?_ (e2.trans (by lib_ring))
    lib_ring
  have ex := ext_of_mk ratR ratFT.Z _ _ key
  intro i
  apply castQ_inj
  exact ((FactorRoot.coef_mapH intR ratR castH _ i).symm.trans (ex i)).trans
    (FactorRoot.coef_mapH intR ratR castH [Int.ofNat d] i)

end IntBez

#print axioms IntBez.den_mul
#print axioms IntBez.coef_mapc
#print axioms IntBez.clearL
#print axioms IntBez.clear2
#print axioms IntBez.mk_cast
#print axioms IntBez.int_bez
