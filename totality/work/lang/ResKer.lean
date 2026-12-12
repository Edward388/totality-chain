/-
  lang/ResKer — the reduction ℤ[y] → F = 𝔽_ℓ[y]/(H̄) as a ResLiftE.RedMap with kernel (ℓ, H) (TowerExists step T1).
  Data: ℓ = m + 2, a field structure Fd on 𝔽_ℓ (e.g. ZpField.zpField), the integer monic H = Hl ++ [1] and
  h̄ = Hl mod ℓ, so that F = PolQuot.qRing over 𝔽_ℓ with modulus h̄ ++ [1].
      φ x = class of (x mod ℓ),     σ q = the integer lift of the reduced representative,
      φ x = 0  ⇒  x = ℓ Q + H Q̃      (Q̃ the lifted quotient of x mod ℓ by H̄; Q from FpPoly.cong_of_mk).
  Hence (ResLiftE.lift_bezout_ex) a Bezout relation over F[x] lifts to A G1 + B G2 = 1 + ℓ D + H T over ℤ[y][x],
  the level-0 Bezout relation of HenselDegSeq.
    pm_app, pm_lift, mkpm_nz, mkpm_add, mkpm_mul, mkpm_neg      reduction of integer polynomials
    rφ, rφ_add, rφ_mul, rφ_neg, rφ_zero, rφ_one, rσ, rφ_sec       the map and its laws
    alg_ker, rφ_ker          the kernel (ℓ, H)
    redMap                   the RedMap ℤ[y] → F
    bezout_lift              the lifted Bezout relation
  Lean 4 core plus lang/RedZl and lang/ResLiftE; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.RedZl
import lang.ResLiftE

namespace ResKer

open NumField ZPDeg ZPDeg2 ZPRing PDiv RedZl
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR negR mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open HenselDeg (mk_add mk_mul ext_of_mk)
open ResEuclid (FieldT)
open PolQuot (Cg cg_symm cg_add cg_mul cg_neg Gm red red_spec red_short red_cg qred qred_eq QT qRing)

/-- x = c Q + A B from e = x − A B and e = 0 + Q c. -/
theorem alg_ker {S : Type} (P : DetChain.CRing S) (x e A B Q c : S) (he : e = P.add x (P.neg (P.mul A B)))
    (hq : e = P.add P.zero (P.mul Q c)) : x = P.add (P.mul c Q) (P.mul A B) := by
  calc x = P.add (P.add x (P.neg (P.mul A B))) (P.mul A B) := by lib_ring
    _ = P.add (P.add P.zero (P.mul Q c)) (P.mul A B) := by rw [← he, hq]
    _ = _ := by lib_ring

/-- X = Q G + r with r = 0 gives X − G Q = 0. -/
theorem alg_red {S : Type} (P : DetChain.CRing S) (X Q G r : S) (h : X = P.add (P.mul Q G) r) (h0 : r = P.zero) :
    P.add X (P.neg (P.mul G Q)) = P.zero := by
  subst h h0
  lib_ring

variable (m : Nat) (Fd : FieldT (ZMod.ring (m + 1))) (Hl : ZP)

theorem pm_app (c : Int) : ∀ l : ZP, pm m (l ++ [c]) = pm m l ++ [φc m c]
  | [] => rfl
  | a :: l => congrArg (List.cons (φc m a)) (pm_app c l)

/-- reducing the integer lift gives back the list. -/
theorem pm_lift : ∀ l : List (ZMod.Zp (m + 1)), pm m (l.map fun z => Int.ofNat z.val) = l
  | [] => rfl
  | z :: l => by
    show φc m (Int.ofNat z.val) :: pm m (l.map fun z => Int.ofNat z.val) = z :: l
    rw [φc_sec, pm_lift l]

theorem mkpm_nz (l : ZP) : mk (ZMod.ring (m + 1)) Fd.Z (pm m (trimZ l)) = mk (ZMod.ring (m + 1)) Fd.Z (pm m l) :=
  mk_eq _ _ _ _ fun i => by rw [coef_pm, coef_pm, cf_trim]

theorem mkpm_add (x y : T) : mk (ZMod.ring (m + 1)) Fd.Z (pm m (polyR.add x y).1)
    = (polRing (ZMod.ring (m + 1)) Fd.Z).add (mk (ZMod.ring (m + 1)) Fd.Z (pm m x.1)) (mk (ZMod.ring (m + 1)) Fd.Z (pm m y.1)) := by
  show mk (ZMod.ring (m + 1)) Fd.Z (pm m (trimZ (addZ x.1 y.1))) = _
  rw [mkpm_nz, ← mk_add]
  exact mk_eq _ _ _ _ (pm_add m x.1 y.1)

theorem mkpm_mul (x y : T) : mk (ZMod.ring (m + 1)) Fd.Z (pm m (polyR.mul x y).1)
    = (polRing (ZMod.ring (m + 1)) Fd.Z).mul (mk (ZMod.ring (m + 1)) Fd.Z (pm m x.1)) (mk (ZMod.ring (m + 1)) Fd.Z (pm m y.1)) := by
  show mk (ZMod.ring (m + 1)) Fd.Z (pm m (trimZ (mulZ x.1 y.1))) = _
  rw [mkpm_nz, ← mk_mul]
  exact mk_eq _ _ _ _ (pm_mul m y.1 x.1)

theorem mkpm_neg (x : T) : mk (ZMod.ring (m + 1)) Fd.Z (pm m (polyR.neg x).1)
    = (polRing (ZMod.ring (m + 1)) Fd.Z).neg (mk (ZMod.ring (m + 1)) Fd.Z (pm m x.1)) := by
  show mk (ZMod.ring (m + 1)) Fd.Z (pm m (trimZ (negZ x.1))) = _
  rw [mkpm_nz, ← ResLift.mk_neg]
  exact mk_eq _ _ _ _ (pm_neg m x.1)

/-- the reduction ℤ[y] → F. -/
def rφ (x : T) : QT (ZMod.ring (m + 1)) Fd (pm m Hl) :=
  qred (ZMod.ring (m + 1)) Fd (pm m Hl) (mk (ZMod.ring (m + 1)) Fd.Z (pm m x.1))

theorem rφ_add (x y : T) : rφ m Fd Hl (polyR.add x y) = (qRing (ZMod.ring (m + 1)) Fd (pm m Hl)).add (rφ m Fd Hl x) (rφ m Fd Hl y) := by
  show qred _ Fd (pm m Hl) (mk _ Fd.Z (pm m (polyR.add x y).1)) = _
  rw [mkpm_add]
  exact qred_eq _ Fd _ _ _ (cg_add _ _ _ _ _ _ (cg_symm _ _ _ _ (red_cg _ Fd _ _)) (cg_symm _ _ _ _ (red_cg _ Fd _ _)))

theorem rφ_mul (x y : T) : rφ m Fd Hl (polyR.mul x y) = (qRing (ZMod.ring (m + 1)) Fd (pm m Hl)).mul (rφ m Fd Hl x) (rφ m Fd Hl y) := by
  show qred _ Fd (pm m Hl) (mk _ Fd.Z (pm m (polyR.mul x y).1)) = _
  rw [mkpm_mul]
  exact qred_eq _ Fd _ _ _ (cg_mul _ _ _ _ _ _ (cg_symm _ _ _ _ (red_cg _ Fd _ _)) (cg_symm _ _ _ _ (red_cg _ Fd _ _)))

theorem rφ_neg (x : T) : rφ m Fd Hl (polyR.neg x) = (qRing (ZMod.ring (m + 1)) Fd (pm m Hl)).neg (rφ m Fd Hl x) := by
  show qred _ Fd (pm m Hl) (mk _ Fd.Z (pm m (polyR.neg x).1)) = _
  rw [mkpm_neg]
  exact qred_eq _ Fd _ _ _ (cg_neg _ _ _ _ (cg_symm _ _ _ _ (red_cg _ Fd _ _)))

theorem rφ_zero : rφ m Fd Hl polyR.zero = (qRing (ZMod.ring (m + 1)) Fd (pm m Hl)).zero := by
  show qred _ Fd (pm m Hl) (mk _ Fd.Z (pm m (trimZ []))) = _
  rw [mkpm_nz]
  rfl

theorem rφ_one : rφ m Fd Hl polyR.one = (qRing (ZMod.ring (m + 1)) Fd (pm m Hl)).one := by
  show qred _ Fd (pm m Hl) (mk _ Fd.Z (pm m (trimZ [1]))) = _
  rw [mkpm_nz]
  rfl

/-- the section: the integer lift of the reduced representative. -/
def rσ (q : QT (ZMod.ring (m + 1)) Fd (pm m Hl)) : T := nz (q.1.1.map fun z => Int.ofNat z.val)

theorem rφ_sec (q : QT (ZMod.ring (m + 1)) Fd (pm m Hl)) : rφ m Fd Hl (rσ m Fd Hl q) = q := by
  show qred _ Fd (pm m Hl) (mk _ Fd.Z (pm m (trimZ (q.1.1.map fun z => Int.ofNat z.val)))) = q
  rw [mkpm_nz, pm_lift, mk_val]
  exact Subtype.ext q.2

/-- the integer modulus H = Hl ++ [1]. -/
def Hz : T := nz (Hl ++ [1])

theorem mkpm_H : mk (ZMod.ring (m + 1)) Fd.Z (pm m (Hz Hl).1) = Gm (ZMod.ring (m + 1)) Fd (pm m Hl) := by
  show mk _ Fd.Z (pm m (trimZ (Hl ++ [1]))) = _
  rw [mkpm_nz, pm_app]
  rfl

/-- the integer lift of a list over 𝔽_ℓ. -/
def liftL (l : List (ZMod.Zp (m + 1))) : T := nz (l.map fun z => Int.ofNat z.val)

theorem mkpm_lift (l : List (ZMod.Zp (m + 1))) :
    mk (ZMod.ring (m + 1)) Fd.Z (pm m (liftL m l).1) = mk (ZMod.ring (m + 1)) Fd.Z l := by
  show mk _ Fd.Z (pm m (trimZ (l.map fun z => Int.ofNat z.val))) = _
  rw [mkpm_nz, pm_lift]

/-- **the kernel is (ℓ, H)**: φ x = 0 ⇒ x = ℓ Q + H Q̃. -/
theorem rφ_ker (x : T) (hx : rφ m Fd Hl x = (qRing (ZMod.ring (m + 1)) Fd (pm m Hl)).zero) :
    Exists fun d : T => Exists fun t : T =>
      x = polyR.add (polyR.mul (cst (Int.ofNat (m + 1 + 1))) d) (polyR.mul (Hz Hl) t) := by
  have hr : red _ Fd (pm m Hl) (mk _ Fd.Z (pm m x.1)) = (polRing (ZMod.ring (m + 1)) Fd.Z).zero :=
    (congrArg Subtype.val hx).trans (red_short _ Fd _ _ (Nat.zero_le _))
  have hs := red_spec _ Fd (pm m Hl) (mk _ Fd.Z (pm m x.1))
  have hme : mk _ Fd.Z (pm m (polyR.add x (polyR.neg (polyR.mul (Hz Hl)
      (liftL m (MonicDiv.divM (ZMod.ring (m + 1)) (pm m Hl) (mk _ Fd.Z (pm m x.1)).1).1)))).1)
      = mk (ZMod.ring (m + 1)) Fd.Z [] := by
    rw [mkpm_add, mkpm_neg, mkpm_mul, mkpm_H, mkpm_lift]
    exact alg_red _ _ _ _ _ hs hr
  have hz : ∀ i, IrrEx.redI m (cf (polyR.add x (polyR.neg (polyR.mul (Hz Hl)
      (liftL m (MonicDiv.divM (ZMod.ring (m + 1)) (pm m Hl) (mk _ Fd.Z (pm m x.1)).1).1)))).1 i) = ZMod.md (m + 1) 0 := fun i =>
    congrArg Subtype.val ((coef_pm m _ i).symm.trans (ext_of_mk _ Fd.Z _ _ hme i))
  have hmk : QuotRing.mk polyR (FpPoly.dP m) (polyR.add x (polyR.neg (polyR.mul (Hz Hl)
      (liftL m (MonicDiv.divM (ZMod.ring (m + 1)) (pm m Hl) (mk _ Fd.Z (pm m x.1)).1).1))))
      = QuotRing.mk polyR (FpPoly.dP m) polyR.zero :=
    QuotRing.ext polyR (FpPoly.dP m) _ _ (eqT _ _ fun i => by
      show cf (nz (FpPoly.redL m (polyR.add x (polyR.neg (polyR.mul (Hz Hl)
        (liftL m (MonicDiv.divM (ZMod.ring (m + 1)) (pm m Hl) (mk _ Fd.Z (pm m x.1)).1).1)))).1)).1 i
        = cf (nz (FpPoly.redL m polyR.zero.1)).1 i
      rw [cf_nz, cf_nz, FpPoly.cf_redL, FpPoly.cf_redL, hz i]
      rfl)
  obtain ⟨Q, hQ⟩ := FpPoly.cong_of_mk m _ _ hmk
  exact ⟨Q, _, alg_ker polyR x _ (Hz Hl) _ Q (cst (Int.ofNat (m + 1 + 1))) rfl hQ⟩

/-- **the reduction ℤ[y] → 𝔽_ℓ[y]/(H̄) as a RedMap** with kernel (ℓ, H). -/
def redMap : ResLiftE.RedMap polyR (qRing (ZMod.ring (m + 1)) Fd (pm m Hl)) where
  φ := rφ m Fd Hl
  map_add := rφ_add m Fd Hl
  map_mul := rφ_mul m Fd Hl
  map_neg := rφ_neg m Fd Hl
  map_zero := rφ_zero m Fd Hl
  map_one := rφ_one m Fd Hl
  σ := rσ m Fd Hl
  sec := rφ_sec m Fd Hl
  m := cst (Int.ofNat (m + 1 + 1))
  H := Hz Hl
  ker_ex := rφ_ker m Fd Hl

/-- **the lifted Bezout relation over ℤ[y]**: a Bezout relation over F[x] for the reductions of G1, G2 gives
  σ(a) G1 + σ(b) G2 = 1 + ℓ D + H T in polRing over ℤ[y] for some D, T. -/
theorem bezout_lift (Z : ZTest polyR) (a b : List (QT (ZMod.ring (m + 1)) Fd (pm m Hl))) (G1 G2 : List T)
    (hB : Ext (qRing (ZMod.ring (m + 1)) Fd (pm m Hl))
      (addR (qRing (ZMod.ring (m + 1)) Fd (pm m Hl)) (mulR (qRing (ZMod.ring (m + 1)) Fd (pm m Hl)) a (G1.map (rφ m Fd Hl)))
        (mulR (qRing (ZMod.ring (m + 1)) Fd (pm m Hl)) b (G2.map (rφ m Fd Hl))))
      [(qRing (ZMod.ring (m + 1)) Fd (pm m Hl)).one]) :
    Exists fun D : List T => Exists fun T' : List T =>
      (polRing polyR Z).add ((polRing polyR Z).mul (mk polyR Z (a.map (rσ m Fd Hl))) (mk polyR Z G1))
          ((polRing polyR Z).mul (mk polyR Z (b.map (rσ m Fd Hl))) (mk polyR Z G2))
        = (polRing polyR Z).add (polRing polyR Z).one ((polRing polyR Z).add
            ((polRing polyR Z).mul (mk polyR Z [cst (Int.ofNat (m + 1 + 1))]) (mk polyR Z D))
            ((polRing polyR Z).mul (mk polyR Z [Hz Hl]) (mk polyR Z T'))) :=
  ResLiftE.lift_bezout_ex polyR _ (redMap m Fd Hl) Z a b G1 G2 hB

end ResKer

#print axioms ResKer.alg_ker
#print axioms ResKer.alg_red
#print axioms ResKer.pm_app
#print axioms ResKer.pm_lift
#print axioms ResKer.mkpm_nz
#print axioms ResKer.mkpm_add
#print axioms ResKer.mkpm_mul
#print axioms ResKer.mkpm_neg
#print axioms ResKer.rφ_add
#print axioms ResKer.rφ_mul
#print axioms ResKer.rφ_neg
#print axioms ResKer.rφ_zero
#print axioms ResKer.rφ_one
#print axioms ResKer.rφ_sec
#print axioms ResKer.mkpm_H
#print axioms ResKer.mkpm_lift
#print axioms ResKer.rφ_ker
#print axioms ResKer.redMap
#print axioms ResKer.bezout_lift
