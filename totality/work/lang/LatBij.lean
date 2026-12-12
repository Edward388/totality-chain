/-
  lang/LatBij — T51 / G4 (b1) at all n, (sw4 s3) per-lattice count: **for every unimodular form
  Q = (t, −c, m) (N c + 1 = m t) and every box radius B containing all vectors of value 1 and 2,
  2 #{v ∈ box4 B : Q v = 1} + #{v ∈ box4 B : Q v = 2} = 12**.
  The basis change T₀ of lang/HnfClass.class2 has determinant D = ±1 (lang/BasisDet), so T₀ is a bijection of O² with
  inverse S₀; class 1 is composed with the shear (x, y) ↦ (x − B y, y). lang/ListCount turns the bijection into a count
  of the explicit lists of lang/LatList (2·4 + 4 = 2·0 + 12 = 12).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.LatList
import lang.BasisDet
import lang.HnfClass
import lang.HermTwo
import lib.IntRing

namespace LatBij

open DetChain YMChain FiniteRecChain BijCount ListCount
open Euc11 (en)
open HermRed (ml)
open HermChange (Hi add)

local notation "Z" => LibInt.intR
local notation "𝕆" => Ring11.ring11 LibInt.intR

/-- the basis change (x, y) ↦ (x u₁ + y w₁, x u₂ + y w₂). -/
def T0 (u1 u2 w1 w2 : Int × Int) (s : P4) : P4 := (add (ml s.1 u1) (ml s.2 w1), add (ml s.1 u2) (ml s.2 w2))

/-- D = u₁ w₂ − u₂ w₁. -/
def Dt (u1 u2 w1 w2 : Int × Int) : Int × Int := (𝕆).add ((𝕆).mul u1 w2) ((𝕆).neg ((𝕆).mul u2 w1))

/-- the inverse (X, Y) ↦ (D (X w₂ − Y w₁), D (Y u₁ − X u₂)). -/
def S0 (u1 u2 w1 w2 : Int × Int) (v : P4) : P4 :=
  ((𝕆).mul (Dt u1 u2 w1 w2) ((𝕆).add ((𝕆).mul v.1 w2) ((𝕆).neg ((𝕆).mul v.2 w1))),
   (𝕆).mul (Dt u1 u2 w1 w2) ((𝕆).add ((𝕆).mul v.2 u1) ((𝕆).neg ((𝕆).mul v.1 u2))))

theorem t0_ring (u1 u2 w1 w2 : Int × Int) (s : P4) :
    T0 u1 u2 w1 w2 s = ((𝕆).add ((𝕆).mul s.1 u1) ((𝕆).mul s.2 w1), (𝕆).add ((𝕆).mul s.1 u2) ((𝕆).mul s.2 w2)) := by
  unfold T0
  rw [JStabAsm.ml_eq s.1 u1, JStabAsm.ml_eq s.2 w1, JStabAsm.ml_eq s.1 u2, JStabAsm.ml_eq s.2 w2]
  rfl

theorem st0 (u1 u2 w1 w2 : Int × Int) (hdd : (𝕆).mul (Dt u1 u2 w1 w2) (Dt u1 u2 w1 w2) = (𝕆).one) (s : P4) :
    S0 u1 u2 w1 w2 (T0 u1 u2 w1 w2 s) = s := by
  rw [t0_ring]
  exact Prod.ext (BasisDet.inv_l u1 u2 w1 w2 _ s.1 s.2 rfl hdd).1 (BasisDet.inv_l u1 u2 w1 w2 _ s.1 s.2 rfl hdd).2

theorem ts0 (u1 u2 w1 w2 : Int × Int) (hdd : (𝕆).mul (Dt u1 u2 w1 w2) (Dt u1 u2 w1 w2) = (𝕆).one) (v : P4) :
    T0 u1 u2 w1 w2 (S0 u1 u2 w1 w2 v) = v := by
  rw [t0_ring]
  exact Prod.ext (BasisDet.inv_r u1 u2 w1 w2 _ v.1 v.2 rfl hdd).1 (BasisDet.inv_r u1 u2 w1 w2 _ v.1 v.2 rfl hdd).2

/-- shear (x, y) ↦ (x − B y, y) and its inverse. -/
def Sh (Bv : Int × Int) (s : P4) : P4 := (add s.1 (HnfUnimod.neg (ml Bv s.2)), s.2)

def Sh' (Bv : Int × Int) (s : P4) : P4 := (add s.1 (ml Bv s.2), s.2)

theorem cancel1 (a z : Int × Int) : add (add a (HnfUnimod.neg z)) z = a :=
  Prod.ext (show a.1 + -z.1 + z.1 = a.1 by lib_int) (show a.2 + -z.2 + z.2 = a.2 by lib_int)

theorem cancel2 (a z : Int × Int) : add (add a z) (HnfUnimod.neg z) = a :=
  Prod.ext (show a.1 + z.1 + -z.1 = a.1 by lib_int) (show a.2 + z.2 + -z.2 = a.2 by lib_int)

theorem sh_l (Bv : Int × Int) (s : P4) : Sh' Bv (Sh Bv s) = s :=
  Prod.ext (cancel1 s.1 (ml Bv s.2)) rfl

theorem sh_r (Bv : Int × Int) (s : P4) : Sh Bv (Sh' Bv s) = s :=
  Prod.ext (cancel2 s.1 (ml Bv s.2)) rfl

theorem allL_imp (P P' : P4 → Prop) (hP : ∀ s, P s → P' s) : ∀ L : List P4, AllL P L → AllL P' L
  | [], _ => trivial
  | _ :: L, ⟨h1, h2⟩ => ⟨hP _ h1, allL_imp P P' hP L h2⟩

/-- D² = 1 for a basis change between unimodular forms. -/
theorem hdd_of (a : Int) (b : Int × Int) (c a' : Int) (b' : Int × Int) (c' : Int)
    (hE : a * c - en b = 1) (hE' : a' * c' - en b' = 1) (u1 u2 w1 w2 : Int × Int)
    (h : ∀ x y : Int × Int, Hi a b c (add (ml x u1) (ml y w1)) (add (ml x u2) (ml y w2)) = Hi a' b' c' x y) :
    (𝕆).mul (Dt u1 u2 w1 w2) (Dt u1 u2 w1 w2) = (𝕆).one := by
  have u := BasisDet.unit_det a b c a' b' c' hE hE' u1 u2 w1 w2 h
  rw [BasisDet.sub_ring] at u
  exact BasisDet.dd_one _ u

/-- the form Q = (t, −c, m) on pairs. -/
def Qf (t : Int) (c : Int × Int) (M : Nat) (v : P4) : Int := Hi t (HnfUnimod.neg c) ((M + 1 : Nat) : Int) v.1 v.2

theorem en_negc (c : Int × Int) : en (HnfUnimod.neg c) = en c :=
  show (-c.1) * (-c.1) + (-c.1) * (-c.2) + 3 * ((-c.2) * (-c.2)) = c.1 * c.1 + c.1 * c.2 + 3 * (c.2 * c.2) by lib_int

theorem hE_of (M : Nat) (t : Int) (c : Int × Int) (ht : en c + 1 = ((M + 1 : Nat) : Int) * t) :
    t * ((M + 1 : Nat) : Int) - en (HnfUnimod.neg c) = 1 := by
  rw [en_negc]
  generalize en c = E at ht ⊢
  generalize ((M + 1 : Nat) : Int) = m at ht ⊢
  calc t * m - E = m * t - E := by lib_int
    _ = (E + 1) - E := by rw [← ht]
    _ = 1 := by lib_int

theorem twelve (M : Nat) (t : Int) (c : Int × Int) (ht : en c + 1 = ((M + 1 : Nat) : Int) * t) (B : Nat)
    (hB1 : ∀ v : P4, Qf t c M v = 1 → inB B v) (hB2 : ∀ v : P4, Qf t c M v = 2 → inB B v) :
    (Z).add ((Z).mul 2 (sumK Z (ind (Qf t c M) 1) (box4 B))) (sumK Z (ind (Qf t c M) 2) (box4 B)) = 12 := by
  have hE := hE_of M t c ht
  rcases HnfClass.class2 M t c ht with ⟨u1, u2, w1, w2, Bv, h⟩ | ⟨u1, u2, w1, w2, h⟩
  · have hdd := hdd_of _ _ _ 1 Bv (en Bv + 1) hE
      (show 1 * (en Bv + 1) - en Bv = 1 by generalize en Bv = E; lib_int) u1 u2 w1 w2
      (fun x y => (h x y).trans (BasisDet.std1 Bv x y))
    have hQ : ∀ s : P4, Qf t c M (T0 u1 u2 w1 w2 (Sh Bv s)) = LatList.std1 s := fun s =>
      (h (add s.1 (HnfUnimod.neg (ml Bv s.2))) s.2).trans (by rw [cancel1]; rfl)
    have hST : ∀ s, Sh' Bv (S0 u1 u2 w1 w2 (T0 u1 u2 w1 w2 (Sh Bv s))) = s := fun s => by
      rw [st0 u1 u2 w1 w2 hdd, sh_l]
    have hTS : ∀ v, T0 u1 u2 w1 w2 (Sh Bv (Sh' Bv (S0 u1 u2 w1 w2 v))) = v := fun v => by
      rw [sh_r, ts0 u1 u2 w1 w2 hdd]
    rw [ListCount.count (Qf t c M) LatList.std1 (fun s => T0 u1 u2 w1 w2 (Sh Bv s))
          (fun v => Sh' Bv (S0 u1 u2 w1 w2 v)) hST hTS hQ 1 LatList.l1a LatList.once1a LatList.all1a B
          (allL_imp _ _ (fun s hs => hB1 _ ((hQ s).trans hs)) _ LatList.all1a),
        ListCount.count (Qf t c M) LatList.std1 (fun s => T0 u1 u2 w1 w2 (Sh Bv s))
          (fun v => Sh' Bv (S0 u1 u2 w1 w2 v)) hST hTS hQ 2 LatList.l1b LatList.once1b LatList.all1b B
          (allL_imp _ _ (fun s hs => hB2 _ ((hQ s).trans hs)) _ LatList.all1b)]
    exact LatList.twelve1
  · have hdd := hdd_of _ _ _ 2 (0, 1) 2 hE rfl u1 u2 w1 w2 h
    have hQ : ∀ s : P4, Qf t c M (T0 u1 u2 w1 w2 s) = LatList.std2 s := fun s => h s.1 s.2
    rw [ListCount.count (Qf t c M) LatList.std2 (T0 u1 u2 w1 w2) (S0 u1 u2 w1 w2) (st0 u1 u2 w1 w2 hdd)
          (ts0 u1 u2 w1 w2 hdd) hQ 1 LatList.l2a LatList.once2a LatList.all2a B
          (allL_imp _ _ (fun s hs => hB1 _ ((hQ s).trans hs)) _ LatList.all2a),
        ListCount.count (Qf t c M) LatList.std2 (T0 u1 u2 w1 w2) (S0 u1 u2 w1 w2) (st0 u1 u2 w1 w2 hdd)
          (ts0 u1 u2 w1 w2 hdd) hQ 2 LatList.l2b LatList.once2b LatList.all2b B
          (allL_imp _ _ (fun s hs => hB2 _ ((hQ s).trans hs)) _ LatList.all2b)]
    exact LatList.twelve2

end LatBij

#print axioms LatBij.T0
#print axioms LatBij.Dt
#print axioms LatBij.S0
#print axioms LatBij.t0_ring
#print axioms LatBij.st0
#print axioms LatBij.ts0
#print axioms LatBij.Sh
#print axioms LatBij.Sh'
#print axioms LatBij.cancel1
#print axioms LatBij.cancel2
#print axioms LatBij.sh_l
#print axioms LatBij.sh_r
#print axioms LatBij.allL_imp
#print axioms LatBij.hdd_of
#print axioms LatBij.Qf
#print axioms LatBij.en_negc
#print axioms LatBij.hE_of
#print axioms LatBij.twelve
