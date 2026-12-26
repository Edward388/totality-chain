/-
  T330 piece 3121. found/Pnp3121 -- chain 3, step C3-7 s4 (TLA9f-13c, route R2): the irreducibility test on value
  lists both succeeds and is sound over the prime field F_p (p = k m + 1, lib/FpData). Window 4's
  AccIrrExists.exists_irr (Gauss's argument, no excluded middle) gives a list over F_p of every length n >= 1 that
  passes AccIrrB.irrB; by vl_irrB (Pnp3118) its value list passes irrBN, with entries below p (irrBN_exists). Back,
  a value list with entries below p that passes irrBN lifts by mk to a list over F_p that passes irrB, so h ++ [1]
  is irreducible (irrBN_sound, by AccIrrB.irr_of_irrB). So the seed search may run irrBN on values: it always finds
  a polynomial, and what it finds is irreducible.
    * AllLt, vl_lt, mkL, vl_mkL, irrBN_exists, irrBN_sound.
  CIC dependence: none.
-/
import found.Pnp3118
import lib.acc.AccIrrExists
import lib.FpData
namespace Found.Pnp3121
set_option autoImplicit false
open DetChain LibRing LibMod
open Found.Pnp3116 (vl len_vl)
open Found.Pnp3118 (irrBN vl_irrB)

/-- every entry is below b. -/
def AllLt (b : Nat) : List Nat -> Prop
  | [] => True
  | x :: l => x < b /\ AllLt b l

theorem vl_lt (q : Nat) : forall l : List (ZN q), AllLt (q + 1) (vl q l)
  | [] => True.intro
  | a :: l => ⟨a.property, vl_lt q l⟩

/-- the classes of a value list. -/
def mkL (q : Nat) : List Nat -> List (ZN q)
  | [] => []
  | x :: l => mk q x :: mkL q l

theorem vl_mkL (q : Nat) : forall l : List Nat, AllLt (q + 1) l -> vl q (mkL q l) = l
  | [], _ => rfl
  | x :: l, h => by
    show md (q + 1) x :: vl q (mkL q l) = x :: l
    rw [md_of_lt (pos q) h.1, vl_mkL q l h.2]

/-- **the test succeeds**: a value list of every length n >= 1 passes irrBN. -/
theorem irrBN_exists (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (n : Nat) (hn : 1 <= n) :
    Exists fun h : List Nat => h.length = n /\
      irrBN (LibEulerCrit.k m) (vl (LibEulerCrit.k m) (LibLegSum.allZN m)) h = true /\
      AllLt (LibEulerCrit.k m + 1) h :=
  match LibAccIrrExists.exists_irr (LibFpData.fpData m hp) n hn with
  | ⟨hz, hl, hb⟩ =>
    ⟨vl (LibEulerCrit.k m) hz, (len_vl (LibEulerCrit.k m) hz).trans hl,
      (vl_irrB (LibEulerCrit.k m) (LibAccFFPoly.bField (LibFpData.fpData m hp)) (LibLegSum.allZN m) hz).symm.trans hb,
      vl_lt (LibEulerCrit.k m) hz⟩

/-- **the test is sound**: a value list below p that passes irrBN gives an irreducible h ++ [1] over F_p. -/
theorem irrBN_sound (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (h : List Nat)
    (hlt : AllLt (LibEulerCrit.k m + 1) h)
    (hb : irrBN (LibEulerCrit.k m) (vl (LibEulerCrit.k m) (LibLegSum.allZN m)) h = true) :
    ResField.Irr (znR (LibEulerCrit.k m)) (LibAccFFPoly.bField (LibFpData.fpData m hp)) (mkL (LibEulerCrit.k m) h) :=
  LibAccIrrB.irr_of_irrB (znR (LibEulerCrit.k m)) (LibAccFFPoly.bField (LibFpData.fpData m hp)) (LibLegSum.allZN m)
    (LibFpData.fpData m hp).comp (mkL (LibEulerCrit.k m) h)
    ((vl_irrB (LibEulerCrit.k m) (LibAccFFPoly.bField (LibFpData.fpData m hp)) (LibLegSum.allZN m)
      (mkL (LibEulerCrit.k m) h)).trans
      ((congrArg (irrBN (LibEulerCrit.k m) (vl (LibEulerCrit.k m) (LibLegSum.allZN m)))
        (vl_mkL (LibEulerCrit.k m) h hlt)).trans hb))

end Found.Pnp3121

#print axioms Found.Pnp3121.vl_lt
#print axioms Found.Pnp3121.vl_mkL
#print axioms Found.Pnp3121.irrBN_exists
#print axioms Found.Pnp3121.irrBN_sound
