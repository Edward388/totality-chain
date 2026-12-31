/-
  T330 piece 3267. found/Pnp3267 -- chain 3, step C3-7 s4 (SeedTwo-2): the irreducibility test on value lists over
  the field with two elements. Pnp3121 with z2Data (Pnp3266) for fpData m: a value list of every length n >= 1 passes
  irrBN over F_2 (irrBN_exists2, by window 4's exists_irr), and a value list below 2 that passes irrBN gives an
  irreducible polynomial over F_2 (irrBN_sound2).
    * irrBN_exists2, irrBN_sound2.
  CIC dependence: none.
-/
import found.Pnp3121
import found.Pnp3266
namespace Found.Pnp3267
set_option autoImplicit false
open DetChain LibRing LibMod
open Found.Pnp3116 (vl len_vl)
open Found.Pnp3118 (irrBN vl_irrB)
open Found.Pnp3121 (AllLt vl_lt mkL vl_mkL)

/-- **the test succeeds**: a value list of every length n >= 1 passes irrBN. -/
theorem irrBN_exists2 (n : Nat) (hn : 1 <= n) :
    Exists fun h : List Nat => h.length = n /\
      irrBN (1) (vl (1) (Found.Pnp3266.allZ1)) h = true /\
      AllLt (1 + 1) h :=
  match LibAccIrrExists.exists_irr (Found.Pnp3266.z2Data) n hn with
  | ⟨hz, hl, hb⟩ =>
    ⟨vl (1) hz, (len_vl (1) hz).trans hl,
      (vl_irrB (1) (LibAccFFPoly.bField (Found.Pnp3266.z2Data)) (Found.Pnp3266.allZ1) hz).symm.trans hb,
      vl_lt (1) hz⟩

/-- **the test is sound**: a value list below 2 that passes irrBN gives an irreducible h ++ [1] over F_2. -/
theorem irrBN_sound2 (h : List Nat)
    (hlt : AllLt (1 + 1) h)
    (hb : irrBN (1) (vl (1) (Found.Pnp3266.allZ1)) h = true) :
    ResField.Irr (znR (1)) (LibAccFFPoly.bField (Found.Pnp3266.z2Data)) (mkL (1) h) :=
  LibAccIrrB.irr_of_irrB (znR (1)) (LibAccFFPoly.bField (Found.Pnp3266.z2Data)) (Found.Pnp3266.allZ1)
    (Found.Pnp3266.z2Data).comp (mkL (1) h)
    ((vl_irrB (1) (LibAccFFPoly.bField (Found.Pnp3266.z2Data)) (Found.Pnp3266.allZ1)
      (mkL (1) h)).trans
      ((congrArg (irrBN (1) (vl (1) (Found.Pnp3266.allZ1)))
        (vl_mkL (1) h hlt)).trans hb))

end Found.Pnp3267

#print axioms Found.Pnp3267.irrBN_exists2
#print axioms Found.Pnp3267.irrBN_sound2
