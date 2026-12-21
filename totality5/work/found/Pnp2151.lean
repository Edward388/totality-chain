/-
  T330 piece 2151. found/Pnp2151 -- the header test as a list of zero fields (route (a)-2, concrete checker
  H10 step (v), part (E6) F3). The header test hdrB (Pnp2104) asks that, for every register r < K, the
  six table fields of r (two rows of three, zrow) and the two pointer fields of r are zero, and that the
  two fields at the pointer ps are zero. aB a writes an address as constant bits with binV (rA (aB a) [])
  = a (aB_spec); rowL r lists the eight fields of r and hdrL all of them with the two fields of ps.
  hdr_eq: hdrB is allZ (Pnp2150) of hdrL, so the zero list machine of Pnp2150 decides it.

  rA_rev, aB, aB_spec, zIt, rowL, hdrLs, hdrL, band_assoc, allZ_app, b8, row_eq, allR_eq, hdr_eq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2150

namespace Found.Pnp2151

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1354 (allF)
open Found.Pnp1385 (bitsW)
open Found.Pnp1415 (cPos)
open Found.Pnp2104 (allR zrow hdrB)
open Found.Pnp2109 (lt_pw_self)
open Found.Pnp2114 (revOnto)
open Found.Pnp2115 (rev_rev)
open Found.Pnp2150 (ZIt allZ)

theorem rA_rev : forall (u acc : List Bool), rA u acc = revOnto u acc
  | [], _ => rfl
  | c :: l, m => rA_rev l (c :: m)

/-- An address as constant bits, high bit last after the reversed push. -/
def aB (a : Nat) : List Bool := revOnto (bitsW a a) []

theorem aB_spec (a : Nat) : binV (rA (aB a) []) = a := by
  rw [rA_rev]
  show binV (revOnto (revOnto (bitsW a a) []) []) = a
  rw [rev_rev]
  exact Found.Pnp1385.binV_bitsW a a (lt_pw_self a)

def zIt (a S w : Nat) : ZIt := (aB a, (S, w))

/-- The eight fields of register r. -/
def rowL (psK Ps : Nat -> List Bool) (s W Ss Sw r : Nat) : List ZIt :=
  [zIt (cPos psK 0 r) Ss s, zIt (cPos psK 0 r + s) Sw W, zIt (cPos psK 0 r + s + W) Sw W,
   zIt (cPos psK 1 r) Ss s, zIt (cPos psK 1 r + s) Sw W, zIt (cPos psK 1 r + s + W) Sw W,
   zIt (binV (rA (Ps r) (bitsW W 0))) Sw W, zIt (binV (rA (Ps r) [])) Sw W]

def hdrLs (psK Ps : Nat -> List Bool) (s W Ss Sw : Nat) : Nat -> List ZIt
  | 0 => []
  | K + 1 => hdrLs psK Ps s W Ss Sw K ++ rowL psK Ps s W Ss Sw K

def hdrL (psK Ps : Nat -> List Bool) (ps : List Bool) (s W Ss Sw K : Nat) : List ZIt :=
  hdrLs psK Ps s W Ss Sw K ++ [zIt (binV (rA ps (bitsW W 0))) Sw W, zIt (binV (rA ps [])) Sw W]

theorem band_assoc (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by
  cases a with
  | false => rfl
  | true => rfl

theorem allZ_app (xs : List (List Bool)) (k : Nat) : forall a b : List ZIt, allZ xs k (a ++ b) = (allZ xs k a && allZ xs k b)
  | [], _ => rfl
  | it :: a, b => by
    show (allF (rdL xs k (binV (rA it.1 [])) it.2.2 []) && allZ xs k (a ++ b)) =
      ((allF (rdL xs k (binV (rA it.1 [])) it.2.2 []) && allZ xs k a) && allZ xs k b)
    rw [allZ_app xs k a b, band_assoc]

theorem b8 (v1 v2 v3 u1 u2 u3 o p : Bool) :
    (v1 && (v2 && (v3 && (u1 && (u2 && (u3 && (o && (p && true)))))))) =
      ((v1 && (v2 && v3)) && ((u1 && (u2 && u3)) && (o && p))) := by
  cases v1 with
  | false => rfl
  | true =>
    cases v2 with
    | false => rfl
    | true =>
      cases v3 with
      | false => rfl
      | true =>
        cases u1 with
        | false => rfl
        | true =>
          cases u2 with
          | false => rfl
          | true =>
            cases u3 with
            | false => rfl
            | true =>
              cases o with
              | false => rfl
              | true =>
                cases p with
                | false => rfl
                | true =>
                  rfl

theorem row_eq (xs : List (List Bool)) (k : Nat) (psK Ps : Nat -> List Bool) (s W Ss Sw r : Nat) :
    allZ xs k (rowL psK Ps s W Ss Sw r) = (zrow xs k psK s W 0 r && (zrow xs k psK s W 1 r &&
      (allF (Found.Pnp1350.ownO xs k W (Ps r) (bitsW W 0)) && allF (rdL xs k (binV (rA (Ps r) [])) W [])))) := by
  show (allF (rdL xs k (binV (rA (aB (cPos psK 0 r)) [])) s []) && (allF (rdL xs k (binV (rA (aB (cPos psK 0 r + s)) [])) W []) &&
    (allF (rdL xs k (binV (rA (aB (cPos psK 0 r + s + W)) [])) W []) && (allF (rdL xs k (binV (rA (aB (cPos psK 1 r)) [])) s []) &&
    (allF (rdL xs k (binV (rA (aB (cPos psK 1 r + s)) [])) W []) && (allF (rdL xs k (binV (rA (aB (cPos psK 1 r + s + W)) [])) W []) &&
    (allF (rdL xs k (binV (rA (aB (binV (rA (Ps r) (bitsW W 0)))) [])) W []) &&
    (allF (rdL xs k (binV (rA (aB (binV (rA (Ps r) []))) [])) W []) && true)))))))) =
    ((allF (rdL xs k (cPos psK 0 r) s []) && (allF (rdL xs k (cPos psK 0 r + s) W []) && allF (rdL xs k (cPos psK 0 r + s + W) W []))) &&
     ((allF (rdL xs k (cPos psK 1 r) s []) && (allF (rdL xs k (cPos psK 1 r + s) W []) && allF (rdL xs k (cPos psK 1 r + s + W) W []))) &&
      (allF (rdL xs k (binV (rA (Ps r) (bitsW W 0))) W []) && allF (rdL xs k (binV (rA (Ps r) [])) W []))))
  rw [aB_spec (cPos psK 0 r), aB_spec (cPos psK 0 r + s), aB_spec (cPos psK 0 r + s + W), aB_spec (cPos psK 1 r),
    aB_spec (cPos psK 1 r + s), aB_spec (cPos psK 1 r + s + W), aB_spec (binV (rA (Ps r) (bitsW W 0))),
    aB_spec (binV (rA (Ps r) []))]
  exact b8 _ _ _ _ _ _ _ _

theorem allR_eq (xs : List (List Bool)) (k : Nat) (psK Ps : Nat -> List Bool) (s W Ss Sw : Nat) : forall K : Nat,
    allR K (fun r => zrow xs k psK s W 0 r && (zrow xs k psK s W 1 r &&
      (allF (Found.Pnp1350.ownO xs k W (Ps r) (bitsW W 0)) && allF (rdL xs k (binV (rA (Ps r) [])) W [])))) =
    allZ xs k (hdrLs psK Ps s W Ss Sw K)
  | 0 => rfl
  | K + 1 => by
    show (allR K _ && _) = allZ xs k (hdrLs psK Ps s W Ss Sw K ++ rowL psK Ps s W Ss Sw K)
    rw [allZ_app, allR_eq xs k psK Ps s W Ss Sw K, row_eq]

theorem hdr_eq (xs : List (List Bool)) (k : Nat) (psK Ps : Nat -> List Bool) (ps : List Bool) (s W Ss Sw K : Nat) :
    hdrB xs k psK Ps ps s W K = allZ xs k (hdrL psK Ps ps s W Ss Sw K) := by
  show (allR K _ && (allF (rdL xs k (binV (rA ps (bitsW W 0))) W []) && allF (rdL xs k (binV (rA ps [])) W []))) =
    allZ xs k (hdrLs psK Ps s W Ss Sw K ++ [zIt (binV (rA ps (bitsW W 0))) Sw W, zIt (binV (rA ps [])) Sw W])
  rw [allZ_app, allR_eq xs k psK Ps s W Ss Sw K]
  show _ = (_ && (allF (rdL xs k (binV (rA (aB (binV (rA ps (bitsW W 0)))) [])) W []) &&
    (allF (rdL xs k (binV (rA (aB (binV (rA ps []))) [])) W []) && true)))
  rw [aB_spec (binV (rA ps (bitsW W 0))), aB_spec (binV (rA ps []))]
  cases allF (rdL xs k (binV (rA ps [])) W []) with
  | false => cases allF (rdL xs k (binV (rA ps (bitsW W 0))) W []) with
    | false => rfl
    | true => rfl
  | true => cases allF (rdL xs k (binV (rA ps (bitsW W 0))) W []) with
    | false => rfl
    | true => rfl

end Found.Pnp2151

#print axioms Found.Pnp2151.rA_rev
#print axioms Found.Pnp2151.aB_spec
#print axioms Found.Pnp2151.band_assoc
#print axioms Found.Pnp2151.allZ_app
#print axioms Found.Pnp2151.b8
#print axioms Found.Pnp2151.row_eq
#print axioms Found.Pnp2151.allR_eq
#print axioms Found.Pnp2151.hdr_eq
