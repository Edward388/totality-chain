/-
  T330 piece 1940. found/Pnp1940 -- the item covering layout ItemCovAt (Pnp1461) from one instruction list
  (route (a)-2, concrete checker H10-j): the predecessor check PredAt (layout Pnp1931) followed by the family
  list (Pnp1932) of the claim coverings ClmCovAt (layout Pnp1939), one member for each claim d < m. The members
  have one length P + 272 when all pointer bit lists ps d have one length P; the inner labels of the member at x
  are labC P x j.

  labC, clmE, clmE_len, covAll_of_list, ItemCovAtL, ItemCovAtL_len, ItemCovAt_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1931
import found.Pnp1933
import found.Pnp1938
import found.Pnp1939
import found.Pnp1461
import lib.Semi

namespace Found.Pnp1940

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1932 (famL famL_len)

/-- The inner labels of the claim covering layout held at x, pointer bit lists of length P. -/
def labC (P x : Nat) (j : Nat) : Nat :=
  Found.Pnp1933.nthN [x + 12, x + P + 51, x + P + 52, x + P + 53, x + P + 162, x + P + 271, x + P + 65, x + P + 77, x + P + 78, x + P + 79, x + P + 116, x + P + 128, x + P + 140, x + P + 157, x + P + 158, x + P + 159, x + P + 160, x + P + 161, x + P + 174, x + P + 186, x + P + 187, x + P + 188, x + P + 225, x + P + 237, x + P + 249, x + P + 266, x + P + 267, x + P + 268, x + P + 269, x + P + 270] j

/-- Member d of the claim covering family, held at x, ending at x + (P + 272). -/
def clmE (k R R4 R5 R6 PJs nJs Qs Cnt Nn P : Nat) (ps : Nat -> List Bool) (x d : Nat) : List IIns :=
  Found.Pnp1939.ClmCovAtL x k R R4 R5 R6 PJs nJs Qs Cnt (x + (P + 272)) Nn (ps d)

theorem clmE_len (k R R4 R5 R6 PJs nJs Qs Cnt Nn P : Nat) (ps : Nat -> List Bool)
    (hP : forall d, (ps d).length = P) (x d : Nat) :
    (clmE k R R4 R5 R6 PJs nJs Qs Cnt Nn P ps x d).length = P + 272 := by
  unfold clmE
  rewrite [Found.Pnp1939.ClmCovAtL_len, hP d]
  rfl

theorem covAll_of_list (q : List IIns) (o k R R4 R5 R6 PJs nJs Qs Cnt Nn P m : Nat) (ps : Nat -> List Bool)
    (hP : forall d, (ps d).length = P)
    (h : CodeAt q o (famL (clmE k R R4 R5 R6 PJs nJs Qs Cnt Nn P ps) o (P + 272) m)) :
    Found.Pnp1457.CovAllAt q k R R4 R5 R6 PJs nJs Qs Cnt Nn (fun d => o + (P + 272) * d) ps
      (fun d j => labC P (o + (P + 272) * d) j) m :=
  Found.Pnp1938.covAll_of_fam q (clmE k R R4 R5 R6 PJs nJs Qs Cnt Nn P ps) o (P + 272) k R R4 R5 R6 PJs nJs Qs Cnt Nn m
    ps (labC P) (clmE_len k R R4 R5 R6 PJs nJs Qs Cnt Nn P ps hP)
    (fun x d _ hx => by
      have t := Found.Pnp1939.ClmCovAt_of_code q x k R R4 R5 R6 PJs nJs Qs Cnt (x + (P + 272)) Nn (ps d) hx
      rewrite [hP d] at t
      exact t)
    h

/-- The item covering check as one list: PredAt, then the m claim coverings. -/
def ItemCovAtL (o k R R4 R5 R6 PJs nJs Qs Cnt Nn P m : Nat) (ps : Nat -> List Bool) : List IIns :=
  Found.Pnp1931.PredAtL o k R R4 R5 R6 PJs nJs Qs Cnt (o + 239) Nn ++
    famL (clmE k R R4 R5 R6 PJs nJs Qs Cnt Nn P ps) (o + 239) (P + 272) m

theorem ItemCovAtL_len (o k R R4 R5 R6 PJs nJs Qs Cnt Nn P m : Nat) (ps : Nat -> List Bool)
    (hP : forall d, (ps d).length = P) :
    (ItemCovAtL o k R R4 R5 R6 PJs nJs Qs Cnt Nn P m ps).length = 239 + (P + 272) * m := by
  unfold ItemCovAtL
  rewrite [Found.Pnp668.len_app, Found.Pnp1931.PredAtL_len,
    famL_len _ _ _ _ (clmE_len k R R4 R5 R6 PJs nJs Qs Cnt Nn P ps hP)]
  rfl

theorem ItemCovAt_of_code (q : List IIns) (o k R R4 R5 R6 PJs nJs Qs Cnt Nn P m : Nat) (ps : Nat -> List Bool)
    (hP : forall d, (ps d).length = P) (h : CodeAt q o (ItemCovAtL o k R R4 R5 R6 PJs nJs Qs Cnt Nn P m ps)) :
    Found.Pnp1461.ItemCovAt q o k R R4 R5 R6 PJs nJs Qs Cnt Nn (fun d => o + 239 + (P + 272) * d) ps
      (fun d j => labC P (o + 239 + (P + 272) * d) j) m
      (fun i => Found.Pnp1933.nthN [o + 12, o + 13, o + 14, o + 26, o + 132, o + 238, o + 38, o + 50, o + 51, o + 52, o + 89, o + 101, o + 108, o + 109, o + 110, o + 127, o + 128, o + 129, o + 130, o + 131, o + 144, o + 156, o + 157, o + 158, o + 195, o + 207, o + 214, o + 215, o + 216, o + 233, o + 234, o + 235, o + 236, o + 237] i) := by
  have s0 := Found.Pnp1929.code_app q o _ _ h
  have r1 := Found.Pnp1929.code_eq q _ (o + 239) _ (by rewrite [Found.Pnp1931.PredAtL_len]; rfl) s0.2
  exact ⟨Found.Pnp1931.PredAt_of_code q o k R R4 R5 R6 PJs nJs Qs Cnt (o + 239) Nn s0.1,
    covAll_of_list q (o + 239) k R R4 R5 R6 PJs nJs Qs Cnt Nn P m ps hP r1⟩

end Found.Pnp1940

#print axioms Found.Pnp1940.labC
#print axioms Found.Pnp1940.clmE
#print axioms Found.Pnp1940.clmE_len
#print axioms Found.Pnp1940.covAll_of_list
#print axioms Found.Pnp1940.ItemCovAtL
#print axioms Found.Pnp1940.ItemCovAtL_len
#print axioms Found.Pnp1940.ItemCovAt_of_code
