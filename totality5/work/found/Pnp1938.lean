/-
  T330 piece 1938. found/Pnp1938 -- the family layouts of the checker from one family list (route (a)-2,
  concrete checker H10-j): when a program holds famL E o D n (Pnp1932) and every block E x r of length D,
  held at x, gives the layout of one member ending at x + D, the program has the whole family: the register
  checks SkAllAt (Pnp1543), the records RecsAt (Pnp1431, labels o + D i) and the claim coverings CovAllAt
  (Pnp1457, labels o + D d, inner labels lab x j of the block at x).

  end_lab, skAll_of_fam, recs_of_fam, covAll_of_fam.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1932
import found.Pnp1543
import found.Pnp1431
import found.Pnp1457

namespace Found.Pnp1938

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1932 (famL fam_at)

/-- The end label of member r is the start label of member r + 1. -/
theorem end_lab (o D r : Nat) : o + D * r + D = o + D * (r + 1) := Nat.add_assoc o (D * r) D

theorem skAll_of_fam (q : List IIns) (E : Nat -> Nat -> List IIns) (o D k R Nn K : Nat)
    (ps0 ps1 ps2 ps3 : Nat -> List Bool) (hE : forall x r, (E x r).length = D)
    (hc : forall x r, r < K -> CodeAt q x (E x r) ->
      Found.Pnp1543.SkRegE q x (x + D) k R Nn (ps0 r) (ps1 r) (ps2 r) (ps3 r))
    (h : CodeAt q o (famL E o D K)) : Found.Pnp1543.SkAllAt q o D k R Nn K ps0 ps1 ps2 ps3 :=
  fun r hr => by
    have t := hc (o + D * r) r hr (fam_at q E o D K hE h r hr)
    rw [end_lab] at t
    exact t

theorem recs_of_fam (q : List IIns) (E : Nat -> Nat -> List IIns) (o D k R T Nn n : Nat)
    (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool) (hE : forall x r, (E x r).length = D)
    (hc : forall x i, i < n -> CodeAt q x (E x i) ->
      Found.Pnp1431.RecWinE q x k R i T (x + D) Nn (C0 i) (C1 i) (Ps i) (K0 i) (P1 i) (P2 i) (Hh i))
    (h : CodeAt q o (famL E o D n)) :
    Found.Pnp1431.RecsAt q (fun i => o + D * i) k R T Nn n C0 C1 Ps K0 P1 P2 Hh :=
  fun i hi => by
    have t := hc (o + D * i) i hi (fam_at q E o D n hE h i hi)
    rw [end_lab] at t
    exact t

theorem covAll_of_fam (q : List IIns) (E : Nat -> Nat -> List IIns) (o D k R R4 R5 R6 PJs nJs Qs Cnt Nn m : Nat)
    (ps : Nat -> List Bool) (lab : Nat -> Nat -> Nat) (hE : forall x r, (E x r).length = D)
    (hc : forall x d, d < m -> CodeAt q x (E x d) ->
      Found.Pnp1456.ClmCovAt q x k R R4 R5 R6 PJs nJs Qs Cnt (x + D) Nn (ps d) (lab x 0) (lab x 1) (lab x 2)
        (lab x 3) (lab x 4) (lab x 5) (lab x 6) (lab x 7) (lab x 8) (lab x 9) (lab x 10) (lab x 11) (lab x 12)
        (lab x 13) (lab x 14) (lab x 15) (lab x 16) (lab x 17) (lab x 18) (lab x 19) (lab x 20) (lab x 21)
        (lab x 22) (lab x 23) (lab x 24) (lab x 25) (lab x 26) (lab x 27) (lab x 28) (lab x 29))
    (h : CodeAt q o (famL E o D m)) :
    Found.Pnp1457.CovAllAt q k R R4 R5 R6 PJs nJs Qs Cnt Nn (fun d => o + D * d) ps
      (fun d j => lab (o + D * d) j) m :=
  fun d hd => by
    have t := hc (o + D * d) d hd (fam_at q E o D m hE h d hd)
    rw [end_lab] at t
    exact t

end Found.Pnp1938

#print axioms Found.Pnp1938.end_lab
#print axioms Found.Pnp1938.skAll_of_fam
#print axioms Found.Pnp1938.recs_of_fam
#print axioms Found.Pnp1938.covAll_of_fam
