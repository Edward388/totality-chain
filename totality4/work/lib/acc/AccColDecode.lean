/-
  lib/acc/AccColDecode.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3 (B), one column):
  the implicit line polynomial LP b d interpolates f at the points b + t_i d (at most D+1 coefficients, len_LP); its
  value at a parameter s is the interpolation test prediction (ev_LP), and at a node it is the value of f (LP_node).
  For the line (x, h), directions h1, h2 and a shift c, the rows are the lines with base x + (t − c) h1 and direction
  h + (t − c) h2 (rowL), and column a is the line through y_a = x + a h in direction h1 + a h2 with base y_a − c dir
  (colL). If the row tests of the node rows at parameter a pass and g (y_a) is the vote of (h1 + a h2, c) at y_a, then
  g (y_a) is the value at a of the single polynomial rowP ts rowL c (col_decode, by bilin_eq and col_eq).
    LP, len_LP, map_unitL, ev_LP, LP_node, rowL, colL, col_node, col_decode
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBilin

namespace LibAccColDecode
open DetChain LibRing LibPoly LibKumTower LibAccMultiLine LibAccMPLin LibAccAxisPoly LibAccAffBij LibAccIdTest
open LibAccGridVote LibAccRowCol LibAccBilin

variable {R : Type} (F : FFData R)

/-- The implicit line polynomial of f on the line with base b and direction d. -/
def LP (ts : List R) (f : List R → R) (b d : List R) : List R :=
  sumLift F.K 0 ((unitL ts).map (fun q => ((lagB F ts q.1, f (aff F b q.1 d)) : List R × MP R 0)))

theorem len_LP (D : Nat) (ts : List R) (hn : ts.length = D + 1) (f : List R → R) (b d : List R) :
    (LP F ts f b d).length ≤ D + 1 :=
  (deg_sumLift F.K D 0 _ (allD_map (fun q => q ∈ unitL ts) _ _ (fun q _ => ⟨len_lagB F D ts hn q.1, trivial⟩) (unitL ts)
    (allD_of _ (unitL ts) (fun _ h => h)))).1

theorem map_unitL {Y : Type} (G : R → Y) : ∀ ts : List R, (unitL ts).map (fun q => G q.1) = ts.map G
  | [] => rfl
  | t :: ts => congrArg (G t :: ·) (map_unitL G ts)

theorem ev_LP (ts : List R) (f : List R → R) (b d : List R) (s : R) :
    ev F.K (LP F ts f b d) s = corrV F ts (fun u => f (aff F b u d)) s ts := by
  rw [corrV_sumR, ← map_unitL (fun ti => ((lagB F ts ti, f (aff F b ti d)) : List R × MP R 0)) ts]
  exact ((evM_one F _ s).symm.trans (evM_sumLift F.K 0 s [] _))

theorem LP_node (ts : List R) (hd : Dist ts) (f : List R → R) (b d : List R) (tj : R) (hj : tj ∈ ts) :
    ev F.K (LP F ts f b d) tj = f (aff F b tj d) := by
  unfold LP
  exact (evM_one F _ tj).symm.trans ((evM_sumLift F.K 0 tj [] _).trans
    (sumR_delta F ts hd tj hj (fun u => f (aff F b u d)) (unitL ts) (by rw [fst_unitL]; exact hd)
      (by rw [fst_unitL]; exact hj)))

/-- Row t of the grid (shift c). -/
def rowL (ts : List R) (f : List R → R) (x h h1 h2 : List R) (c t : R) : List R :=
  LP F ts f (aff F x (sub F.K t c) h1) (aff F h (sub F.K t c) h2)

/-- Column a of the grid (shift c). -/
def colL (ts : List R) (f : List R → R) (x h h1 h2 : List R) (c a : R) : List R :=
  LP F ts f (aff F (aff F x a h) (F.K.neg c) (aff F h1 a h2)) (aff F h1 a h2)

theorem col_node (ts : List R) (hd : Dist ts) (f : List R → R) (x h h1 h2 : List R) (c a tj : R) (hj : tj ∈ ts)
    (l1 : x.length = h.length) (l2 : x.length = h1.length) (l3 : x.length = h2.length) :
    ev F.K (colL F ts f x h h1 h2 c a) tj =
      f (aff F (aff F x (sub F.K tj c) h1) a (aff F h (sub F.K tj c) h2)) := by
  unfold colL
  rw [LP_node F ts hd f _ _ tj hj]
  have la : (aff F x a h).length = (aff F h1 a h2).length := by rw [len_aff, len_aff, ← l1, ← l3]
  rw [aff_aff F _ _ _ _ la, aff_eqc F _ _ (F.K.add (F.K.neg c) tj) (sub F.K tj c) (by unfold sub; lib_ring),
    bilin_eq F a (sub F.K tj c) x h h1 h2 l1 l2 l3]

/-- **One good column: the decoded value is the row interpolation polynomial.** -/
theorem col_decode (D : Nat) (ts : List R) (hd : Dist ts) (hn : ts.length = D + 1) (f g : List R → R)
    (x h h1 h2 : List R) (l1 : x.length = h.length) (l2 : x.length = h1.length) (l3 : x.length = h2.length) (c a : R)
    (hrow : ∀ tj, tj ∈ ts → testOK F ts f (aff F x (sub F.K tj c) h1) (aff F h (sub F.K tj c) h2) a = true)
    (hg : g (aff F x a h) = vote F ts f (aff F x a h) (aff F h1 a h2) c) :
    g (aff F x a h) = ev F.K (rowP F ts (rowL F ts f x h h1 h2 c) c) a := by
  rw [hg]
  have hv : vote F ts f (aff F x a h) (aff F h1 a h2) c = ev F.K (colL F ts f x h h1 h2 c a) c := by
    unfold vote colL; rw [ev_LP]
  rw [hv, col_eq F D ts hd hn (rowL F ts f x h h1 h2 c) (colL F ts f x h h1 h2 c)
    (fun s => len_LP F D ts hn f _ _) a (fun tj hj => by
      rw [col_node F ts hd f x h h1 h2 c a tj hj l1 l2 l3]
      unfold rowL
      rw [ev_LP]
      exact (testOK_eq F ts f _ _ a (hrow tj hj)).symm) c,
    rowP_ev F D ts hd hn]

end LibAccColDecode

#print axioms LibAccColDecode.len_LP
#print axioms LibAccColDecode.map_unitL
#print axioms LibAccColDecode.ev_LP
#print axioms LibAccColDecode.LP_node
#print axioms LibAccColDecode.col_node
#print axioms LibAccColDecode.col_decode
