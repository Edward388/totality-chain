/-
  lib/acc/AccRowCol.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3c, step c3c):
  the row-column lemma for two families of univariate polynomials over a finite field (FFData). Rows R t (polynomial
  in s) and columns C s (polynomial in t) each have at most d+1 coefficients. Fix d+1 distinct row nodes nd and let
  Q s t interpolate in t the row values R t_j (s). A column s that agrees with all node rows at s equals Q s
  (col_eq). For every t, Q s t is a polynomial in s with at most d+1 coefficients (rowP, rowP_ev, len_rowP). So if a
  row t0 agrees with good columns at d+1 distinct points, it equals Q (row_eq); and then at any good column s0 the
  row and the column meet: R t0 (s0) = C s0 (t0) (cross).
    Qrc, unitL, fst_unitL, mem_unitL, sumR_swap, len_Qpoly, rowP, rowP_ev, len_rowP, Q_node, col_eq, row_eq, cross
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAffBij

namespace LibAccRowCol
open DetChain LibRing LibPoly LibKumTower LibInterp LibAccMultiLine LibAccMPLin LibAccFFInterp LibAccAxisPoly

variable {R : Type} (F : FFData R)

/-- Interpolation in t of the node row values at s. -/
def Qrc (nd : List R) (Rw : R → List R) (s t : R) : R :=
  ev F.K (interpF F (nd.map (fun tj => (tj, ev F.K (Rw tj) s)))) t

def unitL (nd : List R) : List (R × Unit) := nd.map (fun t => (t, ()))

theorem fst_unitL : ∀ nd : List R, (unitL nd).map Prod.fst = nd
  | [] => rfl
  | t :: nd => congrArg (t :: ·) (fst_unitL nd)

theorem mem_unitL (q : R × Unit) : ∀ nd : List R, q ∈ unitL nd → q.1 ∈ nd
  | [], h => nomatch h
  | t :: nd, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_unitL q nd h2)

theorem sumR_swap (nd : List R) (Rw : R → List R) (G : R → R) (s t : R) : ∀ ps : List (R × Unit),
    (∀ q, q ∈ ps → G q.1 = ev F.K (Rw q.1) s) →
    sumR F.K 0 t [] (ps.map (fun q => ((lagB F nd q.1, G q.1) : List R × MP R 0))) =
      sumR F.K 0 s [] (ps.map (fun q => ((Rw q.1, ev F.K (lagB F nd q.1) t) : List R × MP R 0)))
  | [], _ => rfl
  | q :: ps, h => by
    show F.K.add (F.K.mul (ev F.K (lagB F nd q.1) t) (G q.1)) (sumR F.K 0 t [] (ps.map (fun q => ((lagB F nd q.1, G q.1) : List R × MP R 0)))) =
      F.K.add (F.K.mul (ev F.K (Rw q.1) s) (ev F.K (lagB F nd q.1) t)) (sumR F.K 0 s [] (ps.map (fun q => ((Rw q.1, ev F.K (lagB F nd q.1) t) : List R × MP R 0))))
    rw [h q (List.Mem.head _), sumR_swap nd Rw G s t ps (fun q' hq => h q' (List.Mem.tail _ hq))]
    generalize ev F.K (lagB F nd q.1) t = u
    generalize ev F.K (Rw q.1) s = v
    generalize sumR F.K 0 s [] _ = w
    lib_ring

/-- Row t of Q as a polynomial in s. -/
def rowP (nd : List R) (Rw : R → List R) (t : R) : List R :=
  sumLift F.K 0 ((unitL nd).map (fun q => ((Rw q.1, ev F.K (lagB F nd q.1) t) : List R × MP R 0)))

theorem Q_node (nd : List R) (hd : Dist nd) (Rw : R → List R) (s tj : R) (h : tj ∈ nd) :
    Qrc F nd Rw s tj = ev F.K (Rw tj) s :=
  interpF_ok F _ (by rw [nodes_map]; exact hd) tj _ (mem_map_pair (fun x => ev F.K (Rw x) s) tj nd h)

theorem len_Qpoly (d : Nat) (nd : List R) (hn : nd.length = d + 1) (Rw : R → List R) (s : R) :
    (interpF F (nd.map (fun tj => (tj, ev F.K (Rw tj) s)))).length ≤ d + 1 := by
  have h := len_interpF F (nd.map (fun tj => (tj, ev F.K (Rw tj) s)))
  rw [len_mapP, hn] at h
  exact h

theorem rowP_ev (d : Nat) (nd : List R) (hd : Dist nd) (hn : nd.length = d + 1) (Rw : R → List R) (s t : R) :
    Qrc F nd Rw s t = ev F.K (rowP F nd Rw t) s := by
  have h1 := line_comb F d nd hd hn (fun t => Qrc F nd Rw s t) _ (len_Qpoly F d nd hn Rw s) (fun _ => rfl)
    (unitL nd) (fst_unitL nd) t
  rw [← h1, sumR_swap F nd Rw (fun t => Qrc F nd Rw s t) s t (unitL nd)
    (fun q hq => Q_node F nd hd Rw s q.1 (mem_unitL q nd hq))]
  unfold rowP
  exact (evM_sumLift F.K 0 s [] _).symm.trans (evM_one F _ s)

theorem len_rowP (d : Nat) (nd : List R) (Rw : R → List R) (hR : ∀ t, (Rw t).length ≤ d + 1) (t : R) :
    (rowP F nd Rw t).length ≤ d + 1 :=
  (deg_sumLift F.K d 0 _ (allD_map (fun q => q ∈ unitL nd) _ _ (fun q _ => ⟨hR q.1, trivial⟩) (unitL nd)
    (allD_of _ (unitL nd) (fun _ h => h)))).1

/-- **A column agreeing with all node rows equals the interpolation.** -/
theorem col_eq (d : Nat) (nd : List R) (hd : Dist nd) (hn : nd.length = d + 1) (Rw C : R → List R)
    (hC : ∀ s, (C s).length ≤ d + 1) (s : R) (hs : ∀ tj, tj ∈ nd → ev F.K (Rw tj) s = ev F.K (C s) tj) (t : R) :
    ev F.K (C s) t = Qrc F nd Rw s t := by
  have hws : Dist (nodes (nd.map (fun tj => (tj, ev F.K (Rw tj) s)))) := by rw [nodes_map]; exact hd
  have hl : (nd.map (fun tj => (tj, ev F.K (Rw tj) s))).length = d + 1 := by rw [len_mapP]; exact hn
  exact interpF_unique F _ hws (C s) (by rw [hl]; exact hC s) (fun x y hxy => by
    have r := mem_map_inv (fun tj => ev F.K (Rw tj) s) x y nd hxy
    rw [r.2]; exact (hs x r.1).symm) t

/-- **A row agreeing with Q at d+1 distinct points equals Q.** -/
theorem row_eq (d : Nat) (nd : List R) (hd : Dist nd) (hn : nd.length = d + 1) (Rw : R → List R)
    (hR : ∀ t, (Rw t).length ≤ d + 1) (t : R) (S : List R) (hS : Dist S) (hSn : S.length = d + 1)
    (hag : ∀ s, s ∈ S → ev F.K (Rw t) s = Qrc F nd Rw s t) (s0 : R) :
    ev F.K (Rw t) s0 = Qrc F nd Rw s0 t := by
  let ws := S.map (fun s => (s, ev F.K (Rw t) s))
  have hws : Dist (nodes ws) := by rw [nodes_map]; exact hS
  have hl : ws.length = d + 1 := by rw [len_mapP]; exact hSn
  have h1 := interpF_unique F ws hws (Rw t) (by rw [hl]; exact hR t) (fun x y hxy => by
    have r := mem_map_inv (fun s => ev F.K (Rw t) s) x y S hxy
    rw [r.2]) s0
  have h2 := interpF_unique F ws hws (rowP F nd Rw t) (by rw [hl]; exact len_rowP F d nd Rw hR t) (fun x y hxy => by
    have r := mem_map_inv (fun s => ev F.K (Rw t) s) x y S hxy
    rw [r.2, ← rowP_ev F d nd hd hn Rw x t]; exact (hag x r.1).symm) s0
  rw [h1, ← h2, ← rowP_ev F d nd hd hn Rw s0 t]

/-- **Row-column lemma: a row agreeing with good columns at d+1 points meets every good column.** -/
theorem cross (d : Nat) (nd : List R) (hd : Dist nd) (hn : nd.length = d + 1) (Rw C : R → List R)
    (hR : ∀ t, (Rw t).length ≤ d + 1) (hC : ∀ s, (C s).length ≤ d + 1) (t0 : R) (S : List R) (hS : Dist S)
    (hSn : S.length = d + 1)
    (hgood : ∀ s, s ∈ S → ∀ tj, tj ∈ nd → ev F.K (Rw tj) s = ev F.K (C s) tj)
    (hag : ∀ s, s ∈ S → ev F.K (Rw t0) s = ev F.K (C s) t0)
    (s0 : R) (hs0 : ∀ tj, tj ∈ nd → ev F.K (Rw tj) s0 = ev F.K (C s0) tj) :
    ev F.K (Rw t0) s0 = ev F.K (C s0) t0 := by
  rw [row_eq F d nd hd hn Rw hR t0 S hS hSn (fun s hs => by
    rw [hag s hs]; exact col_eq F d nd hd hn Rw C hC s (hgood s hs) t0) s0]
  exact (col_eq F d nd hd hn Rw C hC s0 hs0 t0).symm

end LibAccRowCol

#print axioms LibAccRowCol.fst_unitL
#print axioms LibAccRowCol.mem_unitL
#print axioms LibAccRowCol.sumR_swap
#print axioms LibAccRowCol.Q_node
#print axioms LibAccRowCol.len_Qpoly
#print axioms LibAccRowCol.rowP_ev
#print axioms LibAccRowCol.len_rowP
#print axioms LibAccRowCol.col_eq
#print axioms LibAccRowCol.row_eq
#print axioms LibAccRowCol.cross
