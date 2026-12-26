/-
  hodge/PointSum.lean — HODGE HB-0: the net of a 0-chain is the combination of the nets of its point cycles. For a
  chain γ whose simplices are 0-simplices of T, take for each term (s, q) the point data pointZ eqs p_s of the point
  p_s = σ_s([]) with coefficient q; then the net of γ and the combination of the algebraic nets agree exactly, grid
  by grid, and so are equal as nets (NetEq).
    map_map2      (l.map f).map g = l.map (g ∘ f), by induction
    nthD_mapc     nthD of two mapped net lists agree at (k, n) when the nets agree termwise
    netComb_congr netComb with termwise equal nets
    algNet_pt     the algebraic net of a point is the net of its constant 0-simplex (1 · I + 0)
    ptZs          the point data of a 0-chain
    chain_eq_pt   chainNet T γ ω k n = netComb (coefficients of ptZs) (algebraic nets of ptZs) k n
    chain_neteq   the same as NetEq
  Lean 4 core plus hodge/PointTri, hodge/PointNet, hodge/DetScale, hodge/CornerSum. Proofs by hand.
-/
import hodge.PointTri
import hodge.PointNet
import hodge.DetScale
import hodge.CornerSum

namespace PointSum
open Open.HodgeF LibRat Open.RQ PointEqs

theorem map_map2 {α β γ : Type} (f : α → β) (g : β → γ) : ∀ l : List α, (l.map f).map g = l.map (fun a => g (f a))
  | [] => rfl
  | a :: l => by
    show g (f a) :: (l.map f).map g = g (f a) :: l.map (fun a => g (f a))
    rw [map_map2 f g l]

theorem nthD_mapc {α : Type} (g g' : α → CNet) (k n : Nat) :
    ∀ (l : List α), (∀ e, e ∈ l → g e k n = g' e k n) → ∀ i, nthD (l.map g) i zeroNet k n = nthD (l.map g') i zeroNet k n
  | [], _, _ => rfl
  | a :: _, h, 0 => h a (List.Mem.head _)
  | _ :: l, h, i + 1 => nthD_mapc g g' k n l (fun e he => h e (List.Mem.tail _ he)) i

theorem netComb_congr {α : Type} (cs : List GQ) (g g' : α → CNet) (l : List α) (k n : Nat)
    (h : ∀ e, e ∈ l → g e k n = g' e k n) : netComb cs (l.map g) k n = netComb cs (l.map g') k n := by
  unfold netComb
  exact PointNet.foldl_congr _ _ (fun s i => by rw [nthD_mapc g g' k n l h i]) _ gzero

/-- **The algebraic net of a point is the net of its constant 0-simplex.** -/
theorem algNet_pt (eqs : List CPoly) (p : List CR) (ω : Form) (k n : Nat) :
    algNet (PointTri.pointZ eqs p) ω k n = intNet ((TriangPt0.ptT p).sig [0]) ω k n := by
  show gadd gzero (gmul gone (intNet ((TriangPt0.ptT p).sig [0]) ω k n)) = _
  rw [CornerSum.zero_gadd, DetScale.gone_mul]

/-- The point data of a 0-chain: each term (s, q) gives the point σ_s([]) with coefficient q. -/
def ptZs (eqs : List CPoly) (T : Triang) (γ : Chain) : List (ZData × Q) :=
  γ.map (fun e => (PointTri.pointZ eqs ((T.sig e.1).map []), e.2))

/-- **The net of a 0-chain is the combination of the nets of its point cycles.** -/
theorem chain_eq_pt (eqs : List CPoly) (T : Triang) (γ : Chain) (ω : Form) (k n : Nat)
    (hd : ∀ e, e ∈ γ → (T.sig e.1).d = 0) :
    chainNet T γ ω k n = netComb ((ptZs eqs T γ).map (fun z => (z.2, zeroQ)))
      ((ptZs eqs T γ).map (fun z => algNet z.1 ω)) k n := by
  unfold chainNet ptZs
  rw [map_map2, map_map2]
  exact netComb_congr _ _ _ γ k n (fun e he =>
    (PointNet.intNet0 (T.sig e.1) ((TriangPt0.ptT ((T.sig e.1).map [])).sig [0]) ω k n (hd e he) rfl rfl).trans
      (algNet_pt eqs ((T.sig e.1).map []) ω k n).symm)

/-- **The same as an equality of nets.** -/
theorem chain_neteq (eqs : List CPoly) (T : Triang) (γ : Chain) (ω : Form) (hd : ∀ e, e ∈ γ → (T.sig e.1).d = 0) :
    NetEq (chainNet T γ ω) (netComb ((ptZs eqs T γ).map (fun z => (z.2, zeroQ)))
      ((ptZs eqs T γ).map (fun z => algNet z.1 ω))) := fun e _ => ⟨0, fun k _ η _ => ⟨0, fun n _ => by
  show leQ (gnorm2 (gsub (chainNet T γ ω k n) _)) (mulQ (addQ e η) (addQ e η))
  rw [chain_eq_pt eqs T γ ω k n hd, TriangPt0.gsub_self, TriangPt0.gnorm2_zero]
  exact TriangPt0.le_zero_of_nn (ratPos.nn_sq _)⟩⟩

end PointSum

#print axioms PointSum.map_map2
#print axioms PointSum.nthD_mapc
#print axioms PointSum.netComb_congr
#print axioms PointSum.algNet_pt
#print axioms PointSum.ptZs
#print axioms PointSum.chain_eq_pt
#print axioms PointSum.chain_neteq
