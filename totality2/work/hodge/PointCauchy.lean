/-
  hodge/PointCauchy.lean — HODGE HB-0: nets of 0-chains are Cauchy. Over a 0-simplex σ the net is constant in the
  grid and equal to the pulled-back form at the point, a finite sum of coefficients; these are Cauchy when σ stays
  in a shell and the coefficients are uniformly continuous on shells (ContCoefS, through hodge/CoefOKS). A finite
  combination of such nets (chainNet of a 0-chain) is then Cauchy in both indices.
    cauchy_congr   a sequence pointwise equal to a Cauchy one is Cauchy
    pull_pt        over a 0-simplex, pullTerm σ τ [] n = CoefUnif.coefSeq σ τ [] n
    form_cauchy    the pulled-back form at the point is Cauchy (shell and ContCoefS)
    net_pt         intNet σ ω k n = pullForm σ ω [] n for a 0-simplex
    nthD_prop      a property of zeroNet and of every mapped net holds for every entry
    nthD_mapk      entries of a mapped net list agree at two grids when the nets do
    comb_row       a combination of nets with Cauchy k-rows has a Cauchy k-row
    comb_k         a combination of nets agrees in two grids when its nets do
    map_k, comb_chain, chain_k   the net of a 0-chain is the same in every grid
    chain_cauchy   NetCauchy (chainNet T γ ω) when every simplex of γ is a 0-simplex with Cauchy form at its point
  Lean 4 core plus hodge/CoefOKS, hodge/CauchyFold, hodge/PointNet, hodge/DetScale, hodge/CornerSum, hodge/PointPtX.
  Proofs by hand.
-/
import hodge.CoefOKS
import hodge.CauchyFold
import hodge.PointNet
import hodge.DetScale
import hodge.CornerSum
import hodge.PointPtX
import hodge.TriangPt0
import stmt.hodgef.Hdg3

namespace PointCauchy
open Open.HodgeF LibRat Open.RQ

theorem cauchy_congr (z w : CR) (h : ∀ n, z n = w n) (hz : CauchyC z) : CauchyC w := fun e he => by
  obtain ⟨N0, hN⟩ := hz e he
  exact ⟨N0, fun m n hm hn => by rw [← h m, ← h n]; exact hN m n hm hn⟩

/-- **Over a 0-simplex a pulled-back term is the coefficient at the point.** -/
theorem pull_pt (σ : SSimplex) (τ : FTerm) (n : Nat) (hd : σ.d = 0) : pullTerm σ τ [] n = CoefUnif.coefSeq σ τ [] n := by
  unfold pullTerm
  rw [hd]
  exact PointPtX.gmul_one _

/-- **The pulled-back form at the point of a 0-simplex in a shell is Cauchy.** -/
theorem form_cauchy (σ : SSimplex) (ω : Form) (Nn : Nat) (hd : σ.d = 0) (hm : UnifCont σ.d Nn σ.map)
    (hsh : ShellOn σ) (hco : ContCoefS Nn ω) : CauchyC (fun n => pullForm σ ω [] n) := by
  have hin : InSimplex σ.d [] := hd ▸ TriangPt0.ins0
  have hc : ∀ τ, τ ∈ ω → CauchyC (fun n => pullTerm σ τ [] n) := fun τ hτ =>
    cauchy_congr (CoefUnif.coefSeq σ τ []) _ (fun n => (pull_pt σ τ n hd).symm)
      (((CoefOKS.coef_oks σ τ Nn hm hsh (hco τ hτ)).1 [] hin).2 (CoefUnif.coefSeq σ τ []) (List.Mem.head _))
  exact CauchyFold.cauchy_fold (fun τ n => pullTerm σ τ [] n) ω (fun _ => gzero) (P1OctPt.cauchy_cst gzero) hc

/-- **The net of a 0-simplex is the pulled-back form at its point, in every grid.** -/
theorem net_pt (σ : SSimplex) (ω : Form) (k n : Nat) (hd : σ.d = 0) : intNet σ ω k n = pullForm σ ω [] n := by
  rw [HB0Net.net0 σ ω k n hd, CornerSum.zero_gadd]
  exact DetScale.gone_mul _

theorem nthD_prop {α : Type} (P : CNet → Prop) (g : α → CNet) (h0 : P zeroNet) :
    ∀ (l : List α), (∀ e, e ∈ l → P (g e)) → ∀ i, P (nthD (l.map g) i zeroNet)
  | [], _, _ => h0
  | a :: _, h, 0 => h a (List.Mem.head _)
  | _ :: l, h, i + 1 => nthD_prop P g h0 l (fun e he => h e (List.Mem.tail _ he)) i

theorem nthD_mapk {α : Type} (g : α → CNet) (k1 k2 n : Nat) :
    ∀ (l : List α), (∀ e, e ∈ l → g e k1 n = g e k2 n) → ∀ i, nthD (l.map g) i zeroNet k1 n = nthD (l.map g) i zeroNet k2 n
  | [], _, _ => rfl
  | a :: _, h, 0 => h a (List.Mem.head _)
  | _ :: l, h, i + 1 => nthD_mapk g k1 k2 n l (fun e he => h e (List.Mem.tail _ he)) i

/-- **A combination of nets whose k-rows are Cauchy has a Cauchy k-row.** -/
theorem comb_row (cs : List GQ) (Is : List CNet) (k : Nat) (hI : ∀ i, CauchyC (nthD Is i zeroNet k)) :
    CauchyC (netComb cs Is k) :=
  CauchyFold.cauchy_fold (fun i n => gmul (nthD cs i gzero) (nthD Is i zeroNet k n)) (List.range cs.length)
    (P1OctMap.cst gzero) (P1OctPt.cauchy_cst gzero)
    (fun i _ => CauchyFold.cauchy_cmul (nthD cs i gzero) (nthD Is i zeroNet k) (hI i))

/-- **A combination of nets is the same in two grids when its nets are.** -/
theorem comb_k (cs : List GQ) (Is : List CNet) (k1 k2 n : Nat)
    (h : ∀ i, nthD Is i zeroNet k1 n = nthD Is i zeroNet k2 n) : netComb cs Is k1 n = netComb cs Is k2 n := by
  unfold netComb
  exact PointNet.foldl_congr _ _ (fun s i => by rw [h i]) _ gzero

/-- The combination behind the net of a 0-chain is the same in every grid. -/
theorem map_k (T : Triang) (γ : Chain) (ω : Form) (hd : ∀ e, e ∈ γ → (T.sig e.1).d = 0) (k1 k2 n : Nat) :
    netComb (γ.map (fun e => (e.2, zeroQ))) (γ.map (fun e => intNet (T.sig e.1) ω)) k1 n
      = netComb (γ.map (fun e => (e.2, zeroQ))) (γ.map (fun e => intNet (T.sig e.1) ω)) k2 n :=
  comb_k _ _ k1 k2 n
    (@nthD_mapk (Simp × Q) (fun e => intNet (T.sig e.1) ω) k1 k2 n γ (fun (e : Simp × Q) he =>
      (net_pt (T.sig e.1) ω k1 n (hd e he)).trans (net_pt (T.sig e.1) ω k2 n (hd e he)).symm))

/-- The net of a 0-chain is its combination. -/
theorem comb_chain (T : Triang) (γ : Chain) (ω : Form) (k1 k2 n : Nat)
    (h : netComb (γ.map (fun e => (e.2, zeroQ))) (γ.map (fun e => intNet (T.sig e.1) ω)) k1 n
      = netComb (γ.map (fun e => (e.2, zeroQ))) (γ.map (fun e => intNet (T.sig e.1) ω)) k2 n) :
    chainNet T γ ω k1 n = chainNet T γ ω k2 n := h

/-- **The net of a 0-chain is the same in every grid.** -/
theorem chain_k (T : Triang) (γ : Chain) (ω : Form) (hd : ∀ e, e ∈ γ → (T.sig e.1).d = 0) (k1 k2 n : Nat) :
    chainNet T γ ω k1 n = chainNet T γ ω k2 n :=
  comb_chain T γ ω k1 k2 n (map_k T γ ω hd k1 k2 n)

/-- **The net of a 0-chain is Cauchy when the form is Cauchy at each of its points.** -/
theorem chain_cauchy (T : Triang) (γ : Chain) (ω : Form) (hd : ∀ e, e ∈ γ → (T.sig e.1).d = 0)
    (hc : ∀ e, e ∈ γ → CauchyC (fun n => pullForm (T.sig e.1) ω [] n)) : NetCauchy (chainNet T γ ω) := by
  refine ⟨fun k _ => ?_, fun e _ => ⟨1, Nat.zero_lt_one, fun k1 k2 _ _ η _ => ⟨0, fun n _ => ?_⟩⟩⟩
  · have hrow : ∀ e, e ∈ γ → CauchyC (intNet (T.sig e.1) ω k) := fun e he =>
      cauchy_congr (fun n => pullForm (T.sig e.1) ω [] n) (intNet (T.sig e.1) ω k)
        (fun n => (net_pt (T.sig e.1) ω k n (hd e he)).symm) (hc e he)
    have hz : CauchyC (zeroNet k) := P1OctPt.cauchy_cst gzero
    have hI : ∀ i, CauchyC (nthD (γ.map (fun e => intNet (T.sig e.1) ω)) i zeroNet k) :=
      @nthD_prop (Simp × Q) (fun I => CauchyC (I k)) (fun e => intNet (T.sig e.1) ω) hz γ hrow
    unfold chainNet
    exact comb_row _ _ k hI
  · have hk : chainNet T γ ω k1 n = chainNet T γ ω k2 n := chain_k T γ ω hd k1 k2 n
    show leQ (gnorm2 (gsub (chainNet T γ ω k1 n) _)) (mulQ (addQ e η) (addQ e η))
    rw [hk, TriangPt0.gsub_self, TriangPt0.gnorm2_zero]
    exact TriangPt0.le_zero_of_nn (ratPos.nn_sq _)

end PointCauchy

#print axioms PointCauchy.cauchy_congr
#print axioms PointCauchy.pull_pt
#print axioms PointCauchy.form_cauchy
#print axioms PointCauchy.net_pt
#print axioms PointCauchy.nthD_prop
#print axioms PointCauchy.nthD_mapk
#print axioms PointCauchy.comb_row
#print axioms PointCauchy.comb_k
#print axioms PointCauchy.map_k
#print axioms PointCauchy.comb_chain
#print axioms PointCauchy.chain_k
#print axioms PointCauchy.chain_cauchy
