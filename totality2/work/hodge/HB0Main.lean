/-
  hodge/HB0Main.lean — HODGE cell HB-0 closed: the Hodge clause of HodgeConjR5 in degree 0 (HB0Stmt5.HodgeR5m0).
  For a smooth projective X with a shell triangulation T and a rational 0-cycle γ of T, the points of the vertices of
  γ (point varieties pointZ, hodge/PointTri) with the coefficients of γ are algebraic 0-cycles of X, and γ has the same
  class as their combination: the nets agree exactly (hodge/PointSum) and all of them are Cauchy (hodge/PointCauchy).
    mem_map_ex    z ∈ l.map f gives some a ∈ l with z = f a (by induction)
    nthD_mem      nthD l i d ∈ l for i < l.length
    dim0          a 0-simplex of γ has dimension 0 under T
    pt_on         the point of a 0-simplex of γ lies on X
    alg_pt        each point datum of γ is AlgCycle5
    alg_cauchy    the algebraic net of each point datum is Cauchy
    hodge_m0      HodgeR5m0
  Lean 4 core plus hodge/HB0Stmt5, hodge/PointSum, hodge/PointCauchy. Proofs by hand.
-/
import hodge.HB0Stmt5
import hodge.PointSum
import hodge.PointCauchy

namespace HB0Main
open Open.HodgeF LibRat Open.RQ PointEqs

theorem mem_map_ex {α β : Type} (f : α → β) (z : β) : ∀ (l : List α), z ∈ l.map f → ∃ a, a ∈ l ∧ z = f a
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨b, hb, hz⟩ := mem_map_ex f z l h'
      exact ⟨b, List.Mem.tail _ hb, hz⟩

theorem nthD_mem {α : Type} (d : α) : ∀ (l : List α) (i : Nat), i < l.length → nthD l i d ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: l, i + 1, h => List.Mem.tail _ (nthD_mem d l i (Nat.lt_of_succ_lt_succ h))

theorem dim0 (N : Nat) (eqs : List CPoly) (T : Triang) (γ : Chain) (hT : IsTriangS N eqs T) (hγ : ChainOf T.K 0 γ) (e : Simp × Q) (he : e ∈ γ) : (T.sig e.1).d = 0 :=
  Nat.succ.inj (((hT.1.2.2.1 e.1 (hγ e he).1).1).trans (hγ e he).2)

theorem pt_on (N : Nat) (eqs : List CPoly) (T : Triang) (γ : Chain) (hT : IsTriangS N eqs T) (hγ : ChainOf T.K 0 γ) (e : Simp × Q) (he : e ∈ γ) : PtX N eqs ((T.sig e.1).map []) :=
  (hT.1.2.2.1 e.1 (hγ e he).1).2.2 [] ((dim0 N eqs T γ hT hγ e he).symm ▸ TriangPt0.ins0)

theorem alg_pt (N : Nat) (eqs : List CPoly) (T : Triang) (γ : Chain) (hT : IsTriangS N eqs T) (hγ : ChainOf T.K 0 γ) (hok : ∀ f, f ∈ eqs → EqOK f) (z : ZData × Q) (hz : z ∈ PointSum.ptZs eqs T γ) :
    AlgCycle5 N eqs 0 z.1 := by
  obtain ⟨e, he, rfl⟩ := mem_map_ex _ z γ hz
  have hp := pt_on N eqs T γ hT hγ e he
  exact PointTri.point_alg N eqs _ hok hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

theorem form_at (N : Nat) (eqs : List CPoly) (T : Triang) (γ : Chain) (hT : IsTriangS N eqs T) (hγ : ChainOf T.K 0 γ) (ω : Form) (hco : ContCoefS N ω) (e : Simp × Q) (he : e ∈ γ) :
    CauchyC (fun n => pullForm (T.sig e.1) ω [] n) :=
  PointCauchy.form_cauchy (T.sig e.1) ω N (dim0 N eqs T γ hT hγ e he)
    (hT.1.2.2.1 e.1 (hγ e he).1).2.1.1 (hT.2 e.1 (hγ e he).1) hco

theorem alg_cauchy (N : Nat) (eqs : List CPoly) (T : Triang) (γ : Chain) (hT : IsTriangS N eqs T) (hγ : ChainOf T.K 0 γ) (ω : Form) (hco : ContCoefS N ω) (z : ZData × Q) (hz : z ∈ PointSum.ptZs eqs T γ) :
    NetCauchy (algNet z.1 ω) := by
  obtain ⟨e, he, rfl⟩ := mem_map_ex _ z γ hz
  have hd0 := dim0 N eqs T γ hT hγ e he
  have hf := form_at N eqs T γ hT hγ ω hco e he
  show NetCauchy (chainNet (TriangPt0.ptT ((T.sig e.1).map [])) [(([0] : Simp), oneQ)] ω)
  exact PointCauchy.chain_cauchy _ _ ω (fun e' he' => by
      cases he' with
      | head => rfl
      | tail _ h => exact nomatch h)
    (fun e' he' => by
      cases he' with
      | head =>
        exact PointCauchy.cauchy_congr _ _
          (fun n => PointNet.pullForm0 (T.sig e.1) ((TriangPt0.ptT ((T.sig e.1).map [])).sig [0]) ω n hd0 rfl rfl) hf
      | tail _ h => exact nomatch h)

/-- **HB-0: the Hodge clause of HodgeConjR5 holds in degree 0.** -/
theorem hodge_m0 : HB0Stmt5.HodgeR5m0 := by
  intro N n eqs hX T hT γ hγ
  have hc : ChainOf T.K 0 γ := hγ.1.1
  have hok : ∀ f, f ∈ eqs → EqOK f := hX.2.1
  refine ⟨PointSum.ptZs eqs T γ, alg_pt N eqs T γ hT hc hok, fun ω hω _ _ => ⟨?_, fun i hi => ?_, ?_⟩⟩
  · exact PointCauchy.chain_cauchy T γ ω (dim0 N eqs T γ hT hc) (form_at N eqs T γ hT hc ω hω.2.1)
  · exact alg_cauchy N eqs T γ hT hc ω hω.2.1 _ (nthD_mem _ _ i hi)
  · exact PointSum.chain_neteq eqs T γ ω (dim0 N eqs T γ hT hc)

end HB0Main

#print axioms HB0Main.mem_map_ex
#print axioms HB0Main.nthD_mem
#print axioms HB0Main.dim0
#print axioms HB0Main.pt_on
#print axioms HB0Main.alg_pt
#print axioms HB0Main.form_at
#print axioms HB0Main.alg_cauchy
#print axioms HB0Main.hodge_m0
