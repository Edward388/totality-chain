/-
  hodge/PointTri.lean — HODGE HB-0 (the point variety is an algebraic 0-cycle): for a point p of X (length N + 1,
  Cauchy coordinates, a nonzero coordinate, on the equations of X), the one-vertex complex ptT p is a shell
  triangulation of the point variety ptEqs eqs p (IsTriangS), so the point data pointZ eqs p is AlgCycle5 of X in
  degree 0.
    pt_smoothN   the constant simplex at a point of X is C¹ in ℂᴺ⁺¹
    pt_c2N       the simplex clause of IsTriang for ptT p
    pt_c4N       the onto clause (hodge/PointOnto.onto_pt)
    triangS_pt   IsTriangS N (ptEqs eqs p) (ptT p)
    pointZ       the point data: equations ptEqs eqs p, the one-vertex complex, the top simplex [0] with sign +
    point_alg    AlgCycle5 N eqs 0 (pointZ eqs p)
  The other clauses of IsTriang do not depend on N and are those of hodge/TriangPt0.
  Lean 4 core plus hodge/PointOnto, hodge/PointAlg. Proofs by hand.
-/
import hodge.PointOnto
import hodge.PointAlg

namespace PointTri
open Open.HodgeF LibRat Open.RQ PointEqs

/-- **The constant simplex at a point of X is C¹.** -/
theorem pt_smoothN (N : Nat) (eqs : List CPoly) (z : List CR) (hz : PtX N eqs z) :
    IsSmooth N ⟨0, fun _ => z, fun _ _ => z⟩ :=
  ⟨⟨fun _ _ => ⟨hz.1, hz.2.1⟩, fun e he => ⟨e, he, fun _ _ _ _ _ => ⟨rfl, fun _ _ => TriangPt0.distc_self _ e⟩⟩⟩,
   fun b hb => absurd hb (Nat.not_lt_zero b),
   fun e he => ⟨e, he, fun _ b _ hb => absurd hb (Nat.not_lt_zero b)⟩⟩

/-- **The simplex clause for the one-vertex complex.** -/
theorem pt_c2N (N : Nat) (eqs : List CPoly) (z : List CR) (hz : PtX N eqs z) :
    ∀ s, s ∈ (TriangPt0.ptT z).K → ((TriangPt0.ptT z).sig s).d + 1 = s.length ∧
      IsSmooth N ((TriangPt0.ptT z).sig s) ∧
      ∀ t, InSimplex ((TriangPt0.ptT z).sig s).d t → PtX N eqs (((TriangPt0.ptT z).sig s).map t) := by
  intro s hs
  rw [TriangPt0.mem1 hs]
  exact ⟨rfl, pt_smoothN N eqs z hz, fun _ _ => hz⟩

/-- **The onto clause: every point of the point variety is at angle at most e from p.** -/
theorem pt_c4N (d : Nat) (eqs : List CPoly) (p : List CR) (hp : PtX d (ptEqs eqs p) p) :
    ∀ z, PtX d (ptEqs eqs p) z → ∀ e, PosQ e → ∃ s t, s ∈ (TriangPt0.ptT p).K ∧
      InSimplex ((TriangPt0.ptT p).sig s).d t ∧ AngleLe z (((TriangPt0.ptT p).sig s).map t) e := by
  intro z hz e he
  obtain ⟨cp, hcp, hnp⟩ := hp.2.2.1
  have ha : AngleLe z p e := PointOnto.onto_pt d eqs p cp hcp hnp z hz (hp.1.trans hz.1.symm) e he
  exact ⟨[0], [], List.Mem.head _, TriangPt0.ins0, ha⟩

/-- **The one-vertex complex is a shell triangulation of the point variety.** -/
theorem triangS_pt (d : Nat) (eqs : List CPoly) (p : List CR) (hp : PtX d (ptEqs eqs p) p) :
    IsTriangS d (ptEqs eqs p) (TriangPt0.ptT p) := by
  refine ⟨⟨⟨TriangPt0.pt_c0a p, TriangPt0.pt_c0b p⟩, TriangPt0.pt_c1 p, pt_c2N d (ptEqs eqs p) p hp,
    TriangPt0.pt_c3 p, pt_c4N d eqs p hp, TriangPt0.pt_c5 p⟩, fun s hs => ?_⟩
  rw [TriangPt0.mem1 hs]
  obtain ⟨c, hc, hne⟩ := hp.2.2.1
  exact PointShell.shell_pt p c hc hne

/-- The point data of p: the point variety, the one-vertex complex, the top simplex [0] with sign +. -/
def pointZ (eqs : List CPoly) (p : List CR) : ZData := ⟨ptEqs eqs p, TriangPt0.ptT p, [(([0] : Simp), true)]⟩

/-- **A point of X is an algebraic 0-cycle of X.** -/
theorem point_alg (N : Nat) (eqs : List CPoly) (p : List CR) (hok : ∀ f, f ∈ eqs → EqOK f)
    (hl : p.length = N + 1) (hc : ∀ c, c ∈ p → CauchyC c) (hnz : ∃ c, c ∈ p ∧ NeZeroC c)
    (he : ∀ f, f ∈ eqs → EqC (evalC f p) zeroC) : AlgCycle5 N eqs 0 (pointZ eqs p) :=
  PointAlg.pt_alg N eqs (pointZ eqs p) (ptEqs_sub eqs p) (ptEqs_ok eqs p hok hc)
    (triangS_pt N eqs p (PointPtX.ptx N eqs p hl hc hnz he)) rfl rfl rfl

end PointTri

#print axioms PointTri.pt_smoothN
#print axioms PointTri.pt_c2N
#print axioms PointTri.pt_c4N
#print axioms PointTri.triangS_pt
#print axioms PointTri.pointZ
#print axioms PointTri.point_alg
