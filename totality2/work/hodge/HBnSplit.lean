/-
  hodge/HBnSplit.lean — HODGE cell HB-n, step HB-n.1 split in two (hodge/HBnDup.Pseudo2R): on a shell triangulation T
  of a smooth projective X of complex dimension n, a (2n - 1)-simplex f of T lies in
    Face2Ge   at least two distinct 2n-simplices (X has no boundary: the onto clause covers both sides of f), and
    Face2Le   at most two distinct 2n-simplices (the injectivity clause: three 2n-simplices through f would make
              points of |K| far apart with projectively close images, real dimension 2n near the interior of f).
  pseudo2R_of: Face2Ge and Face2Le give Pseudo2R.
  Lean 4 core plus hodge/HBnDup. Proofs by hand.
-/
import hodge.HBnDup

namespace HBnSplit
open Open.HodgeF LibRat Open.RQ HBnStmt5 HBnDup

/-- At least two distinct 2n-simplices contain each (2n - 1)-simplex. -/
def Face2Ge : Prop :=
  ∀ (N n : Nat) (eqs : List CPoly), SmoothProj N n eqs → ∀ T : Triang, IsTriangS N eqs T →
    ∀ f, f ∈ T.K → f.length = 2 * n →
      ∃ s1 s2, s1 ≠ s2 ∧ s1 ∈ T.K ∧ s2 ∈ T.K ∧ CoFace (2 * n) f s1 ∧ CoFace (2 * n) f s2

/-- At most two distinct 2n-simplices contain each (2n - 1)-simplex. -/
def Face2Le : Prop :=
  ∀ (N n : Nat) (eqs : List CPoly), SmoothProj N n eqs → ∀ T : Triang, IsTriangS N eqs T →
    ∀ f, f ∈ T.K → f.length = 2 * n → ∀ s1 s2 s, s1 ≠ s2 → s1 ∈ T.K → s2 ∈ T.K → s ∈ T.K →
      CoFace (2 * n) f s1 → CoFace (2 * n) f s2 → CoFace (2 * n) f s → s = s1 ∨ s = s2

/-- **The two halves give Pseudo2R.** -/
theorem pseudo2R_of (hg : Face2Ge) (hl : Face2Le) : Pseudo2R := by
  intro N n eqs hX T hT f hf hlen
  obtain ⟨s1, s2, hne, h1, h2, c1, c2⟩ := hg N n eqs hX T hT f hf hlen
  exact ⟨s1, s2, hne, h1, h2, c1, c2, fun s hs cs => hl N n eqs hX T hT f hf hlen s1 s2 s hne h1 h2 hs c1 c2 cs⟩

end HBnSplit

#print axioms HBnSplit.Face2Ge
#print axioms HBnSplit.Face2Le
#print axioms HBnSplit.pseudo2R_of
