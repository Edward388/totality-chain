/-
  hodge/LoUpL.lean — HODGE goal HC-T1c-f2c (xviii) (uniform injectivity, lower/upper, the limit): the order of the
  two simplices in hodge/UpLoL.up_lo_lim does not matter: the fixed-index angle of two lines in C^2 is symmetric
  (the two wedge terms exchange and gmul commutes), and closeness of two points of the same length is symmetric.
    gmul_comm     z w = w z in Q[i]
    ang_symm      AngleLeN [z0, z1] [w0, w1] f gives AngleLeN [w0, w1] [z0, z1] f
    close_symm    CloseL s t d gives CloseL t s d when s, t have the same length
    lo_up_lim     the statement (s lower, s' upper)
  Lean 4 core plus hodge/UpLoL, hodge/AngW2, hodge/LoPair. Proofs by hand.
-/
import hodge.UpLoL
import hodge.AngW2
import hodge.LoPair

namespace LoUpL
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox QBle LibRing QAbs KPtUp P1OctC1 AngleW

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem gmul_comm (a b : GQ) : gmul a b = gmul b a := by
  show (A (M a.1 b.1) (N (M a.2 b.2)), A (M a.1 b.2) (M a.2 b.1)) = (A (M b.1 a.1) (N (M b.2 a.2)), A (M b.1 a.2) (M b.2 a.1))
  have e1 : A (M a.1 b.1) (N (M a.2 b.2)) = A (M b.1 a.1) (N (M b.2 a.2)) := by lib_ring
  have e2 : A (M a.1 b.2) (M a.2 b.1) = A (M b.1 a.2) (M b.2 a.1) := by lib_ring
  rw [e1, e2]

/-- **The fixed-index angle in C^2 is symmetric.** -/
theorem ang_symm (z0 z1 w0 w1 : GQ) (f : Q) (h : AngleLeN [z0, z1] [w0, w1] f) : AngleLeN [w0, w1] [z0, z1] f := by
  have h' : ratPos.nn (A (M (M f f) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))
      (A (A ratR.zero (gnorm2 w0)) (gnorm2 w1))))
      (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul z0 w0) (gmul z0 w0))))
        (gnorm2 (gsub (gmul z0 w1) (gmul z1 w0))))
        (gnorm2 (gsub (gmul z1 w0) (gmul z0 w1)))) (gnorm2 (gsub (gmul z1 w1) (gmul z1 w1)))))) :=
    QLe.nn_sub_of_le h
  have g : ratPos.nn (A (M (M f f) (M (A (A ratR.zero (gnorm2 w0)) (gnorm2 w1))
      (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))))
      (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul w0 z0) (gmul w0 z0))))
        (gnorm2 (gsub (gmul w0 z1) (gmul w1 z0))))
        (gnorm2 (gsub (gmul w1 z0) (gmul w0 z1)))) (gnorm2 (gsub (gmul w1 z1) (gmul w1 z1)))))) := by
    rw [zsq (gmul w0 z0), zsq (gmul w1 z1), gmul_comm w0 z1, gmul_comm w1 z0]
    rw [zsq (gmul z0 w0), zsq (gmul z1 w1)] at h'
    exact PpLip.nn_eq (by lib_ring) h'
  exact QLe.le_of_nn_sub g

/-- **Closeness is symmetric.** -/
theorem close_symm (s t : List Q) (d : Q) (hl : s.length = t.length) (h : CloseL s t d) : CloseL t s d := by
  intro i hi
  have x := h i (by rw [hl]; exact hi)
  have e : absQ (subQ (nthD t i zeroQ) (nthD s i zeroQ)) = absQ (subQ (nthD s i zeroQ) (nthD t i zeroQ)) :=
    LoPair.abs_swap _ _
  rw [e]
  exact x

theorem kp_len (s : Simp) (t : List Q) : (kPoint 6 s t).length = 6 := rfl

/-- **Lower/upper uniform injectivity in the limit.** -/
theorem lo_up_lim (e : Q) (he : PosQ e) : ∃ δ, PosQ δ ∧ ∀ s s' t t', s ∈ LoLoA.loS → s' ∈ UpUpA.upS →
    InSimplex (s.length - 1) t → InSimplex (s'.length - 1) t' →
    AngleLe (sigMap s t) (sigMap s' t') δ → CloseL (kPoint 6 s t) (kPoint 6 s' t') e := by
  have hδ : PosQ (mulQ (mulQ (mulQ e c16) c16) c16) := de_pos _ (de_pos _ (de_pos e he))
  refine ⟨mulQ (mulQ (mulQ e c16) c16) c16, hδ, ?_⟩
  intro s s' t t' hs hs' ht ht' hA
  obtain ⟨N0, hN⟩ := hA _ hδ
  have h1 := hN N0 (Nat.le_refl N0)
  rw [LoLoL.sig_lo s hs t N0, UpUpL.sig_up s' hs' t' N0] at h1
  have h2 := ang_symm _ _ _ _ _ h1
  have hd : ratPos.nn (mulQ (mulQ (mulQ e c16) c16) c16) := TriangPt0.nn_of_pos _ hδ
  have c := UpLoPair.up_lo s' s hs' hs t' t ht' ht _ (ratPos.nn_add _ _ hd hd) h2
  have c' := close_symm _ _ _ ((kp_len s' t').trans (kp_len s t).symm) c
  exact UpLoL.close_mono _ _ _ _ c' (UpLoL.bound_le e (TriangPt0.nn_of_pos _ he))

end LoUpL

#print axioms LoUpL.gmul_comm
#print axioms LoUpL.ang_symm
#print axioms LoUpL.close_symm
#print axioms LoUpL.kp_len
#print axioms LoUpL.lo_up_lim
