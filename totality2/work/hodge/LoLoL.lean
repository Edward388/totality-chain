/-
  hodge/LoLoL.lean — HODGE goal HC-T1c-f2c (xiv) (uniform injectivity, lower/lower, the limit): for e > 0 put
  δ = e^2/(16·136). If the lines of the simplex maps sigMap s t, sigMap s' t' of two lower simplices (through the
  south pole 5) make an angle <= δ in the limit (Open.HodgeF.AngleLe, sequences constant here), then at one index
  the angle is <= 2δ, D = e/4 has D^2 = 68·2δ, and hodge/LoLoA.lo_lo gives points of |K| within 4D = e.
    all_lo, south_lo      lower simplices have south = true (a Boolean check over the list)
    sig_lo                the value of sigMap at an index on a lower simplex
    c4, c136, q4_c4, c136_one, bound4, hdf   the constants
    lo_lo_lim             the statement
  Lean 4 core plus hodge/LoLoA, hodge/UpUpL, hodge/UpPick. Proofs by hand.
-/
import hodge.LoLoA
import hodge.UpUpL
import hodge.UpPick

namespace LoLoL
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox QBle LibRing QAbs KPtUp P1OctC1

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

theorem all_lo : LoLoA.loS.all south = true := rfl

theorem south_lo (s : Simp) (hs : s ∈ LoLoA.loS) : south s = true :=
  UpUpL.mem_all south LoLoA.loS s all_lo hs

theorem sig_lo (s : Simp) (hs : s ∈ LoLoA.loS) (t : List Q) (n : Nat) :
    (sigMap s t).map (fun c => c n) = loL (qOf s t) (mOf s t) := by
  show ((cond (south s) (loL (qOf s t) (mOf s t)) (P1OctMap.upL (qOf s t) (mOf s t))).map cst).map (fun c => c n) = _
  rw [south_lo s hs]
  all_goals rfl

/-- 1/4. -/
def c4 : Q := normQ 1 4 (Nat.succ_le_succ (Nat.zero_le 3))
/-- 1/136. -/
def c136 : Q := normQ 1 136 (Nat.succ_le_succ (Nat.zero_le 135))

theorem q4_c4 : M q4 c4 = ratR.one := rfl

set_option maxRecDepth 20000 in
theorem c136_one : M (A (A (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2) (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2)) (A (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2) (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2))) c136 = ratR.one := rfl

theorem c4_pos : PosQ c4 := QAbs.pos_of _ ⟨1, rfl⟩ (LoGlue.ne_zero_num c4 0 rfl)
set_option maxRecDepth 20000 in
theorem c136_pos : PosQ c136 := QAbs.pos_of _ ⟨1, rfl⟩ (LoGlue.ne_zero_num c136 0 rfl)

theorem bound4 (e : Q) : A (A (M e c4) (M e c4)) (A (M e c4) (M e c4)) = e := by
  have e1 : A (A (M e c4) (M e c4)) (A (M e c4) (M e c4)) = M e (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) c4) := by
    lib_ring
  rw [e1, f4v, q4_c4]
  lib_ring

theorem hdf (e : Q) : ratPos.nn (A (M (M e c4) (M e c4)) (N (M (A (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2) (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2))
    (A (M (M (M e e) (M c4 c4)) c136) (M (M (M e e) (M c4 c4)) c136))))) := by
  have e1 : A (M (M e c4) (M e c4)) (N (M (A (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2) (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2))
      (A (M (M (M e e) (M c4 c4)) c136) (M (M (M e e) (M c4 c4)) c136))))
      = M (M (M e e) (M c4 c4)) (A ratR.one (N (M (A (A (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2) (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2)) (A (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2) (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2))) c136))) := by
    lib_ring
  rw [e1, c136_one]
  exact LoPolar.nn_eq _ ratR.zero (by lib_ring) nn_z

/-- **Lower/lower injectivity in the limit.** -/
theorem lo_lo_lim (e : Q) (he : PosQ e) : ∃ δ, PosQ δ ∧ ∀ s s' t t', s ∈ LoLoA.loS → s' ∈ LoLoA.loS →
    InSimplex (s.length - 1) t → InSimplex (s'.length - 1) t' →
    AngleLe (sigMap s t) (sigMap s' t') δ → CloseL (kPoint 6 s t) (kPoint 6 s' t') e := by
  have hδ : PosQ (M (M (M e e) (M c4 c4)) c136) :=
    UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ he he) (UpPick.pos_mul2 _ _ c4_pos c4_pos)) c136_pos
  refine ⟨M (M (M e e) (M c4 c4)) c136, hδ, ?_⟩
  intro s s' t t' hs hs' ht ht' hA
  obtain ⟨N0, hN⟩ := hA (M (M (M e e) (M c4 c4)) c136) hδ
  have h1 := hN N0 (Nat.le_refl N0)
  rw [sig_lo s hs t N0, sig_lo s' hs' t' N0] at h1
  have hd : ratPos.nn (M (M (M e e) (M c4 c4)) c136) := TriangPt0.nn_of_pos _ hδ
  have hD : ratPos.nn (M e c4) := ratPos.nn_mul _ _ (TriangPt0.nn_of_pos _ he) ⟨1, rfl⟩
  have c := LoLoA.lo_lo s s' hs hs' t t' ht ht' _ (M e c4) (ratPos.nn_add _ _ hd hd) hD (hdf e) h1
  rw [bound4] at c
  exact c

end LoLoL

#print axioms LoLoL.all_lo
#print axioms LoLoL.south_lo
#print axioms LoLoL.sig_lo
#print axioms LoLoL.c4
#print axioms LoLoL.c136
#print axioms LoLoL.q4_c4
#print axioms LoLoL.c136_one
#print axioms LoLoL.c4_pos
#print axioms LoLoL.c136_pos
#print axioms LoLoL.bound4
#print axioms LoLoL.hdf
#print axioms LoLoL.lo_lo_lim
