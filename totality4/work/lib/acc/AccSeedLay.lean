/-
  lib/acc/AccSeedLay.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): one seed's
  layers (AccDepthSeed.Lay: gates, prime k + 1, seed tuple) as generic layers (AccFoldGen.LayG), with the approximate
  circuit values of AccFoldA (valsTA, exact at good seeds) as the points; they read their values (AccFoldA.gQ_valA), with
  no seed condition.
    toG v T          (gs, k, s) ↦ (k + 1, 0, gQ k gs s, values of the layer below)
    reads_toG        StatT T ⇒ Reads (values of the top layer) (toG v T)
    botG_toG         the bottom point is the input point ptL v
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFoldAuto

namespace LibAccSeedLay
open LibAccEvalI LibAccBMod LibAccDepthSeed LibAccFoldA LibAccFoldGen LibAccWirePol

def toG (v : List Bool) : List Lay → List LayG
  | [] => []
  | (gs, k, s) :: T => (k + 1, 0, gQ k gs s, ptL (valsTA v T)) :: toG v T

/-- **One seed's layers read the approximate circuit values.** -/
theorem reads_toG (v : List Bool) : ∀ T : List Lay, StatT T → Reads (ptL (valsTA v T)) (toG v T)
  | [], _ => trivial
  | (gs, k, s) :: T, ⟨⟨hk, hp, hg⟩, hT⟩ =>
    ⟨Nat.zero_lt_succ k, fun i => ⟨gQ_valA hk hp gs s (valsTA v T) hg i, ptL_01 _ i⟩, reads_toG v T hT⟩

theorem botG_toG (v : List Bool) : ∀ (T : List Lay) (w : Nat → Int), w = ptL (valsTA v T) → botG w (toG v T) = ptL v
  | [], _, e => e
  | (_, _, _) :: T, _, _ => botG_toG v T _ rfl

end LibAccSeedLay

#print axioms LibAccSeedLay.reads_toG
#print axioms LibAccSeedLay.botG_toG
