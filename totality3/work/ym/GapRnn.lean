/-
  ym/GapRnn — T45C-g5 step 7: the normalised gap of ym/GapNormN in the language of ym/YMOpen.  The normalised
  centred correlation is the connected correlation of the lattice expectations latSeqG (stmt/clay/WilsonG):
      (1/z³) Γ_a(t) = ⟨w_a w_t⟩_N − ⟨w_a⟩_N ⟨w_t⟩_N,     ⟨F⟩_N = Z_N(F)/Z_N(1),  z = Z_N(1) ≠ 0,
  and a gap inequality that holds at all large orders N becomes RNonneg of the difference sequence, i.e. the
  inequality for the limits N → ∞ (which exist by ym/LatSeqCauchy).
    conn         the connected correlation ⟨F G⟩_N − ⟨F⟩_N ⟨G⟩_N
    i3_gam       (1/z³) Γ = conn
    rnn_eventual 0 ≤ v_n for all large n ⇒ RNonneg v
    gap_rnn      the gap inequality of GapNormN at all large N ⇒ RNonneg (r (conn_b + 2E′) + e − (conn_{b−1} + 2E′))
  Lean 4 core only, no axioms.
-/
import ym.ZNGCauchy
import ym.GapNormN

namespace GapRnn

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap CSCenD

/-- the connected correlation of the normalised lattice expectations -/
def conn (G : GG) (h : MP → Q) (H : Nat) (β : Q) (F F' : MP) (N : Nat) : Q :=
  ratR.add (latSeqG G h H β (mpMul F F') N) (ratR.neg (ratR.mul (latSeqG G h H β F N) (latSeqG G h H β F' N)))

theorem i3_gam (z ms mt c : Q) (hz0 : z ≠ ratR.zero) :
    ratR.mul (NormCen.i3 z) (CSCen.gam z ms mt c) = NormCen.gN z ms mt c := by
  rw [NormCen.gam_norm z ms mt c hz0]
  refine Eq.trans ?_ (NormCen.cube_inv z (NormCen.gN z ms mt c) hz0)
  generalize NormCen.i3 z = j
  generalize NormCen.gN z ms mt c = g
  lib_ring

theorem rnn_eventual (v : Nat → Q) (N0 : Nat) (h : ∀ j, ratO.le ratR.zero (v (N0 + j))) : RNonneg v := by
  intro e he
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨j, hj⟩ := ZNGCauchy.le_dest hn
  have t := h j
  rw [hj] at t
  have he' : ratO.le ratR.zero e := nn_of_eq (by unfold sub; lib_ring) he.1
  have hne : ratO.le (ratR.neg e) ratR.zero :=
    RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring) he')
  exact ratO.le_trans _ _ _ hne t

/-- **the gap inequality for the limits** -/
theorem gap_rnn (G : GG) (h : MP → Q) (K : Nat) (β : Q) (c1 c2 c3 ν d1 d2 d3 a t0 t1 : Nat) (E' r e : Q)
    (hev : ∃ N0, ∀ j, ∀ Nn, Nn = N0 + j →
      ZNG G h (K + 1) β (mpC oneQ) Nn ≠ ratR.zero ∧
      ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (Gc G h K β Nn c1 c2 c3 ν d1 d2 d3 a t0))
          (ratR.add E' E'))
        (ratR.add (ratR.mul r (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn))
          (Gc G h K β Nn c1 c2 c3 ν d1 d2 d3 a t1)) (ratR.add E' E'))) e)) :
    RNonneg (fun N => ratR.add (ratR.add (ratR.mul r (ratR.add
        (conn G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) t1 c1 c2 c3 ν d1 d2 d3) N)
        (ratR.add E' E'))) e)
      (ratR.neg (ratR.add (conn G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) t0 c1 c2 c3 ν d1 d2 d3) N)
        (ratR.add E' E')))) := by
  obtain ⟨N0, hN0⟩ := hev
  refine rnn_eventual _ N0 (fun j => ?_)
  obtain ⟨hz, g⟩ := hN0 j (N0 + j) rfl
  unfold Gc at g
  rw [i3_gam _ _ _ _ hz, i3_gam _ _ _ _ hz] at g
  have d := TMZ.nn_sub_of_le ratR ratO _ _ g
  exact d

end GapRnn

#print axioms GapRnn.i3_gam
#print axioms GapRnn.rnn_eventual
#print axioms GapRnn.gap_rnn
