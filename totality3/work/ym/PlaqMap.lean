/-
  ym/PlaqMap — T45C-g5 step g5-9c, third piece: a plaquette of the small periodic box that does not cross the cut goes
  to the plaquette of the large box with mapped coordinates (ym/BoxMap: c ↦ c for c < H, c ↦ c + 2d for c ≥ H).  The
  statement is an equality of values: evaluating the small plaquette at ρ ∘ phiV is evaluating the large one at ρ, so
  it passes through products and truncated exponentials.  Crossing the cut means that a shifted coordinate is H − 1.
    ev_emb       the link matrix of (t, c, μ) at ρ ∘ phiV is the matrix of the mapped link at ρ
    time_emb     time-like plaquettes (the shifted time is not at the cut)
    space_emb    space-like plaquettes (corners given by their coordinates)
    TP_emb, SP_emb   the six plaquettes at a site whose coordinates are away from the cut
    box_pair     ∫_{H+d} F′ = ∫_H F if F′ has the value of F at ρ ∘ phiV
  Lean 4 core only, no axioms.
-/
import ym.BoxMap
import ym.TransW

namespace PlaqMap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg PlaqEv PlaqRefl TorusRefl LatEv LatPlaq
  WSplit TorusSh BoxMap HaarGenP

/-- the evaluation of the small box induced by an evaluation of the large box -/
def ρE (N H d : Nat) (ρ : Nat → Q) : Nat → Q := fun v => ρ (phiV (2 * N * N) H d v)

/-- **a mapped link** -/
theorem ev_emb (N H d : Nat) (ρ : Nat → Q) (t c1 c2 c3 μ : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (hμ : μ < 4) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρE N H d ρ) (LatPlaq.LM N H t c1 c2 c3 μ) i j =
      evCM ρ (LatPlaq.LM N (H + d) (emb H d t) (emb H d c1) (emb H d c2) (emb H d c3) μ) i j := by
  unfold LatPlaq.LM
  rw [MatEval.ev_cmVar, MatEval.ev_cmVar, ← phi_idx H d t c1 c2 c3 μ h1 h2 h3 hμ]
  generalize idxL H t c1 c2 c3 μ = k
  have m : ∀ r, r < 2 * N * N → ρE N H d ρ (k * (2 * N * N) + r) = ρ (phi H d k * (2 * N * N) + r) := fun r hr =>
    congrArg ρ (phiV_mv (2 * N * N) H d (k + 1) k r (Nat.lt_succ_self k) hr)
  have m0 := m _ (MatEval.coord_lt0 N i j hi hj)
  have m1 := m _ (MatEval.coord_lt1 N i j hi hj)
  exact MatEval.pair_eq m0 m1

/-- **a mapped time-like plaquette** -/
theorem time_emb (N H d : Nat) (ρ : Nat → Q) (t : Nat) (ht : t < 2 * H) (hc : t + 1 ≠ H)
    (c1 c2 c3 d1 d2 d3 ν : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (k1 : d1 < 2 * H) (k2 : d2 < 2 * H) (k3 : d3 < 2 * H) (hν : ν < 4) :
    evP (ρE N H d ρ) (Tq N H t c1 c2 c3 ν d1 d2 d3) =
      evP ρ (Tq N (H + d) (emb H d t) (emb H d c1) (emb H d c2) (emb H d c3) ν (emb H d d1) (emb H d d2) (emb H d d3)) :=
  plaq_same ρ (ρE N H d ρ) N _ _ _ _ _ _ _ _
    (fun i j hi hj => ev_emb N H d ρ t c1 c2 c3 0 h1 h2 h3 (Nat.succ_pos 3) i j hi hj)
    (fun i j hi hj => by
      rw [emb_nxt H d t ht hc]
      exact ev_emb N H d ρ (nxt H t) c1 c2 c3 ν h1 h2 h3 hν i j hi hj)
    (fun i j hi hj => ev_emb N H d ρ t d1 d2 d3 0 k1 k2 k3 (Nat.succ_pos 3) i j hi hj)
    (fun i j hi hj => ev_emb N H d ρ t c1 c2 c3 ν h1 h2 h3 hν i j hi hj)

/-- **a mapped space-like plaquette** -/
theorem space_emb (N H d : Nat) (ρ : Nat → Q) (t μ ν : Nat) (hμ : μ < 4) (hν : ν < 4)
    (c1 c2 c3 p1 p2 p3 q1 q2 q3 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (k1 : p1 < 2 * H) (k2 : p2 < 2 * H) (k3 : p3 < 2 * H) (l1 : q1 < 2 * H) (l2 : q2 < 2 * H) (l3 : q3 < 2 * H) :
    evP (ρE N H d ρ) (Sq N H t c1 c2 c3 μ ν p1 p2 p3 q1 q2 q3) =
      evP ρ (Sq N (H + d) (emb H d t) (emb H d c1) (emb H d c2) (emb H d c3) μ ν (emb H d p1) (emb H d p2) (emb H d p3)
        (emb H d q1) (emb H d q2) (emb H d q3)) :=
  plaq_same ρ (ρE N H d ρ) N _ _ _ _ _ _ _ _
    (fun i j hi hj => ev_emb N H d ρ t c1 c2 c3 μ h1 h2 h3 hμ i j hi hj)
    (fun i j hi hj => ev_emb N H d ρ t p1 p2 p3 ν k1 k2 k3 hν i j hi hj)
    (fun i j hi hj => ev_emb N H d ρ t q1 q2 q3 μ l1 l2 l3 hμ i j hi hj)
    (fun i j hi hj => ev_emb N H d ρ t c1 c2 c3 ν h1 h2 h3 hν i j hi hj)

/-- **the three time-like plaquettes at a site away from the cut** -/
theorem TP_emb (N H d : Nat) (ρ : Nat → Q) (t c1 c2 c3 : Nat) (ht : t < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H)
    (h3 : c3 < 2 * H) (n0 : t + 1 ≠ H) (n1 : c1 + 1 ≠ H) (n2 : c2 + 1 ≠ H) (n3 : c3 + 1 ≠ H) :
    evP (ρE N H d ρ) (TP N H t c1 c2 c3) = evP ρ (TP N (H + d) (emb H d t) (emb H d c1) (emb H d c2) (emb H d c3)) := by
  unfold TP
  rw [ev3, ev3, emb_nxt H d c1 h1 n1, emb_nxt H d c2 h2 n2, emb_nxt H d c3 h3 n3,
    time_emb N H d ρ t ht n0 c1 c2 c3 (nxt H c1) c2 c3 1 h1 h2 h3 (nx H c1 h1) h2 h3 (by decide),
    time_emb N H d ρ t ht n0 c1 c2 c3 c1 (nxt H c2) c3 2 h1 h2 h3 h1 (nx H c2 h2) h3 (by decide),
    time_emb N H d ρ t ht n0 c1 c2 c3 c1 c2 (nxt H c3) 3 h1 h2 h3 h1 h2 (nx H c3 h3) (by decide)]

/-- **the three space-like plaquettes at a site away from the cut** -/
theorem SP_emb (N H d : Nat) (ρ : Nat → Q) (t c1 c2 c3 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H)
    (h3 : c3 < 2 * H) (n1 : c1 + 1 ≠ H) (n2 : c2 + 1 ≠ H) (n3 : c3 + 1 ≠ H) :
    evP (ρE N H d ρ) (SP N H t c1 c2 c3) = evP ρ (SP N (H + d) (emb H d t) (emb H d c1) (emb H d c2) (emb H d c3)) := by
  unfold SP
  rw [ev3, ev3, emb_nxt H d c1 h1 n1, emb_nxt H d c2 h2 n2, emb_nxt H d c3 h3 n3,
    space_emb N H d ρ t 1 2 (by decide) (by decide) c1 c2 c3 (nxt H c1) c2 c3 c1 (nxt H c2) c3
      h1 h2 h3 (nx H c1 h1) h2 h3 h1 (nx H c2 h2) h3,
    space_emb N H d ρ t 1 3 (by decide) (by decide) c1 c2 c3 (nxt H c1) c2 c3 c1 c2 (nxt H c3)
      h1 h2 h3 (nx H c1 h1) h2 h3 h1 h2 (nx H c3 h3),
    space_emb N H d ρ t 2 3 (by decide) (by decide) c1 c2 c3 c1 (nxt H c2) c3 c1 c2 (nxt H c3)
      h1 h2 h3 h1 (nx H c2 h2) h3 h1 h2 (nx H c3 h3)]

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **equal integrals over two boxes**: F lives on the small box, F′ on the large box, and F′ takes at every ρ the
    value of F at the induced evaluation -/
theorem box_pair (H d : Nat) (F F' : MP) (hF : ∀ t, t ∈ F → LinkEmb.InBlk (2 * G.N * G.N) (nLinks H) t.2)
    (e : ∀ ρ, evP ρ F' = evP (ρE G.N H d ρ) F) : integG G h (H + d) F' = integG G h H F := by
  rw [← box_integ G h hh H d F hF]
  exact integG_peq G h hh (H + d) _ _ (fun ρ => by rw [LinkEmb.ev_embP]; exact e ρ)

end

end PlaqMap

#print axioms PlaqMap.ev_emb
#print axioms PlaqMap.time_emb
#print axioms PlaqMap.space_emb
#print axioms PlaqMap.TP_emb
#print axioms PlaqMap.SP_emb
#print axioms PlaqMap.box_pair
