/-
  ym/TransW — T45C-g5 step b6: the Wilson sum of stmt/clay/WilsonG is invariant under the time translation of the
  periodic box (H = K + 1).  The translation is the reflection machinery of ym/ThetaDep with the exchange list
  cyc (SL H) (2K + 1) of ym/TimeShift and no conjugations: ρS ρ = ρθ N (cyc …) [] ρ moves every link from time t
  to time rho t (c ↦ c + 1, last ↦ 0), which is the neighbour map nxt of the torus.
    ev_sh            the link matrix at ρS is the matrix of the translated link at ρ
    nxt_rho, rn      nxt = rho on the slices, so rho ∘ nxt = nxt ∘ rho
    time_sh, space_sh   the plaquettes at ρS are the translated plaquettes at ρ
    Tv_sh, Sv_sh     the plaquette sums of a slice move to the next slice
    W_sh             evP (ρS ρ) W = evP ρ W
  Lean 4 core only, no axioms.
-/
import ym.WSplit
import ym.MirrorLink
import ym.SumRot
import ym.LinkComm

namespace TransW

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg PlaqEv PlaqRefl TorusRefl LatEv LatPlaq
  WSplit TorusSh TimeShift MirrorLink ThetaEv

/-- the translated evaluation -/
def ρS (N K : Nat) (ρ : Nat → Q) : Nat → Q := ρθ N (cyc (SL (K + 1)) (2 * K + 1)) [] ρ

theorem cyc_ne (K : Nat) : ∀ p, p ∈ cyc (SL (K + 1)) (2 * K + 1) → p.1 ≠ p.2 := fun p hp =>
  SwapBlk.ne_of_lt'' (cyc_ok (SL (K + 1)) (2 * K + 1) (2 * K + 1) (Nat.le_refl _) p hp).1

/-- **a translated link** -/
theorem ev_sh (N K : Nat) (ρ : Nat → Q) (t c1 c2 c3 μ : Nat) (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1))
    (h3 : c3 < 2 * (K + 1)) (hμ : μ < 4) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρS N K ρ) (LatPlaq.LM N (K + 1) t c1 c2 c3 μ) i j = evCM ρ (LatPlaq.LM N (K + 1) (rho (2 * K + 1) t) c1 c2 c3 μ) i j := by
  unfold LatPlaq.LM
  have h := ev_link_out N (cyc (SL (K + 1)) (2 * K + 1)) [] (cyc_ne K) ρ (idxL (K + 1) t c1 c2 c3 μ)
    (fun b hb => nomatch hb) i j hi hj
  rw [shift_link (K + 1) (2 * K + 1) t c1 c2 c3 μ h1 h2 h3 hμ] at h
  exact h

theorem nxt_rho (K c : Nat) (hc : c < 2 * K + 2) : nxt (K + 1) c = rho (2 * K + 1) c := by
  obtain ⟨ilt, ieq, _⟩ := rho_all (2 * K + 1)
  cases Nat.lt_or_ge c (2 * K + 1) with
  | inl h =>
    rw [ilt c h]; exact nxt_succ (K + 1) c (Nat.succ_lt_succ h)
  | inr h =>
    have e : c = 2 * K + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hc) h
    rw [e, ieq]; exact nxt_zero (K + 1) (2 * K + 1) rfl

theorem rn (K t : Nat) (ht : t < 2 * K + 2) : rho (2 * K + 1) (nxt (K + 1) t) = nxt (K + 1) (rho (2 * K + 1) t) := by
  rw [nxt_rho K t ht, nxt_rho K (rho (2 * K + 1) t) (LinkComm.rho_lt (2 * K + 1) t ht)]

/-- **a translated time-like plaquette** -/
theorem time_sh (N K : Nat) (ρ : Nat → Q) (t : Nat) (ht : t < 2 * K + 2)
    (c1 c2 c3 d1 d2 d3 ν : Nat) (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1))
    (k1 : d1 < 2 * (K + 1)) (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν : ν < 4) :
    evP (ρS N K ρ) (reTr N (plaqCM N (LatPlaq.LM N (K + 1) t c1 c2 c3 0) (LatPlaq.LM N (K + 1) (nxt (K + 1) t) c1 c2 c3 ν)
        (LatPlaq.LM N (K + 1) t d1 d2 d3 0) (LatPlaq.LM N (K + 1) t c1 c2 c3 ν))) =
      evP ρ (reTr N (plaqCM N (LatPlaq.LM N (K + 1) (rho (2 * K + 1) t) c1 c2 c3 0)
        (LatPlaq.LM N (K + 1) (nxt (K + 1) (rho (2 * K + 1) t)) c1 c2 c3 ν)
        (LatPlaq.LM N (K + 1) (rho (2 * K + 1) t) d1 d2 d3 0) (LatPlaq.LM N (K + 1) (rho (2 * K + 1) t) c1 c2 c3 ν))) :=
  plaq_same ρ (ρS N K ρ) N _ _ _ _ _ _ _ _
    (fun i j hi hj => ev_sh N K ρ t c1 c2 c3 0 h1 h2 h3 (Nat.succ_pos 3) i j hi hj)
    (fun i j hi hj => by
      rw [← rn K t ht]; exact ev_sh N K ρ (nxt (K + 1) t) c1 c2 c3 ν h1 h2 h3 hν i j hi hj)
    (fun i j hi hj => ev_sh N K ρ t d1 d2 d3 0 k1 k2 k3 (Nat.succ_pos 3) i j hi hj)
    (fun i j hi hj => ev_sh N K ρ t c1 c2 c3 ν h1 h2 h3 hν i j hi hj)

/-- **a translated space-like plaquette** -/
theorem space_sh (N K : Nat) (ρ : Nat → Q) (t μ ν : Nat) (hμ : μ < 4) (hν : ν < 4)
    (c1 c2 c3 p1 p2 p3 q1 q2 q3 : Nat) (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1))
    (k1 : p1 < 2 * (K + 1)) (k2 : p2 < 2 * (K + 1)) (k3 : p3 < 2 * (K + 1))
    (l1 : q1 < 2 * (K + 1)) (l2 : q2 < 2 * (K + 1)) (l3 : q3 < 2 * (K + 1)) :
    evP (ρS N K ρ) (reTr N (plaqCM N (LatPlaq.LM N (K + 1) t c1 c2 c3 μ) (LatPlaq.LM N (K + 1) t p1 p2 p3 ν)
        (LatPlaq.LM N (K + 1) t q1 q2 q3 μ) (LatPlaq.LM N (K + 1) t c1 c2 c3 ν))) =
      evP ρ (reTr N (plaqCM N (LatPlaq.LM N (K + 1) (rho (2 * K + 1) t) c1 c2 c3 μ) (LatPlaq.LM N (K + 1) (rho (2 * K + 1) t) p1 p2 p3 ν)
        (LatPlaq.LM N (K + 1) (rho (2 * K + 1) t) q1 q2 q3 μ) (LatPlaq.LM N (K + 1) (rho (2 * K + 1) t) c1 c2 c3 ν))) :=
  plaq_same ρ (ρS N K ρ) N _ _ _ _ _ _ _ _
    (fun i j hi hj => ev_sh N K ρ t c1 c2 c3 μ h1 h2 h3 hμ i j hi hj)
    (fun i j hi hj => ev_sh N K ρ t p1 p2 p3 ν k1 k2 k3 hν i j hi hj)
    (fun i j hi hj => ev_sh N K ρ t q1 q2 q3 μ l1 l2 l3 hμ i j hi hj)
    (fun i j hi hj => ev_sh N K ρ t c1 c2 c3 ν h1 h2 h3 hν i j hi hj)

/-- **the time-like plaquettes of a slice move to the next slice** -/
theorem Tv_sh (N K : Nat) (ρ : Nat → Q) (t : Nat) (ht : t < 2 * K + 2) :
    Tv N (K + 1) (ρS N K ρ) t = Tv N (K + 1) ρ (rho (2 * K + 1) t) := by
  unfold Tv
  refine S3_ext (K + 1) _ _ (fun c1 c2 c3 h1 h2 h3 => ?_)
  unfold TP
  rw [ev3, ev3]
  unfold Tq
  rw [time_sh N K ρ t ht c1 c2 c3 (nxt (K + 1) c1) c2 c3 1 h1 h2 h3 (nx (K + 1) c1 h1) h2 h3 (by decide),
    time_sh N K ρ t ht c1 c2 c3 c1 (nxt (K + 1) c2) c3 2 h1 h2 h3 h1 (nx (K + 1) c2 h2) h3 (by decide),
    time_sh N K ρ t ht c1 c2 c3 c1 c2 (nxt (K + 1) c3) 3 h1 h2 h3 h1 h2 (nx (K + 1) c3 h3) (by decide)]

/-- **the space-like plaquettes of a slice move to the next slice** -/
theorem Sv_sh (N K : Nat) (ρ : Nat → Q) (t : Nat) :
    Sv N (K + 1) (ρS N K ρ) t = Sv N (K + 1) ρ (rho (2 * K + 1) t) := by
  unfold Sv
  refine S3_ext (K + 1) _ _ (fun c1 c2 c3 h1 h2 h3 => ?_)
  unfold SP
  rw [ev3, ev3]
  unfold Sq
  rw [space_sh N K ρ t 1 2 (by decide) (by decide) c1 c2 c3 (nxt (K + 1) c1) c2 c3 c1 (nxt (K + 1) c2) c3
      h1 h2 h3 (nx (K + 1) c1 h1) h2 h3 h1 (nx (K + 1) c2 h2) h3,
    space_sh N K ρ t 1 3 (by decide) (by decide) c1 c2 c3 (nxt (K + 1) c1) c2 c3 c1 c2 (nxt (K + 1) c3)
      h1 h2 h3 (nx (K + 1) c1 h1) h2 h3 h1 h2 (nx (K + 1) c3 h3),
    space_sh N K ρ t 2 3 (by decide) (by decide) c1 c2 c3 c1 (nxt (K + 1) c2) c3 c1 c2 (nxt (K + 1) c3)
      h1 h2 h3 h1 (nx (K + 1) c2 h2) h3 h1 h2 (nx (K + 1) c3 h3)]

/-- **the Wilson sum is invariant under the time translation** -/
theorem W_sh (G : GG) (K : Nat) (ρ : Nat → Q) :
    evP (ρS G.N K ρ) (wilsonSumG G (K + 1)) = evP ρ (wilsonSumG G (K + 1)) := by
  rw [ev_W, ev_W]
  have e1 : ExpProdE.sumR ratR (fun t => ratR.add (Tv G.N (K + 1) (ρS G.N K ρ) t) (Sv G.N (K + 1) (ρS G.N K ρ) t))
      (2 * K + 1 + 1) =
      ExpProdE.sumR ratR (fun t => (fun s => ratR.add (Tv G.N (K + 1) ρ s) (Sv G.N (K + 1) ρ s)) (rho (2 * K + 1) t))
      (2 * K + 1 + 1) :=
    sumR_extB _ _ _ (fun t ht => by
      show ratR.add (Tv G.N (K + 1) (ρS G.N K ρ) t) (Sv G.N (K + 1) (ρS G.N K ρ) t) =
        ratR.add (Tv G.N (K + 1) ρ (rho (2 * K + 1) t)) (Sv G.N (K + 1) ρ (rho (2 * K + 1) t))
      rw [Tv_sh G.N K ρ t ht, Sv_sh G.N K ρ t])
  have e2 := SumRot.sumR_rot ratR (2 * K + 1) (fun s => ratR.add (Tv G.N (K + 1) ρ s) (Sv G.N (K + 1) ρ s))
  exact congrArg (ratR.mul (kW G.N)) (e1.trans e2)

end TransW

#print axioms TransW.ev_sh
#print axioms TransW.nxt_rho
#print axioms TransW.rn
#print axioms TransW.time_sh
#print axioms TransW.space_sh
#print axioms TransW.Tv_sh
#print axioms TransW.Sv_sh
#print axioms TransW.W_sh
