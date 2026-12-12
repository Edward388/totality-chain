/-
  ym/DownShift — T45C-g5 step b9: the time translation down by one slice, D = τ⁻¹, on the periodic box H = K + 1.
  D is the exchange list revL (cyc (SL H) (2K + 1)) (ym/RevInv): a link at time rho t goes back to time t, and the
  down-translated evaluation ρD ρ = ρθ N (revL cyc) [] ρ reads the link (rho t, c, μ) at the link (t, c, μ).
    rcyc_ne, rcyc_ok    the reversed pairs are pairs a < b of box links
    dn_link             tauL (revL cyc) (idx (rho t, c, μ)) = idx (t, c, μ)
    ev_dn               the link matrix at ρD
  Lean 4 core only, no axioms.
-/
import ym.TransW
import ym.RevInv
import ym.ZShift

namespace DownShift

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg LatPlaq TimeShift MirrorLink TransW
  ThetaEv RevInv

/-- the down-translated evaluation -/
def ρD (N K : Nat) (ρ : Nat → Q) : Nat → Q := ρθ N (revL (cyc (SL (K + 1)) (2 * K + 1))) [] ρ

theorem rcyc_ok (K : Nat) : ∀ p, p ∈ revL (cyc (SL (K + 1)) (2 * K + 1)) → p.1 < p.2 ∧ p.2 < nLinks (K + 1) :=
  fun p hp => by
    rw [ZShift.nl_cyc]
    exact cyc_ok (SL (K + 1)) (2 * K + 1) (2 * K + 1) (Nat.le_refl _) p (revL_mem _ p hp)

theorem rcyc_ne (K : Nat) : ∀ p, p ∈ revL (cyc (SL (K + 1)) (2 * K + 1)) → p.1 ≠ p.2 := fun p hp =>
  SwapBlk.ne_of_lt'' (rcyc_ok K p hp).1

/-- **the down translation on a link** -/
theorem dn_link (K t c1 c2 c3 μ : Nat) (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1))
    (hμ : μ < 4) :
    SwapPair.tauL (revL (cyc (SL (K + 1)) (2 * K + 1))) (TorusRefl.idxL (K + 1) (rho (2 * K + 1) t) c1 c2 c3 μ) =
      TorusRefl.idxL (K + 1) t c1 c2 c3 μ := by
  rw [← shift_link (K + 1) (2 * K + 1) t c1 c2 c3 μ h1 h2 h3 hμ]
  exact rev_left _ (cyc_ne K) _

/-- **a down-translated link matrix** -/
theorem ev_dn (N K : Nat) (ρ : Nat → Q) (t c1 c2 c3 μ : Nat) (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1))
    (h3 : c3 < 2 * (K + 1)) (hμ : μ < 4) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρD N K ρ) (LatPlaq.LM N (K + 1) (rho (2 * K + 1) t) c1 c2 c3 μ) i j = evCM ρ (LatPlaq.LM N (K + 1) t c1 c2 c3 μ) i j := by
  unfold LatPlaq.LM
  have h := ev_link_out N (revL (cyc (SL (K + 1)) (2 * K + 1))) [] (rcyc_ne K) ρ
    (TorusRefl.idxL (K + 1) (rho (2 * K + 1) t) c1 c2 c3 μ) (fun b hb => nomatch hb) i j hi hj
  rw [dn_link K t c1 c2 c3 μ h1 h2 h3 hμ] at h
  exact h

end DownShift

#print axioms DownShift.rcyc_ok
#print axioms DownShift.rcyc_ne
#print axioms DownShift.dn_link
#print axioms DownShift.ev_dn
