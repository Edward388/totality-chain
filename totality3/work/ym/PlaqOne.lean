/-
  ym/PlaqOne — T45, UV2 step (f): the fluctuation of ONE plaquette of the SU(2) Wilson theory.  On every periodic box of Z^4, for every
  plaquette p and every natural coupling b with b ≤ 2^v and 196 + 8 v ≤ 3 b,
        b (1 − ⟨w_p⟩) ≤ 4 (98 + 4 v)
  in the limit of the order of truncation, so 1 − ⟨w_p⟩ = O((1 + log b)/b) with constants independent of the volume and of p.
    zng_W        Z_N(W) = (number of sites) · Σ over the six planes of Z_N(w) at the base site, every gauge group
    pick         from a bound of a sum of limits ≥ 0 to a bound of each term
    plaq_one     **the bound for one plaquette**
  Only translations and 1 − w_p ≥ 0 are used; the exchange of the axes would improve the constant by a factor 6.
  Lean 4 core only, no axioms.
-/
import ym.TransLink
import ym.EvenPos
import ym.LocLin
import ym.ZLin

namespace PlaqOne

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing LinkIntegral SU2Char SiteSum TorusSh TorusRefl WilsonMatch
  ExpProdE TransLink EvenPos

/-! ## the action as a sum of translated plaquettes -/

def sm (N : Nat) : List (Nat × Nat × Nat × Nat) → MP
  | [] => mpC ratR.zero
  | q :: r => mpAdd (wx N q) (sm N r)

theorem ev_sm (ρ : Nat → Q) (N : Nat) : ∀ qs, evP ρ (sm N qs) = sF (fun q => evP ρ (wx N q)) qs
  | [] => by
    show evP ρ (mpC ratR.zero) = ratR.zero
    rw [evP_C]
  | q :: r => by
    show evP ρ (mpAdd (wx N q) (sm N r)) = ratR.add (evP ρ (wx N q)) (sF (fun q => evP ρ (wx N q)) r)
    rw [LinkW.eA, ev_sm ρ N r]

theorem sF_const {A : Type} (T : Q) : ∀ l : List A, sF (fun _ => T) l = ratR.mul (cN ratR l.length) T
  | [] => by
    show ratR.zero = ratR.mul ratR.zero T
    lib_ring
  | _ :: l => by
    show ratR.add T (sF (fun _ => T) l) = ratR.mul (ratR.add ratR.one (cN ratR l.length)) T
    rw [sF_const T l]
    generalize cN ratR l.length = x
    lib_ring

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem zng_zero (H : Nat) (β : Q) (N : Nat) : ZNG G h H β (mpC ratR.zero) N = ratR.zero := by
  rw [PlaqShift.zng_peq G h hh H β (mpC ratR.zero) (mpMul (mpC ratR.zero) (mpC oneQ)) (fun ρ => by
    rw [LinkW.eM, evP_C, evP_C]
    show ratR.zero = ratR.mul ratR.zero ratR.one
    lib_ring) N, ZLin.zng_smul G h hh]
  generalize ZNG G h H β (mpC oneQ) N = x
  lib_ring

include hh in
theorem zng_sm (H : Nat) (β : Q) (N : Nat) : ∀ qs, ZNG G h H β (sm G.N qs) N = sF (fun q => ZNG G h H β (wx G.N q) N) qs
  | [] => zng_zero G h hh H β N
  | q :: r => by
    show ZNG G h H β (mpAdd (wx G.N q) (sm G.N r)) N = ratR.add _ (sF (fun q => ZNG G h H β (wx G.N q) N) r)
    rw [ZLin.zng_add G h hh, zng_sm H β N r]

/-- the integrals of the six plaquettes at the base site -/
def base (H : Nat) (β : Q) (N : Nat) (pl : Dir × Dir) : Q := ZNG G h H β (wx G.N (qd H (site H 0 0 0 0) pl)) N

include hh in
/-- **the integral of the Wilson action** -/
theorem zng_W (hN : 0 < G.N) (H : Nat) (β : Q) (N : Nat) :
    ZNG G h H β (wilsonSumG G H) N = ratR.mul (cN ratR (sites H).length) (sF (base G h H β N) planes) := by
  have e1 : ZNG G h H β (wilsonSumG G H) N = ZNG G h H β (sm G.N (plaqL H)) N :=
    PlaqShift.zng_peq G h hh H β _ _ (fun ρ => by
      rw [ev_sm]
      exact (wsum_ev G hN H ρ).symm.trans (sumR_nth (fun q => evP ρ (wx G.N q)) (plaqL H))) N
  rw [e1, zng_sm G h hh]
  refine Eq.trans (sF_plaq H (fun q => ZNG G h H β (wx G.N q) N) (sites H)) ?_
  rw [← sF_const (sF (base G h H β N) planes) (sites H), sites_sF, sites_sF]
  exact sum_lt _ _ (2 * H) (fun i0 h0 => sum_lt _ _ (2 * H) (fun i1 h1 => sum_lt _ _ (2 * H) (fun i2 h2 => sum_lt _ _ (2 * H) (fun i3 h3 =>
    sF_ext _ _ (fun pl => zng_plaq G h hh hN H i0 i1 i2 i3 h0 h1 h2 h3 pl β N) planes))))

end

/-! ## the links of a plaquette are links of the box -/

theorem lk_lt (H i0 i1 i2 i3 : Nat) (h0 : i0 < 2 * H) (h1 : i1 < 2 * H) (h2 : i2 < 2 * H) (h3 : i3 < 2 * H) (ν : Dir) :
    linkIdx H (site H i0 i1 i2 i3) ν < nLinks H := by
  rw [linkIdx_site]
  exact idx_lt H _ _ _ _ _ h0 h1 h2 h3 (TorusIdx.idx_lt ν)

theorem lk_sh_lt (H i0 i1 i2 i3 : Nat) (h0 : i0 < 2 * H) (h1 : i1 < 2 * H) (h2 : i2 < 2 * H) (h3 : i3 < 2 * H) (ν : Dir) : ∀ μ : Dir,
    linkIdx H ((site H i0 i1 i2 i3).sh H μ) ν < nLinks H
  | .d0 => by
    rw [sh0]
    exact lk_lt H _ _ _ _ (nxt_lt H _ h0) h1 h2 h3 ν
  | .d1 => by
    rw [sh1]
    exact lk_lt H _ _ _ _ h0 (nxt_lt H _ h1) h2 h3 ν
  | .d2 => by
    rw [TransLink.sh2]
    exact lk_lt H _ _ _ _ h0 h1 (nxt_lt H _ h2) h3 ν
  | .d3 => by
    rw [sh3]
    exact lk_lt H _ _ _ _ h0 h1 h2 (nxt_lt H _ h3) ν

theorem bd_qd (H i0 i1 i2 i3 : Nat) (h0 : i0 < 2 * H) (h1 : i1 < 2 * H) (h2 : i2 < 2 * H) (h3 : i3 < 2 * H) (pl : Dir × Dir) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H)) ratR.one (wx SU2.N (qd H (site H i0 i1 i2 i3) pl)) :=
  PlaqW.cert_w SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H) _ _ _ _ (Nat.succ_pos 1) (lk_lt H i0 i1 i2 i3 h0 h1 h2 h3 pl.1)
    (lk_sh_lt H i0 i1 i2 i3 h0 h1 h2 h3 pl.2 pl.1) (lk_sh_lt H i0 i1 i2 i3 h0 h1 h2 h3 pl.1 pl.2) (lk_lt H i0 i1 i2 i3 h0 h1 h2 h3 pl.2)

/-! ## one term of a sum of limits -/

theorem rnn_sF {A : Type} (d : A → RS) (b : Nat) (hd : ∀ a, RNonneg (d a)) : ∀ l : List A, RNonneg (fun N => ratR.mul (cN ratR b) (sF (fun a => d a N) l))
  | [] => rnn_ext _ _ (fun n => by
      show ratR.zero = ratR.mul (cN ratR b) ratR.zero
      generalize cN ratR b = x
      lib_ring) rnn_zero
  | a :: l => rnn_ext _ _ (fun n => by
      show ratR.add (ratR.mul (cN ratR b) (d a n)) (ratR.mul (cN ratR b) (sF (fun a => d a n) l)) = ratR.mul (cN ratR b) (ratR.add (d a n) (sF (fun a => d a n) l))
      generalize cN ratR b = x
      generalize d a n = y
      generalize sF (fun a => d a n) l = z
      lib_ring) (RnnEps.rnn_add _ _ (rnn_cN _ (hd a) b) (rnn_sF d b hd l))

/-- **from a bound of the sum to a bound of one term** -/
theorem pick {A : Type} (d : A → RS) (b : Nat) (C : Q) (hd : ∀ a, RNonneg (d a)) : ∀ (l : List A) (a : A), a ∈ l →
    RNonneg (fun N => ratR.add C (ratR.neg (ratR.mul (cN ratR b) (sF (fun a => d a N) l)))) →
    RNonneg (fun N => ratR.add C (ratR.neg (ratR.mul (cN ratR b) (d a N))))
  | _ :: l, a, .head _, s => rnn_ext _ _ (fun n => by
      show ratR.add (ratR.add C (ratR.neg (ratR.mul (cN ratR b) (ratR.add (d a n) (sF (fun a => d a n) l))))) (ratR.mul (cN ratR b) (sF (fun a => d a n) l)) = _
      generalize cN ratR b = x
      generalize d a n = y
      generalize sF (fun a => d a n) l = z
      lib_ring) (RnnEps.rnn_add _ _ s (rnn_sF d b hd l))
  | a' :: l, a, .tail _ m, s => pick d b C hd l a m (rnn_ext _ _ (fun n => by
      show ratR.add (ratR.add C (ratR.neg (ratR.mul (cN ratR b) (ratR.add (d a' n) (sF (fun a => d a n) l))))) (ratR.mul (cN ratR b) (d a' n)) = _
      generalize cN ratR b = x
      generalize d a' n = y
      generalize sF (fun a => d a n) l = z
      lib_ring) (RnnEps.rnn_add _ _ s (rnn_cN _ (hd a') b)))

/-! ## the bound -/

/-- the expectation of a plaquette at the base site, as a sequence in the order of truncation -/
def uB (H b : Nat) (pl : Dir × Dir) : RS := latSeqG SU2 haarSU2 H (cN ratR b) (wx SU2.N (qd H (site H 0 0 0 0) pl))

/-- the sum of the six planes at the base site -/
theorem six (H v b : Nat) (hH : 0 < 2 * H) (hb : 1 ≤ b) (hv : b ≤ 2 ^ v) (hc : 196 + 8 * v ≤ 3 * b) :
    RNonneg (fun N => ratR.add (cN ratR (4 * (98 + 4 * v))) (ratR.neg (ratR.mul (cN ratR b)
      (sF (fun pl => ratR.add ratR.one (ratR.neg (uB H b pl N))) planes)))) := by
  have hL : 1 ≤ nLinks H := Nat.lt_of_le_of_lt (Nat.zero_le _) (idx_lt H 0 0 0 0 0 hH hH hH hH (Nat.succ_pos 3))
  obtain ⟨eP, eL⟩ := ActLog.len_box H
  have s1 : 1 ≤ (sites H).length := by
    have hL' := hL
    rw [eL] at hL'
    cases q : (sites H).length with
    | zero =>
      rw [q] at hL'
      exact absurd hL' (Nat.not_succ_le_zero 0)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  have sp := ActLog.cN_pos _ s1
  refine LocLin.rnn_unscale (cN ratR (sites H).length) ⟨BoxConv.nn0 sp.1, sp.2⟩ _ _ (fun n => ?_) (ActLim.act_lim H v b hL hb hv hc)
  have eW : latSeqG SU2 haarSU2 H (cN ratR b) (wilsonSumG SU2 H) n =
      ratR.mul (ratR.mul (cN ratR (sites H).length) (sF (base SU2 haarSU2 H (cN ratR b) n) planes)) (invQ (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) n)) := by
    rw [← zng_W SU2 haarSU2 HaarOKSU2.haar_ok (Nat.succ_pos 1) H (cN ratR b) n]
    rfl
  have eu : ∀ pl, uB H b pl n = ratR.mul (base SU2 haarSU2 H (cN ratR b) n pl) (invQ (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) n)) := fun _ => rfl
  show ratR.add (cN ratR ((98 + 4 * v) * nLinks H)) (ratR.neg (ratR.add (cN ratR (b * (plaqL H).length))
      (ratR.neg (ratR.mul (cN ratR b) (latSeqG SU2 haarSU2 H (cN ratR b) (wilsonSumG SU2 H) n))))) = _
  rw [eW, eL, eP, SU2CharExp.cN_mul ratR (98 + 4 * v) (4 * (sites H).length), SU2CharExp.cN_mul ratR 4 (sites H).length,
    SU2CharExp.cN_mul ratR b (6 * (sites H).length), SU2CharExp.cN_mul ratR 6 (sites H).length, SU2CharExp.cN_mul ratR 4 (98 + 4 * v)]
  have e6 : cN ratR 6 = ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))))) := rfl
  rw [e6]
  unfold Open.YangMills.planes
  show _ = ratR.mul _ (ratR.add _ (ratR.neg (ratR.mul _ (ratR.add (ratR.add ratR.one (ratR.neg (uB H b (.d0, .d1) n))) (ratR.add (ratR.add ratR.one (ratR.neg (uB H b (.d0, .d2) n)))
    (ratR.add (ratR.add ratR.one (ratR.neg (uB H b (.d0, .d3) n))) (ratR.add (ratR.add ratR.one (ratR.neg (uB H b (.d1, .d2) n)))
    (ratR.add (ratR.add ratR.one (ratR.neg (uB H b (.d1, .d3) n))) (ratR.add (ratR.add ratR.one (ratR.neg (uB H b (.d2, .d3) n))) ratR.zero)))))))))
  rw [eu, eu, eu, eu, eu, eu]
  show ratR.add _ (ratR.neg (ratR.add _ (ratR.neg (ratR.mul _ (ratR.mul (ratR.mul _ (ratR.add (base SU2 haarSU2 H (cN ratR b) n (.d0, .d1))
    (ratR.add (base SU2 haarSU2 H (cN ratR b) n (.d0, .d2)) (ratR.add (base SU2 haarSU2 H (cN ratR b) n (.d0, .d3))
    (ratR.add (base SU2 haarSU2 H (cN ratR b) n (.d1, .d2)) (ratR.add (base SU2 haarSU2 H (cN ratR b) n (.d1, .d3))
    (ratR.add (base SU2 haarSU2 H (cN ratR b) n (.d2, .d3)) ratR.zero))))))) _))))) = _
  generalize invQ (ZNG SU2 haarSU2 H (cN ratR b) (mpC oneQ) n) = j
  generalize base SU2 haarSU2 H (cN ratR b) n (.d0, .d1) = z1
  generalize base SU2 haarSU2 H (cN ratR b) n (.d0, .d2) = z2
  generalize base SU2 haarSU2 H (cN ratR b) n (.d0, .d3) = z3
  generalize base SU2 haarSU2 H (cN ratR b) n (.d1, .d2) = z4
  generalize base SU2 haarSU2 H (cN ratR b) n (.d1, .d3) = z5
  generalize base SU2 haarSU2 H (cN ratR b) n (.d2, .d3) = z6
  generalize cN ratR (sites H).length = σ
  generalize cN ratR (98 + 4 * v) = c
  generalize cN ratR 4 = f
  generalize cN ratR b = β
  lib_ring

/-- **the fluctuation of one plaquette of the SU(2) Wilson theory**, b (1 − ⟨w_p⟩) ≤ 4 (98 + 4 v), for every plaquette of every periodic box -/
theorem plaq_one (H v b : Nat) (hb : 1 ≤ b) (hv : b ≤ 2 ^ v) (hc : 196 + 8 * v ≤ 3 * b)
    (i0 i1 i2 i3 : Nat) (h0 : i0 < 2 * H) (h1 : i1 < 2 * H) (h2 : i2 < 2 * H) (h3 : i3 < 2 * H) (pl : Dir × Dir) (hp : pl ∈ planes) :
    RNonneg (fun N => ratR.add (cN ratR (4 * (98 + 4 * v))) (ratR.neg (ratR.mul (cN ratR b) (ratR.add ratR.one
      (ratR.neg (latSeqG SU2 haarSU2 H (cN ratR b) (wx SU2.N (qd H (site H i0 i1 i2 i3) pl)) N)))))) := by
  have hH : 0 < 2 * H := Nat.lt_of_le_of_lt (Nat.zero_le i0) h0
  have b0 := BoxConv.nn0 (B2Box.cN_nn ratR ratO one_nn b)
  have k := pick (fun (pl : Dir × Dir) N => ratR.add ratR.one (ratR.neg (uB H b pl N))) b (cN ratR (4 * (98 + 4 * v)))
    (fun pl => lat_le H (cN ratR b) b0 _ (bd_qd H 0 0 0 0 hH hH hH hH pl)) planes pl hp (six H v b hH hb hv hc)
  refine rnn_ext _ _ (fun n => ?_) k
  have e : latSeqG SU2 haarSU2 H (cN ratR b) (wx SU2.N (qd H (site H i0 i1 i2 i3) pl)) n = uB H b pl n := by
    show ratR.mul (ZNG SU2 haarSU2 H (cN ratR b) (wx SU2.N (qd H (site H i0 i1 i2 i3) pl)) n) _ = ratR.mul (ZNG SU2 haarSU2 H (cN ratR b) (wx SU2.N (qd H (site H 0 0 0 0) pl)) n) _
    rw [zng_plaq SU2 haarSU2 HaarOKSU2.haar_ok (Nat.succ_pos 1) H i0 i1 i2 i3 h0 h1 h2 h3 pl]
  rw [e]

end PlaqOne

#print axioms PlaqOne.zng_W
#print axioms PlaqOne.bd_qd
#print axioms PlaqOne.pick
#print axioms PlaqOne.six
#print axioms PlaqOne.plaq_one
