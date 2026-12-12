/-
  ym/WSplit — T45C-g7d step 4d: the Wilson sum of stmt/clay/WilsonG splits as W = A + θA.
  In index coordinates the plaquettes at a site (t, c) are three time-like ones (TP) and three space-like ones (SP);
  Tv ρ t and Sv ρ t are their values summed over the spatial sites.  The polynomial A keeps the time-like
  plaquettes with base time t < H, the space-like ones with 0 < t < H, and half of those at t = 0 and t = H, so
  it lives on the plane and lower links; θA evaluated at ρ is A evaluated at ρL ρ (LatEv).
    ev_W         evP ρ W = (1/N) Σ_{t<2H} (Tv ρ t + Sv ρ t)
    Tv_refl      Tv (ρL ρ) a = Tv ρ b  for a < H, a + b + 1 = 2H
    Sv_refl      Sv (ρL ρ) a = Sv ρ b  for 0 < a < H, a + b = 2H;   Sv_plane  Sv (ρL ρ) a = Sv ρ a at a = 0, H
    ev_A         evP ρ A = (1/N) Σ_{t<2H} ([t < H] Tv ρ t + w_t Sv ρ t)
    W_split      evP ρ W = evP ρ A + evP (ρL ρ) A
  Lean 4 core only, no axioms.
-/
import ym.SitePlaq
import ym.RevSum
import ym.HaarGenE
import lib.RatField

namespace WSplit

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqEv LatPlaq LatEv SiteSum SitePlaq TorusSh

/-! ## evaluation helpers -/

theorem ev_sum (ρ : Nat → Q) : ∀ l : List MP, evP ρ (mpSum l) = sF (evP ρ) l
  | [] => rfl
  | p :: l => by
    show evP ρ (mpAdd p (mpSum l)) = ratR.add (evP ρ p) (sF (evP ρ) l)
    rw [evP_add, ev_sum ρ l]; rfl

theorem ev_scale (ρ : Nat → Q) (c : Q) (P : MP) : evP ρ (mpScale c [] P) = ratR.mul c (evP ρ P) := by
  rw [evP_scale]
  show ratR.mul (ratR.mul c ratR.one) (evP ρ P) = _
  generalize evP ρ P = x
  lib_ring

theorem ev_cond (ρ : Nat → Q) (b : Bool) (P R : MP) : evP ρ (cond b P R) = cond b (evP ρ P) (evP ρ R) := by
  cases b <;> rfl

theorem sumR_extB (f g : Nat → Q) : ∀ n, (∀ k, k < n → f k = g k) → ExpProdE.sumR ratR f n = ExpProdE.sumR ratR g n
  | 0, _ => rfl
  | n + 1, e => by
    show ratR.add (ExpProdE.sumR ratR f n) (f n) = ratR.add (ExpProdE.sumR ratR g n) (g n)
    rw [sumR_extB f g n (fun k hk => e k (Nat.lt_succ_of_lt hk)), e n (Nat.lt_succ_self n)]

/-- a triple sum over the spatial sites -/
def S3 (H : Nat) (f : Nat → Nat → Nat → Q) : Q :=
  ExpProdE.sumR ratR (fun c1 => ExpProdE.sumR ratR (fun c2 => ExpProdE.sumR ratR (fun c3 => f c1 c2 c3) (2 * H)) (2 * H))
    (2 * H)

theorem S3_ext (H : Nat) (f g : Nat → Nat → Nat → Q)
    (e : ∀ c1 c2 c3, c1 < 2 * H → c2 < 2 * H → c3 < 2 * H → f c1 c2 c3 = g c1 c2 c3) : S3 H f = S3 H g :=
  sumR_extB _ _ _ (fun c1 h1 => sumR_extB _ _ _ (fun c2 h2 => sumR_extB _ _ _ (fun c3 h3 => e c1 c2 c3 h1 h2 h3)))

theorem S3_add (H : Nat) (f g : Nat → Nat → Nat → Q) :
    S3 H (fun c1 c2 c3 => ratR.add (f c1 c2 c3) (g c1 c2 c3)) = ratR.add (S3 H f) (S3 H g) := by
  unfold S3
  rw [← ExpProdE.sumR_add]
  refine ExpProdE.sumR_ext ratR _ _ (fun c1 => ?_) _
  rw [← ExpProdE.sumR_add]
  refine ExpProdE.sumR_ext ratR _ _ (fun c2 => ?_) _
  rw [← ExpProdE.sumR_add]

/-! ## the plaquettes at a site in index coordinates -/

/-- the time-like plaquette (0, ν) at (t, c) with c′ = c + ν -/
def Tq (N H t c1 c2 c3 ν d1 d2 d3 : Nat) : MP :=
  reTr N (plaqCM N (LM N H t c1 c2 c3 0) (LM N H (nxt H t) c1 c2 c3 ν) (LM N H t d1 d2 d3 0) (LM N H t c1 c2 c3 ν))

/-- the space-like plaquette (μ, ν) at (t, c) with p = c + μ, q = c + ν -/
def Sq (N H t c1 c2 c3 μ ν p1 p2 p3 q1 q2 q3 : Nat) : MP :=
  reTr N (plaqCM N (LM N H t c1 c2 c3 μ) (LM N H t p1 p2 p3 ν) (LM N H t q1 q2 q3 μ) (LM N H t c1 c2 c3 ν))

def TP (N H t c1 c2 c3 : Nat) : MP :=
  mpSum [Tq N H t c1 c2 c3 1 (nxt H c1) c2 c3, Tq N H t c1 c2 c3 2 c1 (nxt H c2) c3, Tq N H t c1 c2 c3 3 c1 c2 (nxt H c3)]

def SP (N H t c1 c2 c3 : Nat) : MP :=
  mpSum [Sq N H t c1 c2 c3 1 2 (nxt H c1) c2 c3 c1 (nxt H c2) c3, Sq N H t c1 c2 c3 1 3 (nxt H c1) c2 c3 c1 c2 (nxt H c3),
    Sq N H t c1 c2 c3 2 3 c1 (nxt H c2) c3 c1 c2 (nxt H c3)]

def Tv (N H : Nat) (ρ : Nat → Q) (t : Nat) : Q := S3 H (fun c1 c2 c3 => evP ρ (TP N H t c1 c2 c3))
def Sv (N H : Nat) (ρ : Nat → Q) (t : Nat) : Q := S3 H (fun c1 c2 c3 => evP ρ (SP N H t c1 c2 c3))

/-- **the six plaquettes at a site** -/
theorem site_planes (G : GG) (H : Nat) (ρ : Nat → Q) (t c1 c2 c3 : Nat) :
    sF (fun pl => evP ρ (reTr G.N (plaqM G H (site H t c1 c2 c3) pl.1 pl.2))) planes =
      ratR.add (evP ρ (TP G.N H t c1 c2 c3)) (evP ρ (SP G.N H t c1 c2 c3)) := by
  have p01 : plaqM G H (site H t c1 c2 c3) .d0 .d1 = plaqCM G.N (LM G.N H t c1 c2 c3 0) (LM G.N H (nxt H t) c1 c2 c3 1)
      (LM G.N H t (nxt H c1) c2 c3 0) (LM G.N H t c1 c2 c3 1) := by
    rw [plaqM_eq, sh_site0, sh_site1, linkM_site, linkM_site, linkM_site, linkM_site]; rfl
  have p02 : plaqM G H (site H t c1 c2 c3) .d0 .d2 = plaqCM G.N (LM G.N H t c1 c2 c3 0) (LM G.N H (nxt H t) c1 c2 c3 2)
      (LM G.N H t c1 (nxt H c2) c3 0) (LM G.N H t c1 c2 c3 2) := by
    rw [plaqM_eq, sh_site0, sh_site2, linkM_site, linkM_site, linkM_site, linkM_site]; rfl
  have p03 : plaqM G H (site H t c1 c2 c3) .d0 .d3 = plaqCM G.N (LM G.N H t c1 c2 c3 0) (LM G.N H (nxt H t) c1 c2 c3 3)
      (LM G.N H t c1 c2 (nxt H c3) 0) (LM G.N H t c1 c2 c3 3) := by
    rw [plaqM_eq, sh_site0, sh_site3, linkM_site, linkM_site, linkM_site, linkM_site]; rfl
  have p12 : plaqM G H (site H t c1 c2 c3) .d1 .d2 = plaqCM G.N (LM G.N H t c1 c2 c3 1) (LM G.N H t (nxt H c1) c2 c3 2)
      (LM G.N H t c1 (nxt H c2) c3 1) (LM G.N H t c1 c2 c3 2) := by
    rw [plaqM_eq, sh_site1, sh_site2, linkM_site, linkM_site, linkM_site, linkM_site]; rfl
  have p13 : plaqM G H (site H t c1 c2 c3) .d1 .d3 = plaqCM G.N (LM G.N H t c1 c2 c3 1) (LM G.N H t (nxt H c1) c2 c3 3)
      (LM G.N H t c1 c2 (nxt H c3) 1) (LM G.N H t c1 c2 c3 3) := by
    rw [plaqM_eq, sh_site1, sh_site3, linkM_site, linkM_site, linkM_site, linkM_site]; rfl
  have p23 : plaqM G H (site H t c1 c2 c3) .d2 .d3 = plaqCM G.N (LM G.N H t c1 c2 c3 2) (LM G.N H t c1 (nxt H c2) c3 3)
      (LM G.N H t c1 c2 (nxt H c3) 2) (LM G.N H t c1 c2 c3 3) := by
    rw [plaqM_eq, sh_site2, sh_site3, linkM_site, linkM_site, linkM_site, linkM_site]; rfl
  show ratR.add (evP ρ (reTr G.N (plaqM G H (site H t c1 c2 c3) .d0 .d1)))
    (ratR.add (evP ρ (reTr G.N (plaqM G H (site H t c1 c2 c3) .d0 .d2)))
    (ratR.add (evP ρ (reTr G.N (plaqM G H (site H t c1 c2 c3) .d0 .d3)))
    (ratR.add (evP ρ (reTr G.N (plaqM G H (site H t c1 c2 c3) .d1 .d2)))
    (ratR.add (evP ρ (reTr G.N (plaqM G H (site H t c1 c2 c3) .d1 .d3)))
    (ratR.add (evP ρ (reTr G.N (plaqM G H (site H t c1 c2 c3) .d2 .d3))) ratR.zero))))) = _
  rw [p01, p02, p03, p12, p13, p23]
  unfold TP SP
  rw [ev_sum, ev_sum]
  show _ = ratR.add (ratR.add (evP ρ (Tq G.N H t c1 c2 c3 1 (nxt H c1) c2 c3))
    (ratR.add (evP ρ (Tq G.N H t c1 c2 c3 2 c1 (nxt H c2) c3)) (ratR.add (evP ρ (Tq G.N H t c1 c2 c3 3 c1 c2 (nxt H c3)))
      ratR.zero)))
    (ratR.add (evP ρ (Sq G.N H t c1 c2 c3 1 2 (nxt H c1) c2 c3 c1 (nxt H c2) c3))
      (ratR.add (evP ρ (Sq G.N H t c1 c2 c3 1 3 (nxt H c1) c2 c3 c1 c2 (nxt H c3)))
        (ratR.add (evP ρ (Sq G.N H t c1 c2 c3 2 3 c1 (nxt H c2) c3 c1 c2 (nxt H c3))) ratR.zero)))
  unfold Tq Sq
  generalize evP ρ (reTr G.N (plaqCM G.N (LM G.N H t c1 c2 c3 0) (LM G.N H (nxt H t) c1 c2 c3 1)
      (LM G.N H t (nxt H c1) c2 c3 0) (LM G.N H t c1 c2 c3 1))) = a1
  generalize evP ρ (reTr G.N (plaqCM G.N (LM G.N H t c1 c2 c3 0) (LM G.N H (nxt H t) c1 c2 c3 2)
      (LM G.N H t c1 (nxt H c2) c3 0) (LM G.N H t c1 c2 c3 2))) = a2
  generalize evP ρ (reTr G.N (plaqCM G.N (LM G.N H t c1 c2 c3 0) (LM G.N H (nxt H t) c1 c2 c3 3)
      (LM G.N H t c1 c2 (nxt H c3) 0) (LM G.N H t c1 c2 c3 3))) = a3
  generalize evP ρ (reTr G.N (plaqCM G.N (LM G.N H t c1 c2 c3 1) (LM G.N H t (nxt H c1) c2 c3 2)
      (LM G.N H t c1 (nxt H c2) c3 1) (LM G.N H t c1 c2 c3 2))) = a4
  generalize evP ρ (reTr G.N (plaqCM G.N (LM G.N H t c1 c2 c3 1) (LM G.N H t (nxt H c1) c2 c3 3)
      (LM G.N H t c1 c2 (nxt H c3) 1) (LM G.N H t c1 c2 c3 3))) = a5
  generalize evP ρ (reTr G.N (plaqCM G.N (LM G.N H t c1 c2 c3 2) (LM G.N H t c1 (nxt H c2) c3 3)
      (LM G.N H t c1 c2 (nxt H c3) 2) (LM G.N H t c1 c2 c3 3))) = a6
  lib_ring

/-- the scale of the Wilson sum -/
def kW (N : Nat) : Q := qdiv oneQ (qN N)

/-- **the Wilson sum in index coordinates** -/
theorem ev_W (G : GG) (H : Nat) (ρ : Nat → Q) :
    evP ρ (wilsonSumG G H) = ratR.mul (kW G.N)
      (ExpProdE.sumR ratR (fun t => ratR.add (Tv G.N H ρ t) (Sv G.N H ρ t)) (2 * H)) := by
  unfold wilsonSumG
  rw [ev_scale, ev_sum, sF_map]
  show ratR.mul (kW G.N) _ = _
  congr 1
  rw [sites_sF]
  refine ExpProdE.sumR_ext ratR _ _ (fun t => ?_) _
  show _ = ratR.add (S3 H _) (S3 H _)
  rw [← S3_add]
  unfold S3
  refine ExpProdE.sumR_ext ratR _ _ (fun c1 => ?_) _
  refine ExpProdE.sumR_ext ratR _ _ (fun c2 => ?_) _
  refine ExpProdE.sumR_ext ratR _ _ (fun c3 => ?_) _
  rw [ev_sum, sF_map]
  exact site_planes G H ρ t c1 c2 c3

/-! ## the reflection of the parts -/

theorem nx (H c : Nat) (hc : c < 2 * H) : nxt H c < 2 * H := nxt_lt H c hc

theorem ev3 (ρ : Nat → Q) (a b c : MP) : evP ρ (mpSum [a, b, c]) = ratR.add (evP ρ a) (ratR.add (evP ρ b) (ratR.add (evP ρ c) ratR.zero)) :=
  ev_sum ρ [a, b, c]

/-- **the time-like parts at mirror base times** -/
theorem Tv_refl (N H : Nat) (ρ : Nat → Q) (a b : Nat) (ha : a < H) (e : a + b + 1 = 2 * H) :
    Tv N H (ρL N H ρ) a = Tv N H ρ b := by
  unfold Tv
  refine S3_ext H _ _ (fun c1 c2 c3 h1 h2 h3 => ?_)
  unfold TP
  rw [ev3, ev3]
  unfold Tq
  rw [time_plaq N H ρ a b ha e c1 c2 c3 (nxt H c1) c2 c3 1 h1 h2 h3 (nx H c1 h1) h2 h3 (by decide) (by decide),
    time_plaq N H ρ a b ha e c1 c2 c3 c1 (nxt H c2) c3 2 h1 h2 h3 h1 (nx H c2 h2) h3 (by decide) (by decide),
    time_plaq N H ρ a b ha e c1 c2 c3 c1 c2 (nxt H c3) 3 h1 h2 h3 h1 h2 (nx H c3 h3) (by decide) (by decide)]

/-- **the space-like parts at mirror times** -/
theorem Sv_refl (N H : Nat) (ρ : Nat → Q) (a b : Nat) (h0 : 0 < a) (ha : a < H) (e : a + b = 2 * H) :
    Sv N H (ρL N H ρ) a = Sv N H ρ b := by
  unfold Sv
  refine S3_ext H _ _ (fun c1 c2 c3 h1 h2 h3 => ?_)
  unfold SP
  rw [ev3, ev3]
  unfold Sq
  rw [space_plaq N H ρ a b h0 ha e 1 2 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 (nxt H c1) c2 c3 c1 (nxt H c2) c3
      h1 h2 h3 (nx H c1 h1) h2 h3 h1 (nx H c2 h2) h3,
    space_plaq N H ρ a b h0 ha e 1 3 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 (nxt H c1) c2 c3 c1 c2 (nxt H c3)
      h1 h2 h3 (nx H c1 h1) h2 h3 h1 h2 (nx H c3 h3),
    space_plaq N H ρ a b h0 ha e 2 3 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 c1 (nxt H c2) c3 c1 c2 (nxt H c3)
      h1 h2 h3 h1 (nx H c2 h2) h3 h1 h2 (nx H c3 h3)]

/-- **the space-like parts on the fixed planes** -/
theorem Sv_plane (N H : Nat) (ρ : Nat → Q) (a : Nat) (ha : a = 0 ∨ a = H) : Sv N H (ρL N H ρ) a = Sv N H ρ a := by
  unfold Sv
  refine S3_ext H _ _ (fun c1 c2 c3 h1 h2 h3 => ?_)
  unfold SP
  rw [ev3, ev3]
  unfold Sq
  rw [plane_plaq N H ρ a ha 1 2 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 (nxt H c1) c2 c3 c1 (nxt H c2) c3
      h1 h2 h3 (nx H c1 h1) h2 h3 h1 (nx H c2 h2) h3,
    plane_plaq N H ρ a ha 1 3 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 (nxt H c1) c2 c3 c1 c2 (nxt H c3)
      h1 h2 h3 (nx H c1 h1) h2 h3 h1 h2 (nx H c3 h3),
    plane_plaq N H ρ a ha 2 3 (by decide) (by decide) (by decide) (by decide) c1 c2 c3 c1 (nxt H c2) c3 c1 c2 (nxt H c3)
      h1 h2 h3 h1 (nx H c2 h2) h3 h1 h2 (nx H c3 h3)]

/-! ## the half polynomial A -/

/-- one half -/
def hq : Q := invQ (addQ oneQ oneQ)

theorem hq_two : ratR.add hq hq = ratR.one := by
  have e : ratR.add hq hq = ratR.mul (addQ oneQ oneQ) hq := by
    show ratR.add hq hq = ratR.mul (ratR.add ratR.one ratR.one) hq
    generalize hq = x
    lib_ring
  rw [e]
  exact mul_invQ _ HaarGenE.two_ne'

/-- the nested polynomial sum over the spatial sites -/
def P3 (H : Nat) (f : Nat → Nat → Nat → MP) : MP :=
  mpSum ((List.range (2 * H)).map fun c1 => mpSum ((List.range (2 * H)).map fun c2 =>
    mpSum ((List.range (2 * H)).map fun c3 => f c1 c2 c3)))

theorem ev_P3 (ρ : Nat → Q) (H : Nat) (f : Nat → Nat → Nat → MP) :
    evP ρ (P3 H f) = S3 H (fun c1 c2 c3 => evP ρ (f c1 c2 c3)) := by
  unfold P3 S3
  rw [ev_sum, sF_map, sF_range]
  refine ExpProdE.sumR_ext ratR _ _ (fun c1 => ?_) _
  rw [ev_sum, sF_map, sF_range]
  refine ExpProdE.sumR_ext ratR _ _ (fun c2 => ?_) _
  rw [ev_sum, sF_map, sF_range]

/-- the weight rule of the space-like parts: half on the planes, all for 0 < t < H -/
def onPl (H t : Nat) : Bool := Nat.beq t 0 || Nat.beq t H

/-- the polynomial A at time t -/
def At (N H t : Nat) : MP :=
  mpAdd (cond (Nat.blt t H) (P3 H (TP N H t)) [])
    (cond (onPl H t) (mpScale hq [] (P3 H (SP N H t))) (cond (Nat.blt t H) (P3 H (SP N H t)) []))

/-- **the polynomial A** -/
def Apoly (N H : Nat) : MP := mpScale (kW N) [] (mpSum ((List.range (2 * H)).map fun t => At N H t))

def tA (N H : Nat) (ρ : Nat → Q) (t : Nat) : Q := cond (Nat.blt t H) (Tv N H ρ t) ratR.zero
def sA (N H : Nat) (ρ : Nat → Q) (t : Nat) : Q :=
  cond (onPl H t) (ratR.mul hq (Sv N H ρ t)) (cond (Nat.blt t H) (Sv N H ρ t) ratR.zero)

theorem ev_At (N H : Nat) (ρ : Nat → Q) (t : Nat) : evP ρ (At N H t) = ratR.add (tA N H ρ t) (sA N H ρ t) := by
  unfold At tA sA
  rw [evP_add, ev_cond, ev_cond, ev_cond, ev_scale, ev_P3, ev_P3]
  rfl

theorem ev_A (N H : Nat) (ρ : Nat → Q) :
    evP ρ (Apoly N H) = ratR.mul (kW N) (ExpProdE.sumR ratR (fun t => ratR.add (tA N H ρ t) (sA N H ρ t)) (2 * H)) := by
  unfold Apoly
  rw [ev_scale, ev_sum, sF_map, sF_range]
  congr 1
  exact ExpProdE.sumR_ext ratR _ _ (fun t => ev_At N H ρ t) _

/-! ## W = A + θA -/

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem tA_refl (N H : Nat) (ρ : Nat → Q) : ExpProdE.sumR ratR (tA N H (ρL N H ρ)) (2 * H) =
    ExpProdE.sumR ratR (fun m => cond (Nat.blt m H) ratR.zero (Tv N H ρ m)) (2 * H) := by
  refine RevSum.sumR_rev (2 * H) _ _ (fun k m e => ?_)
  unfold tA
  cases Nat.lt_or_ge k H with
  | inl hk =>
    have hm : H ≤ m := by
      cases Nat.lt_or_ge m H with
      | inl hm' =>
        have h1 : (k + 1) + (m + 1) ≤ H + H := Nat.add_le_add hk hm'
        rw [show (k + 1) + (m + 1) = (k + m + 1) + 1 by lib_nat, e, show 2 * H = H + H by lib_nat] at h1
        exact absurd h1 (Nat.not_succ_le_self _)
      | inr hm' => exact hm'
    rw [HaarSwap.blt_t hk, HaarSwap.blt_f hm]
    exact Tv_refl N H ρ k m hk e
  | inr hk =>
    have hm : m < H := by
      cases Nat.lt_or_ge m H with
      | inl hm' => exact hm'
      | inr hm' =>
        have h1 : H + H + 1 ≤ k + m + 1 := Nat.add_le_add_right (Nat.add_le_add hk hm') 1
        rw [e, show 2 * H = H + H by lib_nat] at h1
        exact absurd h1 (Nat.not_succ_le_self _)
    rw [HaarSwap.blt_f hk, HaarSwap.blt_t hm]
    rfl

theorem onPl_f (H t : Nat) (h0 : t ≠ 0) (hH : t ≠ H) : onPl H t = false := by
  unfold onPl; rw [SMatLook.beq_f h0, SMatLook.beq_f hH]; rfl

theorem onPl_0 (H : Nat) : onPl H 0 = true := rfl

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem onPl_H (H : Nat) : onPl H H = true := by
  unfold onPl; rw [beq_self H]; cases Nat.beq H 0 <;> rfl

set_option maxHeartbeats 4000000 in
theorem sA_refl (N H : Nat) (ρ : Nat → Q) : ExpProdE.sumR ratR (sA N H (ρL N H ρ)) (2 * H) =
    ExpProdE.sumR ratR (fun m => cond (onPl H m) (ratR.mul hq (Sv N H ρ m)) (cond (Nat.blt m H) ratR.zero (Sv N H ρ m)))
      (2 * H) := by
  refine RevSum.sumR_mir H _ _ ?_ (fun a b h0 hb0 e => ?_)
  · unfold sA; rw [onPl_0]
    show ratR.mul hq (Sv N H (ρL N H ρ) 0) = ratR.mul hq (Sv N H ρ 0)
    rw [Sv_plane N H ρ 0 (Or.inl rfl)]
  · unfold sA
    cases Nat.lt_or_ge a H with
    | inl ha =>
      have hb : H < b := by
        cases Nat.lt_or_ge H b with
        | inl hb => exact hb
        | inr hb =>
          have h1 : a + b < H + H := Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha b) (Nat.add_le_add_left hb H)
          rw [e, show 2 * H = H + H by lib_nat] at h1
          exact absurd h1 (Nat.lt_irrefl _)
      rw [onPl_f H a (Nat.ne_of_gt h0) (Nat.ne_of_lt ha), onPl_f H b (Nat.ne_of_gt hb0) (Nat.ne_of_gt hb),
        HaarSwap.blt_t ha, HaarSwap.blt_f (Nat.le_of_lt hb)]
      exact Sv_refl N H ρ a b h0 ha e
    | inr ha =>
      cases Nat.lt_or_ge H a with
      | inl ha' =>
        have hb : b < H := by
          cases Nat.lt_or_ge b H with
          | inl hb => exact hb
          | inr hb =>
            have h1 : H + H < a + b := Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha' H) (Nat.add_le_add_left hb a)
            rw [e, show 2 * H = H + H by lib_nat] at h1
            exact absurd h1 (Nat.lt_irrefl _)
        rw [onPl_f H a (Nat.ne_of_gt h0) (Nat.ne_of_gt ha'), onPl_f H b (Nat.ne_of_gt hb0) (Nat.ne_of_lt hb),
          HaarSwap.blt_f ha, HaarSwap.blt_t hb, Bool.cond_false, Bool.cond_false, Bool.cond_false, Bool.cond_true]
      | inr ha' =>
        have eaH : a = H := Nat.le_antisymm ha' ha
        have ebH : b = H := TorusIdx.add_right_cancel' H ((show b + H = a + b by rw [eaH]; lib_nat).trans
          (e.trans (by lib_nat)))
        rw [eaH, ebH, onPl_H]
        show ratR.mul hq (Sv N H (ρL N H ρ) H) = ratR.mul hq (Sv N H ρ H)
        rw [Sv_plane N H ρ H (Or.inr rfl)]

theorem t_pt (N H : Nat) (ρ : Nat → Q) (m : Nat) :
    ratR.add (tA N H ρ m) (cond (Nat.blt m H) ratR.zero (Tv N H ρ m)) = Tv N H ρ m := by
  unfold tA
  cases Nat.blt m H
  · show ratR.add ratR.zero (Tv N H ρ m) = _
    generalize Tv N H ρ m = x; lib_ring
  · show ratR.add (Tv N H ρ m) ratR.zero = _
    generalize Tv N H ρ m = x; lib_ring

theorem s_pt (N H : Nat) (ρ : Nat → Q) (m : Nat) :
    ratR.add (sA N H ρ m) (cond (onPl H m) (ratR.mul hq (Sv N H ρ m)) (cond (Nat.blt m H) ratR.zero (Sv N H ρ m))) =
      Sv N H ρ m := by
  unfold sA
  cases onPl H m
  · cases Nat.blt m H
    · show ratR.add ratR.zero (Sv N H ρ m) = _
      generalize Sv N H ρ m = x; lib_ring
    · show ratR.add (Sv N H ρ m) ratR.zero = _
      generalize Sv N H ρ m = x; lib_ring
  · show ratR.add (ratR.mul hq (Sv N H ρ m)) (ratR.mul hq (Sv N H ρ m)) = _
    have e : ratR.add (ratR.mul hq (Sv N H ρ m)) (ratR.mul hq (Sv N H ρ m)) = ratR.mul (ratR.add hq hq) (Sv N H ρ m) := by
      generalize Sv N H ρ m = x; generalize hq = y; lib_ring
    rw [e, hq_two]
    generalize Sv N H ρ m = x; lib_ring

/-- **W = A + θA**: the Wilson sum at ρ is A at ρ plus A at the reflected point -/
theorem W_split (G : GG) (H : Nat) (ρ : Nat → Q) :
    evP ρ (wilsonSumG G H) = ratR.add (evP ρ (Apoly G.N H)) (evP (ρL G.N H ρ) (Apoly G.N H)) := by
  have eT : ExpProdE.sumR ratR (Tv G.N H ρ) (2 * H) = ratR.add (ExpProdE.sumR ratR (tA G.N H ρ) (2 * H))
      (ExpProdE.sumR ratR (fun m => cond (Nat.blt m H) ratR.zero (Tv G.N H ρ m)) (2 * H)) := by
    rw [← ExpProdE.sumR_add]
    exact ExpProdE.sumR_ext ratR _ _ (fun m => (t_pt G.N H ρ m).symm) _
  have eS : ExpProdE.sumR ratR (Sv G.N H ρ) (2 * H) = ratR.add (ExpProdE.sumR ratR (sA G.N H ρ) (2 * H))
      (ExpProdE.sumR ratR (fun m => cond (onPl H m) (ratR.mul hq (Sv G.N H ρ m))
        (cond (Nat.blt m H) ratR.zero (Sv G.N H ρ m))) (2 * H)) := by
    rw [← ExpProdE.sumR_add]
    exact ExpProdE.sumR_ext ratR _ _ (fun m => (s_pt G.N H ρ m).symm) _
  rw [ev_W, ev_A, ev_A, ExpProdE.sumR_add, ExpProdE.sumR_add, ExpProdE.sumR_add, tA_refl, sA_refl, eT, eS]
  generalize ExpProdE.sumR ratR (tA G.N H ρ) (2 * H) = x1
  generalize ExpProdE.sumR ratR (sA G.N H ρ) (2 * H) = x2
  generalize ExpProdE.sumR ratR (fun m => cond (Nat.blt m H) ratR.zero (Tv G.N H ρ m)) (2 * H) = x3
  generalize ExpProdE.sumR ratR (fun m => cond (onPl H m) (ratR.mul hq (Sv G.N H ρ m))
    (cond (Nat.blt m H) ratR.zero (Sv G.N H ρ m))) (2 * H) = x4
  generalize kW G.N = k
  lib_ring

end WSplit

#print axioms WSplit.ev_sum
#print axioms WSplit.ev_scale
#print axioms WSplit.ev_cond
#print axioms WSplit.sumR_extB
#print axioms WSplit.S3_ext
#print axioms WSplit.S3_add
#print axioms WSplit.site_planes
#print axioms WSplit.ev_W
#print axioms WSplit.ev3
#print axioms WSplit.Tv_refl
#print axioms WSplit.Sv_refl
#print axioms WSplit.Sv_plane
#print axioms WSplit.hq_two
#print axioms WSplit.ev_P3
#print axioms WSplit.ev_At
#print axioms WSplit.ev_A
#print axioms WSplit.tA_refl
#print axioms WSplit.onPl_f
#print axioms WSplit.onPl_H
#print axioms WSplit.sA_refl
#print axioms WSplit.t_pt
#print axioms WSplit.s_pt
#print axioms WSplit.W_split
