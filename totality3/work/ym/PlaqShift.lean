/-
  ym/PlaqShift — T45C-g5 step b10: the time reflection and the time translation on time-like plaquette
  observables Tq (base time t, spatial site c, direction ν; ym/WSplit) of the periodic box H = K + 1, as polynomial
  identities, and the translation invariance of Z_N on products of plaquettes.  With plaquette observables the
  relation c(2m) = ⟨τₘF, τₘF⟩ of the transfer-matrix argument becomes index arithmetic on base times.
    sS_Tq          Tq_t[τ] ≡ Tq_{rho t}
    sθ_Tq          Tq_a[θ] ≡ Tq_b  for a < H, a + b + 1 = 2H
    zng_peq        F ≡ F' ⇒ Z_N(F) = Z_N(F')
    zng_TT         Z_N(Tq_s · Tq_t) = Z_N(Tq_{rho s} · Tq_{rho t})
  Lean 4 core only, no axioms.
-/
import ym.ZShift
import ym.LatLim

namespace PlaqShift

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP PlaqAlg LatPlaq WSplit TorusSh
  TimeShift TransW ZShift

/-- **the translated time-like plaquette** -/
theorem sS_Tq (N K t : Nat) (ht : t < 2 * K + 2) (c1 c2 c3 d1 d2 d3 ν : Nat) (h1 : c1 < 2 * (K + 1))
    (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1)) (k2 : d2 < 2 * (K + 1))
    (k3 : d3 < 2 * (K + 1)) (hν : ν < 4) :
    PEq (subst (sS N K) (Tq N (K + 1) t c1 c2 c3 ν d1 d2 d3)) (Tq N (K + 1) (rho (2 * K + 1) t) c1 c2 c3 ν d1 d2 d3) :=
  fun ρ => by
    rw [evP_subst]
    exact time_sh N K ρ t ht c1 c2 c3 d1 d2 d3 ν h1 h2 h3 k1 k2 k3 hν

/-- **the reflected lower time-like plaquette** -/
theorem sθ_Tq (N H a b : Nat) (ha : a < H) (e : a + b + 1 = 2 * H) (c1 c2 c3 d1 d2 d3 ν : Nat) (h1 : c1 < 2 * H)
    (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (k1 : d1 < 2 * H) (k2 : d2 < 2 * H) (k3 : d3 < 2 * H) (hν0 : ν ≠ 0)
    (hν : ν < 4) :
    PEq (subst (LatLim.sθL N H) (Tq N H a c1 c2 c3 ν d1 d2 d3)) (Tq N H b c1 c2 c3 ν d1 d2 d3) :=
  fun ρ => by
    rw [LatLim.ev_θ]
    exact time_plaq N H ρ a b ha e c1 c2 c3 d1 d2 d3 ν h1 h2 h3 k1 k2 k3 hν0 hν

theorem peq_mul (A A' B B' : MP) (hA : PEq A A') (hB : PEq B B') : PEq (mpMul A B) (mpMul A' B') := fun ρ => by
  rw [evP_mul, evP_mul, hA ρ, hB ρ]

theorem subst_mul (s : Nat → MP) (A B : MP) : PEq (subst s (mpMul A B)) (mpMul (subst s A) (subst s B)) := fun ρ => by
  rw [evP_subst, evP_mul, evP_mul, evP_subst, evP_subst]

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **Z_N respects polynomial identity** -/
theorem zng_peq (H : Nat) (β : Q) (F F' : MP) (hF : PEq F F') (N : Nat) : ZNG G h H β F N = ZNG G h H β F' N := by
  unfold ZNG
  rw [WilsonMatch.sumTo_sumR, WilsonMatch.sumTo_sumR]
  refine ExpProdE.sumR_ext ratR _ _ (fun j => ?_) (N + 1)
  show mulQ _ (integG G h H (mpMul F (mpPow (wilsonSumG G H) j))) =
    mulQ _ (integG G h H (mpMul F' (mpPow (wilsonSumG G H) j)))
  rw [integG_eq, integG_eq, integN_peq G h hh _ _ _ (peq_mul F F' (mpPow (wilsonSumG G H) j) (mpPow (wilsonSumG G H) j) hF (fun _ => rfl))]

include hh in
/-- **translation invariance of the plaquette–plaquette integrals** -/
theorem zng_TT (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (N : Nat)
    (s t : Nat) (hs : s < 2 * K + 2) (ht : t < 2 * K + 2) (c1 c2 c3 d1 d2 d3 ν e1 e2 e3 f1 f2 f3 μ : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν : ν < 4)
    (l1 : e1 < 2 * (K + 1)) (l2 : e2 < 2 * (K + 1)) (l3 : e3 < 2 * (K + 1)) (m1 : f1 < 2 * (K + 1))
    (m2 : f2 < 2 * (K + 1)) (m3 : f3 < 2 * (K + 1)) (hμ : μ < 4) :
    ZNG G h (K + 1) β (mpMul (Tq G.N (K + 1) s c1 c2 c3 ν d1 d2 d3) (Tq G.N (K + 1) t e1 e2 e3 μ f1 f2 f3)) N =
      ZNG G h (K + 1) β (mpMul (Tq G.N (K + 1) (rho (2 * K + 1) s) c1 c2 c3 ν d1 d2 d3)
        (Tq G.N (K + 1) (rho (2 * K + 1) t) e1 e2 e3 μ f1 f2 f3)) N := by
  have p : PEq (subst (sS G.N K) (mpMul (Tq G.N (K + 1) s c1 c2 c3 ν d1 d2 d3) (Tq G.N (K + 1) t e1 e2 e3 μ f1 f2 f3)))
      (mpMul (Tq G.N (K + 1) (rho (2 * K + 1) s) c1 c2 c3 ν d1 d2 d3)
        (Tq G.N (K + 1) (rho (2 * K + 1) t) e1 e2 e3 μ f1 f2 f3)) := fun ρ => by
    rw [subst_mul _ _ _ ρ]
    exact peq_mul _ _ _ _ (sS_Tq G.N K s hs c1 c2 c3 d1 d2 d3 ν h1 h2 h3 k1 k2 k3 hν)
      (sS_Tq G.N K t ht e1 e2 e3 f1 f2 f3 μ l1 l2 l3 m1 m2 m3 hμ) ρ
  rw [← zng_peq G h hh (K + 1) β _ _ p N, zng_shift G h hh hgrp hOX K β _ N]

end

end PlaqShift

#print axioms PlaqShift.sS_Tq
#print axioms PlaqShift.sθ_Tq
#print axioms PlaqShift.zng_peq
#print axioms PlaqShift.peq_mul
#print axioms PlaqShift.subst_mul
#print axioms PlaqShift.zng_TT
