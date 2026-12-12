/-
  ym/WilsonMatch — T45C-g1 step 37 (Wilson weight, part 5): the truncated Wilson partition sums of
  stmt/clay/WilsonG (ZNG) are integrals of a truncated exponential of a sum of plaquette codes, the form of
  ym/ExpProdE.  For a code-indexed Haar structure H, codes F, W, X_p with Σ_{p<P} X_p = β W (pointwise):
      I(F · E_N(Σ_p X_p)) = Σ_{j≤N} c_j β^j I(F W^j)                                     (I_exp)
  and in the polynomial model of (G, h) on the box of half-side H0, with W = wilsonSumG = Σ_p Re tr U_p / N and
  X_p = β w_p (w_p = ym/PlaqW.wM, the plaquettes listed by plaqL in the order of wilsonSumG):
      ZNG(F, N) = I(F · E_N(Σ_p β w_p))                                                       (zng_exp)
    pwR_mul, ev_powC         (ab)^n = a^n b^n, ev (W^n) = (ev W)^n
    I_exp                    the generic identity
    quads, plaqL, wsum_ev    the plaquette list, Σ_p w_p = W
    zng_exp                  the Wilson sums of T45C as integrals of E_N(Σ_p β w_p)
  Lean 4 core only, no axioms.
-/
import ym.ExpRat
import ym.PlaqW
import stmt.clay.WilsonG

namespace WilsonMatch

open YMChain hiding Site sites up planes tsh
open HaarE BoundE LinkIntegral ExpProdE

section gen
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L)

theorem pwR_mul (a b : R) : ∀ n, pwR K (K.mul a b) n = K.mul (pwR K a n) (pwR K b n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pwR K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pwR K a n) a) (K.mul (pwR K b n) b)
    rw [pwR_mul a b n]
    generalize pwR K a n = u; generalize pwR K b n = w
    lib_ring

theorem ev_powC (W : H.A) (y : List G) : ∀ n, H.ev (PowCertE.powC K O H W n) y = pwR K (H.ev W y) n
  | 0 => H.ev_const _ _
  | n + 1 => by
    show H.ev (H.mul (PowCertE.powC K O H W n) W) y = _
    rw [H.ev_mul, ev_powC W y n]; rfl

theorem I_mul_zero (F : H.A) : H.I (H.mul F (H.const K.zero)) = K.zero := by
  rw [H.I_ext _ (H.const K.zero) (fun y => by ev_norm; lib_ring), I_zero K O H]

variable (cf : Nat → R)

/-- **the integral against a truncated exponential of a sum** -/
theorem I_exp (F W : H.A) (β : R) (X : Nat → H.A) (P : Nat)
    (hX : ∀ y, sumR K (fun p => H.ev (X p) y) P = K.mul β (H.ev W y)) : ∀ n,
    H.I (H.mul F (evA K O H X (sumE K (fun k => .mul (.c (cf k)) (powE K (sumV K P) k)) n)))
      = sumR K (fun j => K.mul (K.mul (cf j) (pwR K β j)) (H.I (H.mul F (PowCertE.powC K O H W j)))) n
  | 0 => I_mul_zero K O H F
  | n + 1 => by
    have ih := I_exp F W β X P hX n
    show H.I (H.mul F (H.add (evA K O H X (sumE K (fun k => .mul (.c (cf k)) (powE K (sumV K P) k)) n))
        (H.mul (H.const (cf n)) (evA K O H X (powE K (sumV K P) n))))) = _
    rw [H.I_ext _ (H.add (H.mul F (evA K O H X (sumE K (fun k => .mul (.c (cf k)) (powE K (sumV K P) k)) n)))
        (H.mul (H.const (K.mul (cf n) (pwR K β n))) (H.mul F (PowCertE.powC K O H W n)))) (fun y => by
      ev_norm
      rw [ev_evA, ev_evA, powE_ev, sumV_ev, hX y, ev_powC, pwR_mul]
      generalize H.ev F y = f
      generalize evR K (fun i => H.ev (X i) y) (sumE K (fun k => .mul (.c (cf k)) (powE K (sumV K P) k)) n) = s
      generalize pwR K β n = b; generalize pwR K (H.ev W y) n = w
      lib_ring), H.I_add, H.I_smul, ih]
    rfl

end gen

/-! ## the polynomial model -/

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg PlaqCert PlaqW Open.YangMillsC.RatORing

/-- the plaquettes of the box as link quadruples (a, b, c, d), U_p = U_a U_b U_c* U_d*, in the order of wilsonSumG -/
def quads (H0 : Nat) (z : Site) : List (Nat × Nat × Nat × Nat) :=
  planes.map (fun pl => (linkIdx H0 z pl.1, linkIdx H0 (z.sh H0 pl.1) pl.2, linkIdx H0 (z.sh H0 pl.2) pl.1, linkIdx H0 z pl.2))

def plaqL (H0 : Nat) : List (Nat × Nat × Nat × Nat) := (sites H0).foldr (fun z acc => quads H0 z ++ acc) []

/-- the p-th element (default (0,0,0,0)) -/
def nthQ : List (Nat × Nat × Nat × Nat) → Nat → Nat × Nat × Nat × Nat
  | [], _ => (0, 0, 0, 0)
  | q :: _, 0 => q
  | _ :: l, p + 1 => nthQ l p

/-- Re tr of the plaquette of a quadruple -/
def rq (N : Nat) (q : Nat × Nat × Nat × Nat) : MP := rtrM N (PlaqCert.plaqM N q.1 q.2.1 q.2.2.1 q.2.2.2)

theorem sumR_nth (f : Nat × Nat × Nat × Nat → Q) : ∀ l : List (Nat × Nat × Nat × Nat),
    ExpProdE.sumR ratR (fun p => f (nthQ l p)) l.length = l.foldr (fun q acc => ratR.add (f q) acc) ratR.zero
  | [] => rfl
  | q :: l => by
    show ExpProdE.sumR ratR (fun p => f (nthQ (q :: l) p)) (l.length + 1) = ratR.add (f q) (l.foldr (fun q acc => ratR.add (f q) acc) ratR.zero)
    rw [ExpProdE.sumR_split]
    show ratR.add (f q) (ExpProdE.sumR ratR (fun p => f (nthQ l p)) l.length) = _
    rw [sumR_nth f l]

theorem foldr_app (f : Nat × Nat × Nat × Nat → Q) (l1 l2 : List (Nat × Nat × Nat × Nat)) :
    (l1 ++ l2).foldr (fun q acc => ratR.add (f q) acc) ratR.zero
      = ratR.add (l1.foldr (fun q acc => ratR.add (f q) acc) ratR.zero) (l2.foldr (fun q acc => ratR.add (f q) acc) ratR.zero) := by
  induction l1 with
  | nil =>
    show l2.foldr (fun q acc => ratR.add (f q) acc) ratR.zero = ratR.add ratR.zero _
    generalize l2.foldr (fun q acc => ratR.add (f q) acc) ratR.zero = c
    lib_ring
  | cons q l ih =>
    show ratR.add (f q) ((l ++ l2).foldr (fun q acc => ratR.add (f q) acc) ratR.zero) = ratR.add (ratR.add (f q) _) _
    rw [ih]
    generalize f q = a; generalize l.foldr (fun q acc => ratR.add (f q) acc) ratR.zero = b
    generalize l2.foldr (fun q acc => ratR.add (f q) acc) ratR.zero = c
    lib_ring

theorem evP_mpSum (ρ : Nat → Q) : ∀ ps : List MP, evP ρ (mpSum ps) = ps.foldr (fun p acc => ratR.add (evP ρ p) acc) ratR.zero
  | [] => rfl
  | p :: ps => by
    show evP ρ (mpAdd p (mpSum ps)) = _
    rw [evP_add, evP_mpSum ρ ps]; rfl

theorem foldr_ext (f g : Nat × Nat × Nat × Nat → Q) (e : ∀ q, f q = g q) : ∀ l : List (Nat × Nat × Nat × Nat),
    l.foldr (fun q acc => ratR.add (f q) acc) ratR.zero = l.foldr (fun q acc => ratR.add (g q) acc) ratR.zero
  | [] => rfl
  | q :: l => by
    show ratR.add (f q) _ = ratR.add (g q) _
    rw [e q, foldr_ext f g e l]

theorem foldr_smul (c : Q) (f : Nat × Nat × Nat × Nat → Q) : ∀ l : List (Nat × Nat × Nat × Nat),
    l.foldr (fun q acc => ratR.add (ratR.mul c (f q)) acc) ratR.zero
      = ratR.mul c (l.foldr (fun q acc => ratR.add (f q) acc) ratR.zero)
  | [] => by show ratR.zero = ratR.mul c ratR.zero; lib_ring
  | q :: l => by
    show ratR.add (ratR.mul c (f q)) _ = ratR.mul c (ratR.add (f q) _)
    rw [foldr_smul c f l]
    generalize f q = a; generalize l.foldr (fun q acc => ratR.add (f q) acc) ratR.zero = b
    lib_ring

theorem nQ_qN : ∀ N, nQ N = qN N
  | 0 => rfl
  | N + 1 => by rw [nQ_succ, AltFact.qN_succ, nQ_qN N]

/-- w_p = Re tr U_p / N -/
theorem wM_ev (N : Nat) (hN : 0 < N) (ρ : Nat → Q) (q : Nat × Nat × Nat × Nat) :
    evP ρ (wM N q.1 q.2.1 q.2.2.1 q.2.2.2) = ratR.mul (qdiv oneQ (qN N)) (evP ρ (rq N q)) := by
  unfold wM
  rw [evP_mul, evP_C, evP_add]
  show ratR.mul (invQ (ratR.add (nQ N) (nQ N))) (ratR.add (evP ρ (rq N q)) (evP ρ (rq N q)))
    = ratR.mul (ratR.mul oneQ (invQ (qN N))) (evP ρ (rq N q))
  have h2 := two_nQ_ne N hN
  have hk : ratR.mul (invQ (ratR.add (nQ N) (nQ N))) (ratR.add (nQ N) (nQ N)) = ratR.one :=
    (ratR.mul_comm _ _).trans (mul_invQ _ h2)
  rw [nQ_qN] at hk
  have hn : qN N ≠ zeroQ := by
    cases N with
    | zero => exact absurd hN (Nat.lt_irrefl 0)
    | succ M => exact AltFact.qN_ne M
  have hi : ratR.mul (qN N) (invQ (qN N)) = ratR.one := mul_invQ _ hn
  rw [nQ_qN]
  generalize evP ρ (rq N q) = t
  generalize invQ (ratR.add (qN N) (qN N)) = k at hk ⊢
  generalize invQ (qN N) = i at hi ⊢
  generalize qN N = n at hk hi ⊢
  have e1 : ratR.mul k (ratR.add t t) = ratR.mul (ratR.mul k (ratR.add t t)) (ratR.mul n i) := by rw [hi]; lib_ring
  rw [e1, show ratR.mul (ratR.mul k (ratR.add t t)) (ratR.mul n i) = ratR.mul (ratR.mul k (ratR.add n n)) (ratR.mul t i)
    from by lib_ring, hk]
  show _ = ratR.mul (ratR.mul ratR.one i) t
  lib_ring

/-- the plaquettes at the sites of a list, in the order of wilsonSumG -/
theorem sites_sum (G : GG) (H0 : Nat) (ρ : Nat → Q) : ∀ l : List Site,
    evP ρ (mpSum (l.map (fun z => mpSum (planes.map (fun pl => reTr G.N (plaqM G H0 z pl.1 pl.2))))))
      = (l.foldr (fun z acc => quads H0 z ++ acc) []).foldr (fun q acc => ratR.add (evP ρ (rq G.N q)) acc) ratR.zero
  | [] => rfl
  | z :: l => by
    show evP ρ (mpAdd (mpSum (planes.map (fun pl => reTr G.N (plaqM G H0 z pl.1 pl.2))))
        (mpSum (l.map (fun z => mpSum (planes.map (fun pl => reTr G.N (plaqM G H0 z pl.1 pl.2)))))))
      = (quads H0 z ++ l.foldr (fun z acc => quads H0 z ++ acc) []).foldr (fun q acc => ratR.add (evP ρ (rq G.N q)) acc) ratR.zero
    rw [evP_add, sites_sum G H0 ρ l, foldr_app, evP_mpSum]
    rfl

/-- **Σ_p w_p = W** (W = wilsonSumG, N ≥ 1) -/
theorem wsum_ev (G : GG) (hN : 0 < G.N) (H0 : Nat) (ρ : Nat → Q) :
    ExpProdE.sumR ratR (fun p => evP ρ (wM G.N (nthQ (plaqL H0) p).1 (nthQ (plaqL H0) p).2.1
        (nthQ (plaqL H0) p).2.2.1 (nthQ (plaqL H0) p).2.2.2)) (plaqL H0).length
      = evP ρ (wilsonSumG G H0) := by
  rw [sumR_nth (fun q => evP ρ (wM G.N q.1 q.2.1 q.2.2.1 q.2.2.2)) (plaqL H0),
    foldr_ext _ _ (wM_ev G.N hN ρ) (plaqL H0), foldr_smul]
  unfold wilsonSumG
  rw [evP_scale, sites_sum G H0 ρ (sites H0)]
  show _ = ratR.mul (ratR.mul (qdiv oneQ (qN G.N)) ratR.one) _
  rw [show ratR.mul (qdiv oneQ (qN G.N)) ratR.one = qdiv oneQ (qN G.N) from by
    generalize qdiv oneQ (qN G.N) = c; lib_ring]
  rfl

theorem sumTo_sumR (f : Nat → Q) : ∀ n, sumTo f n = ExpProdE.sumR ratR f n
  | 0 => rfl
  | n + 1 => by show addQ (sumTo f n) (f n) = ratR.add (ExpProdE.sumR ratR f n) (f n); rw [sumTo_sumR f n]; rfl

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

theorem mpPow_powC (L : Nat) (W : MP) : ∀ j, mpPow W j = PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L) W j
  | 0 => rfl
  | j + 1 => by
    show mpMul (mpPow W j) W = mpMul (PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L) W j) W
    rw [mpPow_powC L W j]

/-- the plaquette codes X_p = β w_p -/
def Xp (H0 : Nat) (β : Q) (p : Nat) : MP :=
  mpMul (mpC β) (wM G.N (nthQ (plaqL H0) p).1 (nthQ (plaqL H0) p).2.1 (nthQ (plaqL H0) p).2.2.1 (nthQ (plaqL H0) p).2.2.2)

/-- **the Wilson sums of T45C are integrals of E_N(Σ_p β w_p)** in the polynomial model of (G, h) -/
theorem zng_exp (hN : 0 < G.N) (H0 : Nat) (β : Q) (F : MP) (N : Nat) :
    ZNG G h H0 β F N = (HaarGenE.haarGen G h hh (nLinks H0)).I (mpMul F
      (evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Xp G H0 β)
        (expE ratR ExpRat.cfQ N (sumV ratR (plaqL H0).length)))) := by
  have hX : ∀ y, ExpProdE.sumR ratR (fun p => (HaarGenE.haarGen G h hh (nLinks H0)).ev (Xp G H0 β p) y) (plaqL H0).length
      = ratR.mul β ((HaarGenE.haarGen G h hh (nLinks H0)).ev (wilsonSumG G H0) y) := fun y => by
    show ExpProdE.sumR ratR (fun p => evP (HaarGenI.valOf (2 * G.N * G.N) y) (Xp G H0 β p)) (plaqL H0).length
      = ratR.mul β (evP (HaarGenI.valOf (2 * G.N * G.N) y) (wilsonSumG G H0))
    rw [← wsum_ev G hN H0, ← ExpProdE.sumR_smul]
    exact ExpProdE.sumR_ext ratR _ _ (fun p => by
      show evP _ (mpMul (mpC β) _) = _
      rw [evP_mul, evP_C]; rfl) _
  have e := I_exp ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ExpRat.cfQ F (wilsonSumG G H0) β (Xp G H0 β)
    (plaqL H0).length hX (N + 1)
  show _ = (HaarGenE.haarGen G h hh (nLinks H0)).I ((HaarGenE.haarGen G h hh (nLinks H0)).mul F
    (evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Xp G H0 β)
    (sumE ratR (fun k => .mul (.c (ExpRat.cfQ k)) (powE ratR (sumV ratR (plaqL H0).length) k)) (N + 1))))
  rw [e]
  unfold ZNG
  rw [sumTo_sumR]
  refine ExpProdE.sumR_ext ratR _ _ (fun j => ?_) (N + 1)
  show mulQ _ (integG G h H0 _) = _
  rw [ExpRat.coef_eq, HaarGenP.integG_eq, mpPow_powC G h hh (nLinks H0)]
  rfl

end

end WilsonMatch

#print axioms WilsonMatch.pwR_mul
#print axioms WilsonMatch.ev_powC
#print axioms WilsonMatch.I_exp
#print axioms WilsonMatch.sumR_nth
#print axioms WilsonMatch.foldr_app
#print axioms WilsonMatch.evP_mpSum
#print axioms WilsonMatch.wM_ev
#print axioms WilsonMatch.sites_sum
#print axioms WilsonMatch.wsum_ev
#print axioms WilsonMatch.zng_exp
