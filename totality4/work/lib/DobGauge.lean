/-
  lib/DobGauge.lean — T46 shared library: exponential decay of correlations in lattice gauge theory with a finite gauge group
  at strong coupling (lib/DobFac).  The sites of lib/DobFac are the links, with values in a finite list l of group elements.
    P            a plaquette: a list of links with orientations;  hol t P  the ordered product of the link variables
    φ            the plaquette weight, 1 ≤ φ ≤ F, a φ(x) ≤ (a + e) φ(y) for all x, y: strong coupling means e small against a
    plq          the factors φ(hol t P) over a list Ps of plaquettes
    plq_good     they satisfy the conditions of lib/DobFac
    gauge_decay  with Z the partition function and two links in at most one common plaquette, each link sharing plaquettes
                 with at most D others:  q^R |Z Σ π g f - (Σ π g)(Σ π f)| ≤ Z (Σ π g) U Σ κ
    gauge_check  the numerical conditions for D = 18 (the cubic lattice in four dimensions: 6 plaquettes at each link, 3
                 further links in each) with a = 100, e = 1, G = 1: q = 2, U = 4
  The lattice enters through the hypotheses on Ps only; the group laws are not used.  Finite groups and strong coupling only:
  nothing is claimed for SU(2), for weak coupling or for the continuum limit.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DobFac

namespace LibDobGauge
open LibSum LibSemi LibKernelMix LibDobProd LibDobrushin LibDobChain LibDobGraph LibDobRatio LibDobGibbs LibDobScan LibKernelProd LibDobEq LibDobPair LibDobCov LibDobDecay LibDobFac

variable {X : Type} (l : List X) (x0 : X) (mul : X → X → X) (one : X) (inv : X → X) (φ : X → Nat)

/-- The links of a plaquette. -/
def lks : List (Nat × Bool) → List Nat
  | [] => []
  | (i, _) :: P => i :: lks P

/-- The ordered product around a plaquette. -/
def hol (t : List X) : List (Nat × Bool) → X
  | [] => one
  | (i, o) :: P => mul (cond o (nthD x0 t i) (inv (nthD x0 t i))) (hol t P)

/-- The factors of a list of plaquettes. -/
def plq : List (List (Nat × Bool)) → List (List Nat × (List X → Nat))
  | [] => []
  | P :: Ps => (lks P, fun t => φ (hol x0 mul one inv t P)) :: plq Ps

/-- The product does not see other links. -/
theorem hol_loc (j : Nat) {t t' : List X} (h : Df j t t') : ∀ P, cnt j (lks P) = 0 → hol x0 mul one inv t P = hol x0 mul one inv t' P
  | [], _ => rfl
  | (i, o) :: P, z => by
    have z' := zero_add_zero (show dl j i + cnt j (lks P) = 0 from z)
    have e : nthD x0 t i = nthD x0 t' i := match nthD_df x0 h i with
      | Or.inl q => q
      | Or.inr q => absurd (z'.1.symm.trans q) (fun w => nomatch w)
    show mul (cond o (nthD x0 t i) (inv (nthD x0 t i))) _ = mul (cond o (nthD x0 t' i) (inv (nthD x0 t' i))) _
    rw [e, hol_loc j h P z'.2]

variable (F a e : Nat) (h1 : ∀ x, 1 ≤ φ x) (hF : ∀ x, φ x ≤ F) (hφ : ∀ x y, a * φ x ≤ (a + e) * φ y)

include h1 hF hφ in
theorem plq_good : ∀ Ps, AllG F a e (plq x0 mul one inv φ Ps)
  | [] => trivial
  | P :: Ps => ⟨⟨fun j _ _ h z => congrArg φ (hol_loc x0 mul one inv j h P z), fun _ => h1 _, fun _ => hF _, fun _ _ => hφ _ _⟩, plq_good Ps⟩

/-- The weight of a configuration: the product over the plaquettes. -/
def wt (t : List X) : List (List (Nat × Bool)) → Nat
  | [] => 1
  | P :: Ps => φ (hol x0 mul one inv t P) * wt t Ps

theorem gf_wt (t : List X) : ∀ Ps, gf (plq x0 mul one inv φ Ps) t = wt x0 mul one inv φ t Ps
  | [] => rfl
  | P :: Ps => congrArg (φ (hol x0 mul one inv t P) * ·) (gf_wt t Ps)

section Main
variable (Ps : List (List (Nat × Bool))) (M D N : Nat) (hl : 0 < l.length) (ha : 0 < a) (hN : 0 < N)
  (hM : ∀ i, nf i (plq x0 mul one inv φ Ps) ≤ M) (hn : ∀ j i, mm (plq x0 mul one inv φ Ps) j i ≤ 1)
  (hD : ∀ i, sg (fun j => mm (plq x0 mul one inv φ Ps) j i) (N + 1) ≤ D)
  (f g : List X → Nat) (d κ r : Nat → Nat) (R q U G : Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) (hq : 1 ≤ q)
  (hr : ∀ j i, mm (plq x0 mul one inv φ Ps) j i = 0 ∨ r i ≤ r j + 1) (hd : ∀ j, d j = 0 ∨ (d j ≤ G ∧ r j = R))
  (hg : ∀ i, κ i = 0 → ∀ s b, g (upd s i b) = g s) (hκ : ∀ i, κ i = 0 ∨ r i = 0)
  (hw : D * (e * (2 * a + e)) < (a + e) * (a + e)) (hU : (a + e) * (a + e) * G + D * (e * (2 * a + e)) * q * U ≤ (a + e) * (a + e) * U)

include h1 hF hφ hl ha hN hM hn hD hf hq hr hd hg hκ hw hU in
/-- **Exponential decay of correlations at strong coupling, with constants independent of the lattice size.** -/
theorem gauge_decay :
    q ^ R * (sum natS (fun t => wt x0 mul one inv φ t Ps) (cfg l (N + 1)) * sum natS (fun t => wt x0 mul one inv φ t Ps * g t * f t) (cfg l (N + 1)))
      ≤ q ^ R * (sum natS (fun t => wt x0 mul one inv φ t Ps * g t) (cfg l (N + 1)) * sum natS (fun t => wt x0 mul one inv φ t Ps * f t) (cfg l (N + 1)))
        + sum natS (fun t => wt x0 mul one inv φ t Ps) (cfg l (N + 1))
          * (sum natS (fun t => wt x0 mul one inv φ t Ps * g t) (cfg l (N + 1)) * (U * sg κ (N + 1))) ∧
    q ^ R * (sum natS (fun t => wt x0 mul one inv φ t Ps * g t) (cfg l (N + 1)) * sum natS (fun t => wt x0 mul one inv φ t Ps * f t) (cfg l (N + 1)))
      ≤ q ^ R * (sum natS (fun t => wt x0 mul one inv φ t Ps) (cfg l (N + 1)) * sum natS (fun t => wt x0 mul one inv φ t Ps * g t * f t) (cfg l (N + 1)))
        + sum natS (fun t => wt x0 mul one inv φ t Ps) (cfg l (N + 1))
          * (sum natS (fun t => wt x0 mul one inv φ t Ps * g t) (cfg l (N + 1)) * (U * sg κ (N + 1))) := by
  have hF1 : 1 ≤ F := Nat.le_trans (h1 x0) (hF x0)
  have t := fac_decay l x0 F a e M (plq x0 mul one inv φ Ps) (plq_good x0 mul one inv φ F a e h1 hF hφ Ps) hl hF1 hM ha hn D N hD hN f g d κ r R q U G
    hf hq hr hd hg hκ hw hU
  have e1 := sum_ext natS (gf (plq x0 mul one inv φ Ps)) (fun t => wt x0 mul one inv φ t Ps) (fun t => gf_wt x0 mul one inv φ t Ps) (cfg l (N + 1))
  have e2 : ∀ h : List X → Nat, sum natS (fun t => gf (plq x0 mul one inv φ Ps) t * h t) (cfg l (N + 1)) = sum natS (fun t => wt x0 mul one inv φ t Ps * h t) (cfg l (N + 1)) :=
    fun h => sum_ext natS _ _ (fun t => congrArg (· * h t) (gf_wt x0 mul one inv φ t Ps)) _
  have e3 := sum_ext natS (fun t => gf (plq x0 mul one inv φ Ps) t * g t * f t) (fun t => wt x0 mul one inv φ t Ps * g t * f t)
    (fun t => congrArg (· * g t * f t) (gf_wt x0 mul one inv φ t Ps)) (cfg l (N + 1))
  rw [e1, e2 g, e2 f, e3] at t
  exact t

end Main

/-- **The numerical conditions for the four-dimensional cubic lattice, D = 18.** -/
theorem gauge_check : 18 * (1 * (2 * 100 + 1)) < (100 + 1) * (100 + 1) ∧
    (100 + 1) * (100 + 1) * 1 + 18 * (1 * (2 * 100 + 1)) * 2 * 4 ≤ (100 + 1) * (100 + 1) * 4 := by decide

end LibDobGauge

#print axioms LibDobGauge.hol_loc
#print axioms LibDobGauge.plq_good
#print axioms LibDobGauge.gf_wt
#print axioms LibDobGauge.gauge_decay
#print axioms LibDobGauge.gauge_check
