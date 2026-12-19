/-
  lib/DobPair.lean — T46 shared library: Gibbs weights of pair interactions on a finite graph are the equilibrium of the
  one-site heat-bath updates (lib/DobGibbs, lib/DobEq).
    E            a list of edges (u, v) without loops;  nbE E i  the neighbours of i
    gw2 s        the Gibbs weight Π_((u, v) in E) φ(s_u, s_v), φ symmetric
    factor       gw2 (upd s i b) = rest E i s * Π_(k in nbE E i) φ(s_k, b)
    bal          gw2 is in detailed balance with the heat-bath weights hb
    gibbs_up, gibbs_lo  the updates approach the Gibbs average from every state, with explicit error
    gibbs_unique at weak interaction, D e (2 a + e) < (a + e)^2, every weight in detailed balance is proportional to gw2
                 on observables of finite oscillation
    ring_check   the hypotheses hold for the ring of four sites with φ = 9 (equal values) and 8 (different values)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DobEq

namespace LibDobPair
open LibSum LibSemi LibKernelMix LibDobProd LibDobrushin LibDobChain LibDobGraph LibDobRatio LibDobGibbs LibDobScan LibKernelProd LibDobEq

variable {X : Type} (l : List X) (x0 : X) (φ : X → X → Nat)

/-! ## Reading and writing one site -/

theorem dl_eq : ∀ i u, dl i u = 1 → u = i
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | i + 1, u + 1, h => congrArg (· + 1) (dl_eq i u h)

theorem dl_comm : ∀ i u, dl i u = dl u i
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | i + 1, u + 1 => dl_comm i u

theorem get_ne (b : X) : ∀ (s : List X) (i u : Nat), dl i u = 0 → nthD x0 (upd s i b) u = nthD x0 s u
  | [], _, _, _ => rfl
  | _ :: _, 0, 0, h => nomatch h
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: c, i + 1, u + 1, h => get_ne b c i u h

theorem get_eq (b : X) : ∀ (s : List X) (i : Nat), i < s.length → nthD x0 (upd s i b) i = b
  | [], _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: c, i + 1, h => get_eq b c i (Nat.le_of_succ_le_succ h)

theorem upd_self : ∀ (s : List X) (i : Nat), upd s i (nthD x0 s i) = s
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: c, i + 1 => congrArg (a :: ·) (upd_self c i)

/-! ## The Gibbs weight -/

def gw2 (s : List X) : List (Nat × Nat) → Nat
  | [] => 1
  | (u, v) :: E => φ (nthD x0 s u) (nthD x0 s v) * gw2 s E

/-- The neighbours of i. -/
def nbE (i : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (u, v) :: E => match dl i u with
    | 0 => match dl i v with
      | 0 => nbE i E
      | _ + 1 => u :: nbE i E
    | _ + 1 => v :: nbE i E

/-- The product over the edges that do not touch i. -/
def rest (s : List X) (i : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (u, v) :: E => match dl i u with
    | 0 => match dl i v with
      | 0 => φ (nthD x0 s u) (nthD x0 s v) * rest s i E
      | _ + 1 => rest s i E
    | _ + 1 => rest s i E

/-- No loops. -/
def NL : List (Nat × Nat) → Prop
  | [] => True
  | (u, v) :: E => dl u v = 0 ∧ NL E

theorem cases3 (i u v : Nat) (h : dl u v = 0) : (dl i u = 0 ∧ dl i v = 0) ∨ (dl i u = 0 ∧ dl i v = 1) ∨ (dl i u = 1 ∧ dl i v = 0) := by
  cases dl_or i u with
  | inl p => cases dl_or i v with
    | inl q => exact Or.inl ⟨p, q⟩
    | inr q => exact Or.inr (Or.inl ⟨p, q⟩)
  | inr p => exact Or.inr (Or.inr ⟨p, by rw [← dl_eq i u p]; exact h⟩)

/-- **One site against the rest.** -/
theorem factor (hs : ∀ x y, φ x y = φ y x) (s : List X) (i : Nat) (hi : i < s.length) (b : X) :
    ∀ E, NL E → gw2 x0 φ (upd s i b) E = rest x0 φ s i E * pr x0 φ s (nbE i E) b
  | [], _ => rfl
  | (u, v) :: E, h => by
    have ih := factor hs s i hi b E h.2
    show φ (nthD x0 (upd s i b) u) (nthD x0 (upd s i b) v) * gw2 x0 φ (upd s i b) E = _
    rw [ih]
    rcases cases3 i u v h.1 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
    · rw [get_ne x0 b s i u p, get_ne x0 b s i v q]
      simp only [rest, nbE, p, q]
      generalize φ (nthD x0 s u) (nthD x0 s v) = x; generalize rest x0 φ s i E = y; generalize pr x0 φ s (nbE i E) b = z; lib_nat
    · rw [get_ne x0 b s i u p, dl_eq i v q, get_eq x0 b s i hi]
      rw [dl_eq i v q] at q
      simp only [rest, nbE, p, q, pr]
      generalize φ (nthD x0 s u) b = x; generalize rest x0 φ s i E = y; generalize pr x0 φ s (nbE i E) b = z; lib_nat
    · rw [get_ne x0 b s i v q, dl_eq i u p, get_eq x0 b s i hi, hs b]
      rw [dl_eq i u p] at p
      simp only [rest, nbE, p, pr]
      generalize φ (nthD x0 s v) b = x; generalize rest x0 φ s i E = y; generalize pr x0 φ s (nbE i E) b = z; lib_nat

/-- The neighbour product does not see the site itself. -/
theorem pr_upd (s : List X) (i : Nat) (c b : X) : ∀ E, NL E → pr x0 φ (upd s i c) (nbE i E) b = pr x0 φ s (nbE i E) b
  | [], _ => rfl
  | (u, v) :: E, h => by
    have ih := pr_upd s i c b E h.2
    rcases cases3 i u v h.1 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
    · simp only [nbE, p, q]; exact ih
    · simp only [nbE, p, q, pr]; rw [ih, get_ne x0 c s i u p]
    · simp only [nbE, p, pr]; rw [ih, get_ne x0 c s i v q]

/-! ## Detailed balance -/

variable (nb : Nat → List Nat) (F a e D : Nat) (E : List (Nat × Nat)) (hE : NL E) (hs : ∀ x y, φ x y = φ y x)

include hE hs in
/-- **Detailed balance for the heat-bath weights.** -/
theorem bal (L : Nat) (hnb : ∀ i, i < L → nb i = nbE i E) : Bal x0 (hb l x0 φ nb F a e D) L (fun s => gw2 x0 φ s E) := by
  intro i hi s hL b
  have hi' : i < s.length := Nat.le_trans hi (Nat.le_of_eq hL.symm)
  have k1 : gw2 x0 φ s E = rest x0 φ s i E * pr x0 φ s (nbE i E) (nthD x0 s i) := by
    have q := factor x0 φ hs s i hi' (nthD x0 s i) E hE
    rw [upd_self] at q; exact q
  show gw2 x0 φ s E * ((a + e) * (a + e) * (pr x0 φ s (nb i) b * cof (l.length * F ^ D) (sum natS (pr x0 φ s (nb i)) l)))
    = gw2 x0 φ (upd s i b) E * ((a + e) * (a + e) * (pr x0 φ (upd s i b) (nb i) (nthD x0 s i)
        * cof (l.length * F ^ D) (sum natS (pr x0 φ (upd s i b) (nb i)) l)))
  rw [hnb i hi, sum_ext natS (pr x0 φ (upd s i b) (nbE i E)) (pr x0 φ s (nbE i E)) (fun c => pr_upd x0 φ s i b c E hE) l,
    pr_upd x0 φ s i b (nthD x0 s i) E hE, factor x0 φ hs s i hi' b E hE, k1]
  generalize cof (l.length * F ^ D) (sum natS (pr x0 φ s (nbE i E)) l) = x; generalize rest x0 φ s i E = y
  generalize pr x0 φ s (nbE i E) (nthD x0 s i) = z; generalize pr x0 φ s (nbE i E) b = t; lib_nat

section Main
variable (h1 : ∀ x b, 1 ≤ φ x b) (hF : ∀ x b, φ x b ≤ F) (hl : 0 < l.length) (hD : ∀ i, (nb i).length = D)
  (hn : ∀ j i, cnt j (nb i) ≤ 1) (ha : 0 < a) (hφ : ∀ x x' b, a * φ x b ≤ (a + e) * φ x' b)
  (N : Nat) (hnb : ∀ i, i < N + 1 → nb i = nbE i E)
  (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j)

/-- The one-site total. -/
def WW : Nat := (a + e) * (a + e) * BB l F D

/-- The Dobrushin constant. -/
def AA : Nat := D * (e * (2 * a + e) * BB l F D)

include hE hs h1 hF hl hD hn ha hφ hnb hf in
/-- **Approach to the Gibbs average, from above.** -/
theorem gibbs_up (n : Nat) (s : List X) (hL : s.length = N + 1) :
    sum natS (fun s => gw2 x0 φ s E) (cfg l (N + 1)) * Sn l (hb l x0 φ nb F a e D) (N + 1) f n s
      ≤ ((N + 1) * WW l F a e D) ^ n * sum natS (fun s => gw2 x0 φ s E * f s) (cfg l (N + 1))
        + sum natS (fun s => gw2 x0 φ s E) (cfg l (N + 1)) * ((N * WW l F a e D + AA l F a e D) ^ n * sg d (N + 1)) :=
  eq_up l x0 (hb l x0 φ nb F a e D) (WW l F a e D) (fun j i => e * (2 * a + e) * BB l F D * cnt j (nb i))
    (hb_total l x0 φ nb F a e D h1 hF hl hD) (hb_tv l x0 φ nb F a e D h1 hF hl hD hn ha hφ) N (AA l F a e D)
    (cnt_col nb (e * (2 * a + e) * BB l F D) D hD (N + 1)) f d hf _ (bal l x0 φ nb F a e D E hE hs (N + 1) hnb) n s hL

include hE hs h1 hF hl hD hn ha hφ hnb hf in
/-- **Approach to the Gibbs average, from below.** -/
theorem gibbs_lo (n : Nat) (s : List X) (hL : s.length = N + 1) :
    ((N + 1) * WW l F a e D) ^ n * sum natS (fun s => gw2 x0 φ s E * f s) (cfg l (N + 1))
      ≤ sum natS (fun s => gw2 x0 φ s E) (cfg l (N + 1)) * Sn l (hb l x0 φ nb F a e D) (N + 1) f n s
        + sum natS (fun s => gw2 x0 φ s E) (cfg l (N + 1)) * ((N * WW l F a e D + AA l F a e D) ^ n * sg d (N + 1)) :=
  eq_lo l x0 (hb l x0 φ nb F a e D) (WW l F a e D) (fun j i => e * (2 * a + e) * BB l F D * cnt j (nb i))
    (hb_total l x0 φ nb F a e D h1 hF hl hD) (hb_tv l x0 φ nb F a e D h1 hF hl hD hn ha hφ) N (AA l F a e D)
    (cnt_col nb (e * (2 * a + e) * BB l F D) D hD (N + 1)) f d hf _ (bal l x0 φ nb F a e D E hE hs (N + 1) hnb) n s hL

theorem AA_lt (hw : D * (e * (2 * a + e)) < (a + e) * (a + e)) : AA l F a e D < WW l F a e D := by
  have q := Nat.mul_le_mul hw (Nat.le_refl (BB l F D))
  refine Nat.le_trans ?_ q
  have pos : 1 ≤ BB l F D := fac_pos _
  refine Nat.le_trans (Nat.add_le_add (Nat.le_refl (AA l F a e D)) pos) (Nat.le_of_eq ?_)
  show D * (e * (2 * a + e) * BB l F D) + BB l F D = (D * (e * (2 * a + e)) + 1) * BB l F D
  generalize BB l F D = x; lib_nat

include hE hs h1 hF hl hD hn ha hφ hnb hf in
/-- **Uniqueness at weak interaction.** -/
theorem gibbs_unique (hN : 0 < N) (hw : D * (e * (2 * a + e)) < (a + e) * (a + e)) (ρ : List X → Nat)
    (hρ : Bal x0 (hb l x0 φ nb F a e D) (N + 1) ρ) :
    sum natS (fun s => gw2 x0 φ s E) (cfg l (N + 1)) * sum natS (fun s => ρ s * f s) (cfg l (N + 1))
      = sum natS ρ (cfg l (N + 1)) * sum natS (fun s => gw2 x0 φ s E * f s) (cfg l (N + 1)) :=
  have lt := AA_lt l F a e D hw
  unique l x0 (hb l x0 φ nb F a e D) (WW l F a e D) (fun j i => e * (2 * a + e) * BB l F D * cnt j (nb i))
    (hb_total l x0 φ nb F a e D h1 hF hl hD) (hb_tv l x0 φ nb F a e D h1 hF hl hD hn ha hφ) N (AA l F a e D)
    (cnt_col nb (e * (2 * a + e) * BB l F D) D hD (N + 1)) f d hf lt
    (Nat.le_trans (Nat.mul_le_mul hN (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) lt)) (Nat.le_add_right _ _))
    _ ρ (bal l x0 φ nb F a e D E hE hs (N + 1) hnb) hρ

end Main

/-! ## The ring of four sites -/

def ringE : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 0)]

def ringN : Nat → List Nat
  | 0 => [1, 3]
  | 1 => [0, 2]
  | 2 => [1, 3]
  | 3 => [2, 0]
  | _ + 4 => [0, 1]

def ph (x b : Bool) : Nat := cond (xor x b) 8 9

/-- **The hypotheses hold for the ring.** -/
theorem ring_check : NL ringE ∧ (∀ x y, ph x y = ph y x) ∧ (∀ i, (ringN i).length = 2) ∧ (∀ j i, cnt j (ringN i) ≤ 1) ∧
    (∀ x x' b, 8 * ph x b ≤ (8 + 1) * ph x' b) ∧ (∀ i, i < 3 + 1 → ringN i = nbE i ringE) ∧ 2 * (1 * (2 * 8 + 1)) < (8 + 1) * (8 + 1) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, trivial⟩, by decide, fun i => ?_, fun j i => ?_, by decide, fun i h => ?_, by decide⟩
  · match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | _ + 4 => rfl
  · match i with
    | 0 => match j with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | _ + 4 => exact Nat.zero_le 1
    | 1 => match j with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | _ + 3 => exact Nat.zero_le 1
    | 2 => match j with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | _ + 4 => exact Nat.zero_le 1
    | 3 => match j with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | _ + 3 => exact Nat.zero_le 1
    | _ + 4 => match j with
      | 0 => exact Nat.le_refl 1
      | 1 => exact Nat.le_refl 1
      | _ + 2 => exact Nat.zero_le 1
  · match i, h with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | k + 4, h => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))) (Nat.not_succ_le_zero k)

end LibDobPair

#print axioms LibDobPair.dl_eq
#print axioms LibDobPair.dl_comm
#print axioms LibDobPair.get_ne
#print axioms LibDobPair.get_eq
#print axioms LibDobPair.upd_self
#print axioms LibDobPair.cases3
#print axioms LibDobPair.factor
#print axioms LibDobPair.pr_upd
#print axioms LibDobPair.bal
#print axioms LibDobPair.gibbs_up
#print axioms LibDobPair.gibbs_lo
#print axioms LibDobPair.AA_lt
#print axioms LibDobPair.gibbs_unique
#print axioms LibDobPair.ring_check
