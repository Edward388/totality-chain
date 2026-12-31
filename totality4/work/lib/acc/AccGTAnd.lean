/-
  lib/acc/AccGTAnd.lean — T46 shared library, P vs NP cell 5' (round 1648, MixLB route (f3), step 1): bounded
  fan-in AND gates and NOT gates over mod-p sums of terms. If the gates F j are RepU (T terms over t forms,
  AccGTLayer.RepU), then an AND of d of them (andG, the gate u reads F (σ u q) for q < d) is a RepU with T^d terms
  over d t forms (and_rep), and NOT F is a RepU with T + 1 terms (not_rep). The product of d sums is expanded by
  the base-T digits of the term index (prodS_expand, factor q gets digit q), the product of d congruences keeps an
  explicit quotient (prodC_shift), and the residue list is read chunk by chunk as in AccGTLayer (rdA_eq).
  With layer_rep this covers circuits of MOD_p, AND_d and NOT gates over MOD_m-type bottom gates.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTLayer

namespace LibAccGTAnd
open LibMod LibAccGTClust LibAccGTGlue LibAccGTPowZ LibAccGTLayer
open LibAccBlkSum (blk_md blk_dv)
open LibDerange (ble_true ble_false)
open LibAccGTTop (dg)

/-- AND of f 0, …, f (d-1). -/
def andL : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | d + 1, f => f 0 && andL d (fun q => f (q + 1))

/-- product of d integers, head first. -/
def prodN : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | d + 1, f => f 0 * prodN d (fun q => f (q + 1))

theorem bv_and (d : Nat) : ∀ f : Nat → Bool, ((bv (andL d f) : Nat) : Int) = prodN d (fun q => ((bv (f q) : Nat) : Int)) := by
  induction d with
  | zero => intro f; rfl
  | succ d ih =>
    intro f
    show ((bv (f 0 && andL d (fun q => f (q + 1))) : Nat) : Int) =
      ((bv (f 0) : Nat) : Int) * prodN d (fun q => ((bv (f (q + 1)) : Nat) : Int))
    rw [← ih (fun q => f (q + 1))]
    cases f 0 <;> cases andL d (fun q => f (q + 1)) <;> rfl

theorem prodN_congr (d : Nat) : ∀ f g : Nat → Int, (∀ q, q < d → f q = g q) → prodN d f = prodN d g := by
  induction d with
  | zero => intro _ _ _; rfl
  | succ d ih =>
    intro f g h
    show f 0 * prodN d (fun q => f (q + 1)) = g 0 * prodN d (fun q => g (q + 1))
    rw [h 0 (Nat.zero_lt_succ d), ih (fun q => f (q + 1)) (fun q => g (q + 1))
      (fun q hq => h (q + 1) (Nat.succ_lt_succ hq))]

/-- the term of the product expansion: factor q takes digit q of i. -/
def prodG (u : Nat → Nat → Int) (n : Nat) : Nat → Nat → Int
  | _, 0 => 1
  | i, e + 1 => u 0 (md n i) * prodG (fun q => u (q + 1)) n (dv n i) e

/-- **product of d sums by digits.** -/
theorem prodS_expand (n : Nat) : ∀ (e : Nat) (u : Nat → Nat → Int),
    prodN e (fun q => sumZ (u q) n) = sumZ (fun i => prodG u n i e) (n ^ e) := by
  intro e
  induction e with
  | zero => intro u; exact (show (1 : Int) = 0 + 1 by lib_int)
  | succ e ih =>
    intro u
    show sumZ (u 0) n * prodN e (fun q => sumZ (u (q + 1)) n) = sumZ (fun i => prodG u n i (e + 1)) (n ^ e * n)
    rw [ih (fun q => u (q + 1)), Nat.mul_comm (n ^ e) n, sumZ_blocks]
    rw [show sumZ (u 0) n * sumZ (fun i => prodG (fun q => u (q + 1)) n i e) (n ^ e) =
      sumZ (fun i => prodG (fun q => u (q + 1)) n i e) (n ^ e) * sumZ (u 0) n by
        generalize sumZ (u 0) n = A
        generalize sumZ (fun i => prodG (fun q => u (q + 1)) n i e) (n ^ e) = B
        lib_int]
    rw [sumZ_mulR]
    refine sumZ_congr _ _ (n ^ e) (fun i _ => ?_)
    show prodG (fun q => u (q + 1)) n i e * sumZ (u 0) n = sumZ (fun j => prodG u n (n * i + j) (e + 1)) n
    rw [sumZ_mulL]
    exact sumZ_congr _ _ n (fun j hj => by
      show prodG (fun q => u (q + 1)) n i e * u 0 j =
        u 0 (md n (n * i + j)) * prodG (fun q => u (q + 1)) n (dv n (n * i + j)) e
      rw [blk_md n i j hj, blk_dv n i j hj]
      generalize prodG (fun q => u (q + 1)) n i e = A
      generalize u 0 j = B
      lib_int)

/-- the quotient of Π (W q + p K q) - Π W q by p. -/
def prodQ (P : Int) : Nat → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _ => 0
  | d + 1, W, K => K 0 * prodN d (fun q => W (q + 1)) + (W 0 + P * K 0) * prodQ P d (fun q => W (q + 1)) (fun q => K (q + 1))

/-- **a product of congruences.** -/
theorem prodC_shift (P : Int) (d : Nat) : ∀ W K : Nat → Int,
    prodN d (fun q => W q + P * K q) = prodN d W + P * prodQ P d W K := by
  induction d with
  | zero => intro _ _; exact (show (1 : Int) = 1 + P * 0 by lib_int)
  | succ d ih =>
    intro W K
    show (W 0 + P * K 0) * prodN d (fun q => W (q + 1) + P * K (q + 1)) =
      W 0 * prodN d (fun q => W (q + 1)) + P * (K 0 * prodN d (fun q => W (q + 1)) +
        (W 0 + P * K 0) * prodQ P d (fun q => W (q + 1)) (fun q => K (q + 1)))
    rw [ih (fun q => W (q + 1)) (fun q => K (q + 1))]
    generalize W 0 = A
    generalize K 0 = B
    generalize prodN d (fun q => W (q + 1)) = C
    generalize prodQ P d (fun q => W (q + 1)) (fun q => K (q + 1)) = D
    lib_int

/-- the same term, largest factor first (the order in which residue lists are read). -/
def prodGQ (u : Nat → Nat → Int) (n i : Nat) : Nat → Int
  | 0 => 1
  | e + 1 => u e (dg n i e) * prodGQ u n i e

theorem prodGQ_succ (n : Nat) : ∀ (e : Nat) (u : Nat → Nat → Int) (i : Nat),
    prodGQ u n i (e + 1) = u 0 (md n i) * prodGQ (fun q => u (q + 1)) n (dv n i) e := by
  intro e
  induction e with
  | zero => intro u i; rfl
  | succ e ih =>
    intro u i
    show u (e + 1) (dg n (dv n i) e) * prodGQ u n i (e + 1) =
      u 0 (md n i) * (u (e + 1) (dg n (dv n i) e) * prodGQ (fun q => u (q + 1)) n (dv n i) e)
    rw [ih u i]
    generalize u (e + 1) (dg n (dv n i) e) = A
    generalize u 0 (md n i) = B
    generalize prodGQ (fun q => u (q + 1)) n (dv n i) e = C
    lib_int

theorem prodGQ_eq (n : Nat) : ∀ (e : Nat) (u : Nat → Nat → Int) (i : Nat), prodGQ u n i e = prodG u n i e := by
  intro e
  induction e with
  | zero => intro _ _; rfl
  | succ e ih =>
    intro u i
    rw [prodGQ_succ, ih]; rfl

/-- the forms of an AND gate: chunk q of term ii is term (digit q of ii) of gate σ q. -/
def aA (T t d : Nat) (σ : Nat → Nat) (a : Nat → Nat → Nat → Nat) (idx : Nat) : Nat → Nat :=
  a (σ (dv t (md (d * t) idx))) (dg T (dv (d * t) idx) (dv t (md (d * t) idx)) * t + md t (md (d * t) idx))

theorem aA_eq (T t d : Nat) (σ : Nat → Nat) (a : Nat → Nat → Nat → Nat) (ii q r : Nat) (hq : q < d) (hr : r < t) :
    aA T t d σ a (ii * (d * t) + (q * t + r)) = a (σ q) (dg T ii q * t + r) := by
  have h1 : q * t + r < d * t := by
    have h0 := LibKronIdDet.lt_flat q r d t hq hr
    rw [Nat.mul_comm t d] at h0
    exact h0
  unfold aA
  rw [Nat.mul_comm ii (d * t), blk_md (d * t) ii _ h1, blk_dv (d * t) ii _ h1, Nat.mul_comm q t,
    blk_md t q r hr, blk_dv t q r hr]

def rdA (T t : Nat) (σ : Nat → Nat) (g : Nat → Nat → List Nat → Int) (ii : Nat) : Nat → List Nat → Int
  | 0, _ => 1
  | q + 1, l => g (σ q) (dg T ii q) (takeN t l) * rdA T t σ g ii q (dropN t l)

theorem rdA_eq (T t d m N : Nat) (σ : Nat → Nat) (g : Nat → Nat → List Nat → Int) (a : Nat → Nat → Nat → Nat)
    (x : Nat → Bool) (ii : Nat) : ∀ q, q ≤ d →
    rdA T t σ g ii q (resL (aA T t d σ a) m N (d * t) ii x (q * t)) =
      prodGQ (fun q' i => g (σ q') i (resL (a (σ q')) m N t i x t)) T ii q
  | 0, _ => rfl
  | q + 1, hq => by
    rw [Nat.succ_mul]
    show g (σ q) (dg T ii q) (takeN t (resL (aA T t d σ a) m N (d * t) ii x (q * t + t))) *
        rdA T t σ g ii q (dropN t (resL (aA T t d σ a) m N (d * t) ii x (q * t + t))) =
      g (σ q) (dg T ii q) (resL (a (σ q)) m N t (dg T ii q) x t) *
        prodGQ (fun q' i => g (σ q') i (resL (a (σ q')) m N t i x t)) T ii q
    rw [drop_resL, rdA_eq T t d m N σ g a x ii q (Nat.le_of_succ_le hq),
      take_resL (aA T t d σ a) (a (σ q)) m N t (d * t) ii (dg T ii q) (q * t) x t
        (fun r' hr' => aA_eq T t d σ a ii q r' (Nat.lt_of_succ_le hq) hr')]

/-- the AND gates: gate u is the AND of F (σ u q), q < d. -/
def andG (d : Nat) (σ : Nat → Nat → Nat) (F : Nat → (Nat → Bool) → Bool) (u : Nat) (x : Nat → Bool) : Bool :=
  andL d (fun q => F (σ u q) x)

/-- **bounded fan-in AND over RepF gates.** -/
theorem and_rep (k m N T t d : Nat) (σ : Nat → Nat → Nat) (F : Nat → (Nat → Bool) → Bool)
    (h : RepU k m N T t F) : RepU k m N (T ^ d) (d * t) (andG d σ F) := by
  obtain ⟨g, a, K, hg⟩ := h
  refine ⟨fun u ii l => rdA T t (σ u) g ii d l, fun u => aA T t d (σ u) a,
    fun u x => prodQ ((k + 1 : Nat) : Int) d (fun q => sumG (g (σ u q)) (a (σ u q)) m N t x T)
      (fun q => K (σ u q) x), fun u x => ?_⟩
  show ((bv (andL d (fun q => F (σ u q) x)) : Nat) : Int) = _
  rw [bv_and, prodN_congr d _ _ (fun q _ => hg (σ u q) x), prodC_shift]
  have e : prodN d (fun q => sumG (g (σ u q)) (a (σ u q)) m N t x T) =
      sumG (fun ii l => rdA T t (σ u) g ii d l) (aA T t d (σ u) a) m N (d * t) x (T ^ d) := by
    rw [sumG_sumZ]
    rw [prodN_congr d _ (fun q => sumZ (fun i => g (σ u q) i (resL (a (σ u q)) m N t i x t)) T)
      (fun q _ => sumG_sumZ _ _ m N t x T)]
    rw [prodS_expand T d (fun q i => g (σ u q) i (resL (a (σ u q)) m N t i x t))]
    exact sumZ_congr _ _ _ (fun ii _ => by
      rw [rdA_eq T t d m N (σ u) g a x ii d (Nat.le_refl d), prodGQ_eq])
  rw [e]

/-- the NOT gates. -/
def notG (F : Nat → (Nat → Bool) → Bool) (u : Nat) (x : Nat → Bool) : Bool := !(F u x)

/-- **NOT over RepF gates.** -/
theorem not_rep (k m N T t : Nat) (F : Nat → (Nat → Bool) → Bool) (h : RepU k m N T t F) :
    RepU k m N (T + 1) t (notG F) := by
  obtain ⟨g, a, K, hg⟩ := h
  refine ⟨fun u ii l => cond (Nat.blt ii T) ((-1) * g u ii l) 1, a, fun u x => (-1) * K u x, fun u x => ?_⟩
  have e1 : ((bv (notG F u x) : Nat) : Int) = 1 - ((bv (F u x) : Nat) : Int) := by
    show ((bv (!(F u x)) : Nat) : Int) = 1 - ((bv (F u x) : Nat) : Int)
    cases F u x <;> rfl
  rw [e1, hg u x, sumG_sumZ, sumG_sumZ, LibAccGTPowZ.sumZ_shift _ T 1]
  have e2 : sumZ (fun i => cond (Nat.blt i T) ((-1) * g u i (resL (a u) m N t i x t)) 1) T =
      (-1) * sumZ (fun i => g u i (resL (a u) m N t i x t)) T := by
    rw [sumZ_mulL]
    exact sumZ_congr _ _ T (fun i hi => by rw [show Nat.blt i T = true from ble_true (i + 1) T hi]; rfl)
  have e3 : sumZ (fun j => cond (Nat.blt (T + j) T) ((-1) * g u (T + j) (resL (a u) m N t (T + j) x t)) 1) 1 = 1 := by
    show 0 + cond (Nat.blt (T + 0) T) _ 1 = 1
    rw [show Nat.blt (T + 0) T = false from ble_false T]; rfl
  rw [e2, e3]
  dsimp only
  generalize sumZ (fun i => g u i (resL (a u) m N t i x t)) T = A
  generalize ((k + 1 : Nat) : Int) = P
  generalize K u x = Q
  lib_int

end LibAccGTAnd

#print axioms LibAccGTAnd.bv_and
#print axioms LibAccGTAnd.prodN_congr
#print axioms LibAccGTAnd.prodS_expand
#print axioms LibAccGTAnd.prodC_shift
#print axioms LibAccGTAnd.prodGQ_succ
#print axioms LibAccGTAnd.prodGQ_eq
#print axioms LibAccGTAnd.aA_eq
#print axioms LibAccGTAnd.rdA_eq
#print axioms LibAccGTAnd.and_rep
#print axioms LibAccGTAnd.not_rep
