/-
  ym/HaarGenI — T45C-g1 step 17 (polynomial model, part 2): the product Haar integral of a gauge group on the
  configurations of the box.  A configuration is a list of link values (σ_0, σ_1, …), each a rational valuation of the
  2N² coordinates of one link matrix; it values the variable v of block b by σ_b (v − bB), and every variable beyond
  the list by 1 (so that it matches the product integral, which ignores the blocks beyond the box).
    valOf, evC        the valuation of a configuration and the value of a polynomial at it
    ev_partC          evC c (shift (partH F)) = h (specH F) at the first link
    partC_const       a polynomial constant in the first link integrates to its value
    partC_mulc        a factor constant in the first link comes out of the first-link integral
    dep_partC         dependence on S′ passes from F (on false/true :: S′) to its first-link integral
    integN_ext        equal values at every configuration of n links ⇒ equal integrals (I_ext of the model)
    integN_indep      F on S, H on T, S, T disjoint ⇒ ∫ F H = ∫ F · ∫ H                (indep of the model)
  Lean 4 core only, no axioms.
-/
import ym.HaarGenP
import ym.Indep
import ym.Factor

namespace HaarGenI

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP Indep

/-- the valuation of a configuration: block b by σ_b (shifted), beyond the list by 1 -/
def valOf (B : Nat) : List (Nat → Q) → Nat → Q
  | [], _ => oneQ
  | σ :: c, v => cond (Nat.blt v B) (σ v) (valOf B c (v - B))

/-- the value of a polynomial at a configuration -/
def evC (N : Nat) (F : MP) (c : List (Nat → Q)) : Q := evP (valOf (2 * N * N) c) F

theorem evMono_ext' {f g : Nat → Q} (e : ∀ v, f v = g v) : ∀ m, evMono f m = evMono g m
  | [] => rfl
  | v :: m => by show mulQ (f v) (evMono f m) = mulQ (g v) (evMono g m); rw [e v, evMono_ext' e m]

theorem evP_ext {f g : Nat → Q} (e : ∀ v, f v = g v) : ∀ F : MP, evP f F = evP g F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (evMono f m)) (evP f r) = addQ (mulQ c (evMono g m)) (evP g r)
    rw [evMono_ext' e m, evP_ext e r]

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- the first-link integral of F, as a polynomial in the remaining links -/
def partC (F : MP) : MP := shiftP (2 * G.N * G.N) (partH G.N h F)

/-- the valuation seen by specH at the remaining configuration c -/
def restV (c : List (Nat → Q)) : Nat → Q := fun v => valOf (2 * G.N * G.N) c (v - 2 * G.N * G.N)

theorem mix_val (σ : Nat → Q) (c : List (Nat → Q)) (v : Nat) :
    mix G.N σ (restV G c) v = valOf (2 * G.N * G.N) (σ :: c) v := rfl

include hh in
theorem ev_partC (F : MP) (c : List (Nat → Q)) : evC G.N (partC G h F) c = h (specH G.N (restV G c) F) := by
  show evP _ (shiftP _ _) = _
  rw [ev_shiftP]
  exact ev_partHG G h hh _ F

theorem spec_ev (F : MP) (c : List (Nat → Q)) (σ : Nat → Q) :
    evP σ (specH G.N (restV G c) F) = evC G.N F (σ :: c) := by
  rw [ev_specH]; exact evP_ext (mix_val G σ c) F

include hh in
theorem h_const (k : Q) : h (mpC k) = k := by
  have e1 : h (mpC k) = h (mpScale k [] (mpC oneQ)) :=
    hh.congr _ _ (fun t ht v hv => by cases ht with | head => nomatch hv | tail _ h' => nomatch h')
      (fun t ht v hv => by cases ht with | head => nomatch hv | tail _ h' => nomatch h') (fun ρ => by
        show ratR.add (ratR.mul k ratR.one) ratR.zero = ratR.add (ratR.mul (ratR.mul k ratR.one) ratR.one) ratR.zero
        lib_ring)
  rw [e1, hh.smul, hh.norm]
  show ratR.mul k ratR.one = k
  lib_ring

include hh in
/-- **a polynomial constant in the first link integrates to its value** -/
theorem partC_const (F : MP) (c : List (Nat → Q)) (k : Q) (hk : ∀ σ, evC G.N F (σ :: c) = k) :
    evC G.N (partC G h F) c = k := by
  rw [ev_partC G h hh]
  rw [hh.congr _ (mpC k) (specH_only _ _ F) (fun t ht v hv => by cases ht with | head => nomatch hv | tail _ h' => nomatch h')
    (fun σ => by rw [spec_ev, hk]; show k = ratR.add (ratR.mul k ratR.one) ratR.zero; lib_ring)]
  exact h_const G h hh k

theorem only_scale (k : Q) : ∀ X : MP, OnlyX G.N X → OnlyX G.N (mpScale k [] X)
  | [] => fun _ => fun _ ht => nomatch ht
  | (d, n) :: r => fun hX t ht v hv => by
    cases ht with
    | head => exact hX (d, n) (List.Mem.head _) v hv
    | tail _ h' => exact only_scale k r (fun t' ht' => hX t' (List.Mem.tail _ ht')) t h' v hv

include hh in
/-- **a factor constant in the first link comes out of the first-link integral** -/
theorem partC_mulc (F H : MP) (c : List (Nat → Q)) (k : Q) (hk : ∀ σ, evC G.N F (σ :: c) = k) :
    evC G.N (partC G h (mpMul F H)) c = mulQ k (evC G.N (partC G h H) c) := by
  rw [ev_partC G h hh, ev_partC G h hh]
  rw [hh.congr _ (mpScale k [] (specH G.N (restV G c) H)) (specH_only _ _ _)
    (only_scale G k _ (specH_only _ _ H))
    (fun σ => by
      rw [spec_ev, evP_scale, spec_ev]
      show evP _ (mpMul F H) = _
      rw [evP_mul]
      show mulQ (evC G.N F (σ :: c)) (evC G.N H (σ :: c)) = mulQ (mulQ k (evMono σ [])) (evC G.N H (σ :: c))
      rw [hk]
      show ratR.mul k _ = ratR.mul (ratR.mul k ratR.one) _
      lib_ring)]
  exact hh.smul k _

/-- dependence on S among the configurations of n links -/
def depOnN (n : Nat) (S : List Bool) (F : List (Nat → Q) → Q) : Prop :=
  ∀ c c' : List (Nat → Q), c.length = n → c'.length = n → agree S c c' → F c = F c'

theorem depOnN_of (n : Nat) (S : List Bool) (F : List (Nat → Q) → Q) (h : depOn S F) : depOnN n S F :=
  fun c c' _ _ a => h c c' a

/-- configurations agreeing on b :: S′ after the same first link -/
theorem agree_cons (b : Bool) (S : List Bool) (σ : Nat → Q) (c c' : List (Nat → Q)) (a : agree S c c') :
    agree (b :: S) (σ :: c) (σ :: c') := fun l hl => by
  cases l with
  | zero => rfl
  | succ l => exact a l hl

theorem agree_false (S : List Bool) (σ σ' : Nat → Q) (c : List (Nat → Q)) :
    agree (false :: S) (σ :: c) (σ' :: c) := fun l hl => by
  cases l with
  | zero => exact absurd hl Bool.noConfusion
  | succ l => rfl

include hh in
/-- **dependence passes to the first-link integral** -/
theorem dep_partC (n : Nat) (b : Bool) (S : List Bool) (F : MP) (hF : depOnN (n + 1) (b :: S) (evC G.N F)) :
    depOnN n S (evC G.N (partC G h F)) := fun c c' hc hc' a => by
  rw [ev_partC G h hh, ev_partC G h hh]
  exact hh.congr _ _ (specH_only _ _ F) (specH_only _ _ F) (fun σ => by
    rw [spec_ev, spec_ev]; exact hF _ _ (congrArg Nat.succ hc) (congrArg Nat.succ hc') (agree_cons b S σ c c' a))

/-- the integral of n links on configurations: base and step -/
theorem integN_zeroC (F : MP) : integN G h 0 F = evC G.N F [] := integN_zero G h F

include hh in
/-- **equal values at every configuration of n links ⇒ equal integrals** -/
theorem integN_ext : ∀ (n : Nat) (F F' : MP), (∀ c : List (Nat → Q), c.length = n → evC G.N F c = evC G.N F' c) →
    integN G h n F = integN G h n F'
  | 0, F, F', e => by rw [integN_zeroC, integN_zeroC]; exact e [] rfl
  | n + 1, F, F', e => by
    rw [integN_succ, integN_succ]
    refine integN_ext n _ _ (fun c hc => ?_)
    show evC G.N (partC G h F) c = evC G.N (partC G h F') c
    rw [ev_partC G h hh, ev_partC G h hh]
    exact hh.congr _ _ (specH_only _ _ F) (specH_only _ _ F') (fun σ => by
      rw [spec_ev, spec_ev]; exact e (σ :: c) (congrArg Nat.succ hc))

theorem evC_mul (F H : MP) (c : List (Nat → Q)) : evC G.N (mpMul F H) c = mulQ (evC G.N F c) (evC G.N H c) :=
  evP_mul _ F H

include hh in
theorem indep_step (n : Nat) (s t : Bool) (S T : List Bool) (hst : ¬(s = true ∧ t = true)) (F H : MP)
    (hF : depOnN (n + 1) (s :: S) (evC G.N F)) (hH : depOnN (n + 1) (t :: T) (evC G.N H))
    (c : List (Nat → Q)) (hc : c.length = n) :
    evC G.N (partC G h (mpMul F H)) c = mulQ (evC G.N (partC G h F) c) (evC G.N (partC G h H) c) := by
  cases s with
  | false =>
    have hk : ∀ σ, evC G.N F (σ :: c) = evC G.N F ((fun _ => oneQ) :: c) := fun σ =>
      hF _ _ (congrArg Nat.succ hc) (congrArg Nat.succ hc) (agree_false S σ _ c)
    rw [partC_mulc G h hh F H c _ hk, partC_const G h hh F c _ hk]
  | true =>
    cases t with
    | true => exact absurd ⟨rfl, rfl⟩ hst
    | false =>
      have hk : ∀ σ, evC G.N H (σ :: c) = evC G.N H ((fun _ => oneQ) :: c) := fun σ =>
        hH _ _ (congrArg Nat.succ hc) (congrArg Nat.succ hc) (agree_false T σ _ c)
      have e : evC G.N (partC G h (mpMul F H)) c = evC G.N (partC G h (mpMul H F)) c := by
        rw [ev_partC G h hh, ev_partC G h hh]
        exact hh.congr _ _ (specH_only _ _ _) (specH_only _ _ _) (fun σ => by
          rw [spec_ev, spec_ev, evC_mul, evC_mul]
          show ratR.mul _ _ = ratR.mul _ _
          lib_ring)
      rw [e, partC_mulc G h hh H F c _ hk, partC_const G h hh H c _ hk]
      show ratR.mul _ _ = ratR.mul _ _
      lib_ring

include hh in
/-- **independence: F on S, H on T, S and T disjoint ⇒ ∫ F H = ∫ F · ∫ H** -/
theorem integN_indep : ∀ (n : Nat) (S T : List Bool) (F H : MP), S.length = n → T.length = n →
    Factor.disjM S T → depOnN n S (evC G.N F) → depOnN n T (evC G.N H) →
    integN G h n (mpMul F H) = mulQ (integN G h n F) (integN G h n H)
  | 0, _, _, F, H, _, _, _, _, _ => by
    rw [integN_zeroC, integN_zeroC, integN_zeroC]; exact evC_mul G F H []
  | _ + 1, [], _, _, _, hS, _, _, _, _ => nomatch hS
  | _ + 1, _ :: _, [], _, _, _, hT, _, _, _ => nomatch hT
  | n + 1, s :: S, t :: T, F, H, hS, hT, hd, hF, hH => by
    have hd' : ¬(s = true ∧ t = true) ∧ Factor.disjM S T := hd
    rw [integN_succ, integN_succ, integN_succ]
    have e := integN_ext G h hh n (partC G h (mpMul F H)) (mpMul (partC G h F) (partC G h H)) (fun c hc => by
      rw [evC_mul]; exact indep_step G h hh n s t S T hd'.1 F H hF hH c hc)
    show integN G h n (partC G h (mpMul F H)) = mulQ (integN G h n (partC G h F)) (integN G h n (partC G h H))
    rw [e]
    exact integN_indep n S T _ _ (Nat.succ.inj hS) (Nat.succ.inj hT) hd'.2
      (dep_partC G h hh n s S F hF) (dep_partC G h hh n t T H hH)

end

end HaarGenI

#print axioms HaarGenI.ev_partC
#print axioms HaarGenI.partC_const
#print axioms HaarGenI.partC_mulc
#print axioms HaarGenI.dep_partC
#print axioms HaarGenI.integN_ext
#print axioms HaarGenI.indep_step
#print axioms HaarGenI.integN_indep
