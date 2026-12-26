/-
  ym/BandFall — T45, CL1-b3, step 4b, route 3, step 3-5b1g: OneCell from three parts, large, bounded and strong running coupling.
  The loss is Ls of ym/LossFall on the boxes of side 2^(k+2); β = b2 g is the coupling parameter.
    Band a C s B K   ultraviolet part: the loss on the box k ≥ K is at most C b^s when β = b + a k and b ≥ B; so b plays the
                     role of the coupling at the scale of the box, which falls by a at each doubling
    Low U δ K        infrared part: on the boxes k ≥ K a loss at most u, 1.017 ≤ u ≤ U, is followed by a loss at most u − δ
    Mid G            bounded coupling: the loss 1.017 is reached for every β ≤ G
    window           between B and B + a there is a value of the running coupling
    low_reach        under Low, a loss at most U on a box k ≥ K leads to the loss 1.017
    one_band         **Band, Low with U ≥ C (B + a)^s and Mid with G = B + a K give OneCell**
  Why the splitting: the ultraviolet part gives the loss C (B + a)^s, one number for all couplings, so the infrared part has to be
  proved only for losses below that number.  For U(1) the loss is expected to stay of the order β^s on all boxes, so Band must
  fail there: the group has to enter in Band, through a > 0 (an estimate, not used here).
  Status: Band, Low and Mid are not proved here.  Lean 4 core only, no axioms.
-/
import ym.SideIff

namespace BandFall

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open SU2Char (cN)
open YMChain (Pos)
open LinkIntegral (pwR)
open LossFall (Ls ls_mono lv_nn fq)
open LossSplit (hq_eq)

/-- a times k -/
def ak (a : Q) (k : Nat) : Q := ratR.mul (cN ratR k) a

theorem ak_suc (a : Q) (k : Nat) : ak a (k + 1) = ratR.add (ak a k) a := by
  show ratR.mul (ratR.add ratR.one (cN ratR k)) a = ratR.add (ratR.mul (cN ratR k) a) a
  lib_ring

/-- **large coupling parameter: the loss follows a running coupling (open)** -/
def Band (a C : Q) (s : Nat) (B : Q) (K : Nat) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∀ k, K ≤ k → ∀ b : Q, ratO.le B b →
  b2 g = ratR.add b (ak a k) → Ls g k (ratR.mul C (pwR ratR b s))
/-- **bounded loss: it falls by a fixed amount (open)** -/
def Low (U δ : Q) (K : Nat) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∀ k, K ≤ k → ∀ u : Q, ratO.le (l 10170) u → ratO.le u U →
  Ls g k u → Ls g (k + 1) (ratR.add u (ratR.neg δ))
/-- **bounded coupling parameter (open)** -/
def Mid (G : Q) : Prop := ∀ g : Q, ratO.le ratR.zero g → ratO.le (b2 g) G → ∃ k, Ls g k (l 10170)

theorem low_grow (U δ : Q) (K : Nat) (hδ : ratO.le ratR.zero δ) (F : Low U δ K) (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (hk : K ≤ k) (u : Q) (hu : ratO.le u U)
    (f : Ls g k u) : ∀ n, (∃ j, Ls g j (l 10170)) ∨ Ls g (k + n) (ratR.add u (ratR.neg (ak δ n)))
  | 0 => Or.inr (ls_mono g hg k u _ (R2aAbs.leq ratR ratO _ _ (by
    show u = ratR.add u (ratR.neg (ratR.mul ratR.zero δ))
    lib_ring)) f)
  | n + 1 => by
    cases low_grow U δ K hδ F g hg k hk u hu f n with
    | inl a => exact Or.inl a
    | inr a =>
      cases ratO.le_total (l 10170) (ratR.add u (ratR.neg (ak δ n))) with
      | inr b => exact Or.inl ⟨k + n, ls_mono g hg _ _ _ b a⟩
      | inl b =>
        have x0 : ratO.le ratR.zero (ak δ n) := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn n) hδ
        have v : ratO.le (ratR.add u (ratR.neg (ak δ n))) u := by
          refine UVRec.of_cert ratR ratO _ _ _ x0 ?_
          generalize ak δ n = q
          lib_ring
        refine Or.inr (ls_mono g hg (k + n + 1) _ _ (R2aAbs.leq ratR ratO _ _ ?_) (F g hg (k + n) (Nat.le_trans hk (Nat.le_add_right k n)) _ b (ratO.le_trans _ _ _ v hu) a))
        rw [ak_suc]
        generalize ak δ n = q
        lib_ring

/-- **a loss at most U is enough** -/
theorem low_reach (U δ : Q) (K : Nat) (hδ : Pos ratR ratO δ) (F : Low U δ K) (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (hk : K ≤ k) (f : Ls g k U) :
    ∃ j, Ls g j (l 10170) := by
  obtain ⟨n, hn⟩ := UpperRat.harchQ δ U hδ.1 hδ.2
  cases low_grow U δ K hδ.1 F g hg k hk U (ratO.le_refl U) f n with
  | inl a => exact a
  | inr a =>
    refine ⟨k + n, ls_mono g hg _ _ _ (ratO.le_trans _ _ _ ?_ lv_nn) a⟩
    cases ratO.le_total (ak δ n) U with
    | inl b => exact absurd b hn
    | inr b =>
      refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ b) ?_
      generalize ak δ n = q
      lib_ring

theorem win_grow (a B β : Q) (K : Nat) (h : ratO.le (ratR.add B (ak a K)) β) :
    ∀ n, (∃ k, K ≤ k ∧ ratO.le (ratR.add B (ak a k)) β ∧ ratO.le β (ratR.add B (ak a (k + 1)))) ∨ ratO.le (ratR.add B (ak a (K + n))) β
  | 0 => Or.inr h
  | n + 1 => by
    cases win_grow a B β K h n with
    | inl x => exact Or.inl x
    | inr x =>
      cases ratO.le_total β (ratR.add B (ak a (K + n + 1))) with
      | inl y => exact Or.inl ⟨K + n, Nat.le_add_right K n, x, y⟩
      | inr y => exact Or.inr y

theorem ak_add (a : Q) (K : Nat) : ∀ n, ak a (K + n) = ratR.add (ak a K) (ak a n)
  | 0 => by
    show ak a K = ratR.add (ak a K) (ratR.mul ratR.zero a)
    lib_ring
  | n + 1 => by
    show ak a (K + n + 1) = _
    rw [ak_suc, ak_suc, ak_add a K n]
    lib_ring

/-- **the running coupling meets the window from B to B + a** -/
theorem window (a B β : Q) (K : Nat) (ha : Pos ratR ratO a) (hB : ratO.le ratR.zero B) (h : ratO.le (ratR.add B (ak a K)) β) :
    ∃ k, K ≤ k ∧ ∃ b, ratO.le B b ∧ ratO.le b (ratR.add B a) ∧ β = ratR.add b (ak a k) := by
  obtain ⟨n, hn⟩ := UpperRat.harchQ a β ha.1 ha.2
  have nz : ∀ j, ratO.le ratR.zero (ak a j) := fun j => ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn j) ha.1
  cases win_grow a B β K h n with
  | inr x =>
    refine absurd (ratO.le_trans _ _ _ ?_ x) hn
    rw [ak_add]
    exact ratO.le_trans _ _ _ (StartSmall.le_r _ _ (nz K)) (StartSmall.le_r _ _ hB)
  | inl x =>
    obtain ⟨k, hk, x1, x2⟩ := x
    refine ⟨k, hk, ratR.add β (ratR.neg (ak a k)), ?_, ?_, ?_⟩
    · refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ x1) ?_
      generalize ak a k = q
      lib_ring
    · rw [ak_suc] at x2
      refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ x2) ?_
      generalize ak a k = q
      lib_ring
    · generalize ak a k = q
      lib_ring

/-- **OneCell from the three parts** -/
theorem one_band (a C B U δ : Q) (s K : Nat) (ha : Pos ratR ratO a) (hC : ratO.le ratR.zero C) (hB : ratO.le ratR.zero B) (hδ : Pos ratR ratO δ)
    (hU : ratO.le (ratR.mul C (pwR ratR (ratR.add B a) s)) U) (V : Band a C s B K) (I : Low U δ K) (M : Mid (ratR.add B (ak a K))) : OneCell := fun g hg => by
  have r : ∃ j, Ls g j (l 10170) := by
    cases ratO.le_total (b2 g) (ratR.add B (ak a K)) with
    | inl x => exact M g hg x
    | inr x =>
      obtain ⟨k, hk, b, b1, b2', b3⟩ := window a B (b2 g) K ha hB x
      have p := UVRec.to_sub ratR ratO _ _ (TwistGrow.pw_up b _ (ratO.le_trans _ _ _ hB b1) b2' s)
      have q : ratO.le (ratR.mul C (pwR ratR b s)) (ratR.mul C (pwR ratR (ratR.add B a) s)) := by
        refine UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hC p) ?_
        generalize pwR ratR b s = y
        generalize pwR ratR (ratR.add B a) s = z
        lib_ring
      exact low_reach U δ K hδ I g hg k hk (ls_mono g hg k _ _ (ratO.le_trans _ _ _ q hU) (V g hg k hk b b1 b3))
  obtain ⟨j, f⟩ := r
  obtain ⟨n, e, b⟩ := hq_eq j
  refine ⟨j + 2, n, e, ?_⟩
  have f1 := f
  unfold Ls fq at f1
  rw [b, ← e] at f1
  exact f1

end BandFall

#print axioms BandFall.low_grow
#print axioms BandFall.low_reach
#print axioms BandFall.window
#print axioms BandFall.one_band
