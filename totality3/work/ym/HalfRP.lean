/-
  ym/HalfRP — T45C-g7c step 3: reflection positivity across the middle of n = k + k links, for every Haar integral h of a
  gauge group (polynomial model).  The reflection θ reverses the link blocks (ym/RevBlock); a polynomial F in the
  variables of the first k links (the lower half) has θF in the upper half, and
    half_dep      evC F depends only on the links l < k; evC θF only on the links l ≥ k
    half_rp       ∫ F · θF = (∫ F)²                               (HaarGenI.integN_indep + RevBlock.integN_rev)
    gram_half     ∫ Σ_i c_i (F g_i) θ(F g_i) ≥ 0 for c_i ≥ 0
  Lean 4 core only, no axioms.
-/
import ym.RevBlock
import ym.TwoLinkRP
import ym.HaarGenE
import ym.TraceRP

namespace HalfRP

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI HaarGenS Indep

/-! ## values of the variables -/

def optV : Option (Nat → Q) → Nat → Q
  | none, _ => oneQ
  | some σ, r => σ r

theorem valOf_blk (B r : Nat) (hr : r < B) : ∀ (b : Nat) (c : List (Nat → Q)), valOf B c (b * B + r) = optV (getO c b) r
  | _, [] => rfl
  | 0, σ :: c => by
    show cond (Nat.blt (0 * B + r) B) (σ (0 * B + r)) (valOf B c (0 * B + r - B)) = σ r
    rw [Nat.zero_mul, Nat.zero_add, HaarSwap.blt_t hr]
    all_goals rfl
  | b + 1, σ :: c => by
    have e1 : (b + 1) * B + r = (b * B + r) + B := by rw [succ_mul']; lib_nat
    show cond (Nat.blt ((b + 1) * B + r) B) _ (valOf B c ((b + 1) * B + r - B)) = optV (getO c b) r
    rw [e1, HaarSwap.blt_f (Nat.le_add_left B _)]
    show valOf B c (b * B + r + B - B) = _
    rw [LibNatSub.add_sub_r, valOf_blk B r hr b c]

/-- the block of a variable below k·B is below k -/
theorem blk_lt (B k b r : Nat) (h : b * B + r < k * B) : b < k := by
  cases Nat.lt_or_ge b k with
  | inl hb => exact hb
  | inr hb => exact (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans (RevBlock.mul_le_r B hb) (Nat.le_add_right _ _)))).elim

/-- values agreeing on a set of links give the same value to every variable whose block is in the set -/
theorem ev_agree (B : Nat) (P : Nat → Prop) (f : Nat → Nat) (c c' : List (Nat → Q))
    (hc : ∀ l, P l → getO c l = getO c' l)
    (bnd : Nat) (hf : ∀ b r, r < B → b * B + r < bnd → ∃ b', P b' ∧ f (b * B + r) = b' * B + r)
    (hb : ∀ v, v < bnd → ∃ b r, r < B ∧ v = b * B + r)
    (F : MP) (hF : MPIdent.VarsLt bnd F) :
    evP (fun v => valOf B c (f v)) F = evP (fun v => valOf B c' (f v)) F :=
  TwoLinkRP.evP_on _ _ F (fun t ht v hv => by
    have hvb := hF t ht v hv
    obtain ⟨b, r, hr, rfl⟩ := hb v hvb
    obtain ⟨b', hP, e⟩ := hf b r hr hvb
    show valOf B c (f (b * B + r)) = valOf B c' (f (b * B + r))
    rw [e, valOf_blk B r hr, valOf_blk B r hr, hc b' hP])

/-! ## the two halves as lists of links -/

def lowS : Nat → Nat → List Bool
  | 0, m => List.replicate m false
  | k + 1, m => true :: lowS k m

def highS : Nat → Nat → List Bool
  | 0, m => List.replicate m true
  | k + 1, m => false :: highS k m

theorem len_rep (x : Bool) : ∀ m, (List.replicate m x).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (len_rep x m)

theorem len_low (m : Nat) : ∀ k, (lowS k m).length = k + m
  | 0 => (len_rep false m).trans (Nat.zero_add m).symm
  | k + 1 => by
    show (lowS k m).length + 1 = k + 1 + m
    rw [len_low m k]; lib_nat

theorem len_high (m : Nat) : ∀ k, (highS k m).length = k + m
  | 0 => (len_rep true m).trans (Nat.zero_add m).symm
  | k + 1 => by
    show (highS k m).length + 1 = k + 1 + m
    rw [len_high m k]; lib_nat

theorem disj_rep : ∀ m, Factor.disjM (List.replicate m false) (List.replicate m true)
  | 0 => trivial
  | m + 1 => ⟨fun e => Bool.noConfusion e.1, disj_rep m⟩

theorem disj_half (m : Nat) : ∀ k, Factor.disjM (lowS k m) (highS k m)
  | 0 => disj_rep m
  | k + 1 => ⟨fun e => Bool.noConfusion e.2, disj_half m k⟩

theorem nth_low_t (m : Nat) : ∀ k l, l < k → Seeds.nthB (lowS k m) l = true
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, 0, _ => rfl
  | k + 1, l + 1, h => nth_low_t m k l (Nat.le_of_succ_le_succ h)

theorem nth_high_t (k : Nat) : ∀ m l, k ≤ l → l < k + m → Seeds.nthB (highS k m) l = true := by
  induction k with
  | zero =>
    intro m
    induction m with
    | zero => intro l _ h2; exact absurd h2 (Nat.not_lt_zero _)
    | succ m ih =>
      intro l _ h2
      cases l with
      | zero => rfl
      | succ l => exact ih l (Nat.zero_le _) (by rw [Nat.zero_add] at h2 ⊢; exact Nat.le_of_succ_le_succ h2)
  | succ k ih =>
    intro m l h1 h2
    cases l with
    | zero => exact absurd h1 (Nat.not_succ_le_zero _)
    | succ l =>
      exact ih m l (Nat.le_of_succ_le_succ h1)
        (Nat.le_of_succ_le_succ (show l + 1 + 1 ≤ k + m + 1 by
          have e : k + 1 + m = k + m + 1 := by lib_nat
          rw [← e]; exact h2))

/-! ## dependence of the two halves -/

section
variable (G : GG)

theorem dec_all (B : Nat) (hB : 0 < B) (v : Nat) : ∃ b r, r < B ∧ v = b * B + r := by
  obtain ⟨b, r, hr, e⟩ := VarDec.dm_ex B hB v
  exact ⟨b, r, hr, e⟩

theorem dec_lt (B bnd : Nat) (hbnd : bnd = 0 ∨ 0 < B) (v : Nat) (hv : v < bnd) : ∃ b r, r < B ∧ v = b * B + r := by
  cases hbnd with
  | inl e => subst e; exact absurd hv (Nat.not_lt_zero _)
  | inr hB => exact dec_all B hB v

theorem kB0 (B k : Nat) : k * B = 0 ∨ 0 < B := by
  cases B with
  | zero => exact Or.inl rfl
  | succ B => exact Or.inr (Nat.succ_pos B)

/-- **the lower half depends only on the links l < k** -/
theorem dep_low (k : Nat) (F : MP) (hF : MPIdent.VarsLt (k * (2 * G.N * G.N)) F) :
    depOnN (k + k) (lowS k k) (evC G.N F) := fun c c' _ _ a =>
  ev_agree (2 * G.N * G.N) (fun l => Seeds.nthB (lowS k k) l = true) (fun v => v) c c' a _
    (fun b r _ hv => ⟨b, nth_low_t k k b (blk_lt _ k b r hv), rfl⟩) (dec_lt _ _ (kB0 _ k)) F hF

theorem k_le (k b : Nat) (hb : b < k) : k ≤ (k + k) - (b + 1) :=
  LibNatSub.le_sub_of_add_le (Nat.add_le_add_left hb k)

/-- **the reflected lower half depends only on the links l ≥ k** -/
theorem dep_high (k : Nat) (F : MP) (hF : MPIdent.VarsLt (k * (2 * G.N * G.N)) F) :
    depOnN (k + k) (highS k k) (evC G.N (RevBlock.revP (2 * G.N * G.N) (k + k) F)) := fun c c' _ _ a => by
  show evP (valOf (2 * G.N * G.N) c) (RevBlock.revP (2 * G.N * G.N) (k + k) F) =
    evP (valOf (2 * G.N * G.N) c') (RevBlock.revP (2 * G.N * G.N) (k + k) F)
  rw [RevBlock.ev_revP, RevBlock.ev_revP]
  exact ev_agree (2 * G.N * G.N) (fun l => Seeds.nthB (highS k k) l = true) (RevBlock.rv (2 * G.N * G.N) (k + k)) c c' a _
    (fun b r hr hv =>
      have hb : b < k := blk_lt _ k b r hv
      ⟨(k + k) - (b + 1),
        nth_high_t k k _ (k_le k b hb) (RevBlock.sub_lt_n (k + k) b (Nat.lt_of_lt_of_le hb (Nat.le_add_right k k))),
        RevBlock.rvA_in _ (k + k) 0 b r (Nat.lt_of_lt_of_le hb (Nat.le_add_right k k)) hr⟩)
    (dec_lt _ _ (kB0 _ k)) F hF

end

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **reflection positivity across the middle: ∫ F · θF = (∫ F)²** -/
theorem half_rp (k : Nat) (F : MP) (hF : MPIdent.VarsLt (k * (2 * G.N * G.N)) F) :
    integN G h (k + k) (mpMul F (RevBlock.revP (2 * G.N * G.N) (k + k) F)) =
      mulQ (integN G h (k + k) F) (integN G h (k + k) F) := by
  rw [integN_indep G h hh (k + k) (lowS k k) (highS k k) F _ (len_low k k) (len_high k k) (disj_half k k)
    (dep_low G k F hF) (dep_high G k F hF), RevBlock.integN_rev]

/-- the crossing form Σ_i c_i (F g_i) θ(F g_i) -/
def gramH (k : Nat) (F : MP) : List (Q × MP) → MP
  | [] => []
  | (c, g) :: L => mpAdd (mpScale c [] (mpMul (mpMul F g) (RevBlock.revP (2 * G.N * G.N) (k + k) (mpMul F g)))) (gramH k F L)

include hh in
/-- **reflection positivity of a Gram crossing form with nonnegative coefficients, n = k + k links** -/
theorem gram_half (k : Nat) (F : MP) (hF : MPIdent.VarsLt (k * (2 * G.N * G.N)) F) :
    ∀ L : List (Q × MP), (∀ p, p ∈ L → NN p.1 ∧ MPIdent.VarsLt (k * (2 * G.N * G.N)) p.2) →
      NN (integN G h (k + k) (gramH G k F L))
  | [], _ => TraceRP.posQ.nn_zero
  | (c, g) :: L, hL => by
    have hc := hL (c, g) (List.Mem.head _)
    show NN (integN G h (k + k) (mpAdd _ _))
    rw [integN_app, integN_scale, half_rp G h hh k _ (MPIdent.vl_mul hc.2 hF)]
    exact TraceRP.posQ.nn_add _ _ (TraceRP.posQ.nn_mul _ _ hc.1 (TraceRP.posQ.nn_sq _))
      (gram_half k F hF L (fun p hp => hL p (List.Mem.tail _ hp)))

end

end HalfRP

#print axioms HalfRP.valOf_blk
#print axioms HalfRP.ev_agree
#print axioms HalfRP.disj_half
#print axioms HalfRP.nth_high_t
#print axioms HalfRP.dep_low
#print axioms HalfRP.dep_high
#print axioms HalfRP.half_rp
#print axioms HalfRP.gram_half
