/-
  ym/RpPair — T45, CL1-a4, step 1: reflection positivity for a reflection given by an involution of the link numbers, in the form
  that compares two different half weights.  σ is an involution of the links 0, …, n−1 (identity beyond), st marks the links that are
  also conjugated (U → U*), and p, l, r mark the links of the plane, of the left and of the right half.
    Mir           the conditions: p-links are fixed and not conjugated, l-links go to r-links, the three sets are disjoint
    sR            the reflection as a substitution of the variables
    integ_sR      it preserves the product Haar integral, for every gauge group
    lk_sR         the matrix of link d at the reflected point is the matrix (or its conjugate) of link σ d
    rp_half       ∫ F · θF ≥ 0 for F on the plane and the left half
    rp_two        **∫ F θH + ∫ H θF ≤ ∫ F θF + ∫ H θH**, and the same with a minus sign on the left
  Lean 4 core only, no axioms.
-/
import ym.PermLink
import ym.LatSides
import ym.ThetaEv
import ym.RPPoly
import ym.TransLink

namespace RpPair

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI ThetaDep ThetaVal SwapVal ThetaEv PlaqAlg PermLink BlkDep
  Open.YangMillsC.RatORing

/-! ## lists from Boolean functions -/

def tb (f : Nat → Bool) : Nat → Nat → List Bool
  | _, 0 => []
  | k, n + 1 => f k :: tb f (k + 1) n

theorem len_tb (f : Nat → Bool) : ∀ n k, (tb f k n).length = n
  | 0, _ => rfl
  | n + 1, k => congrArg Nat.succ (len_tb f n (k + 1))

theorem nth_tb (f : Nat → Bool) : ∀ n k x, x < n → Seeds.nthB (tb f k n) x = f (k + x)
  | 0, _, x, h => absurd h (Nat.not_lt_zero x)
  | _ + 1, _, 0, _ => rfl
  | n + 1, k, x + 1, h => by
    show Seeds.nthB (tb f (k + 1) n) x = f (k + (x + 1))
    rw [nth_tb f n (k + 1) x (Nat.lt_of_succ_lt_succ h), show k + 1 + x = k + (x + 1) by lib_nat]

theorem nth_tb0 (f : Nat → Bool) (n x : Nat) (h : x < n) : Seeds.nthB (tb f 0 n) x = f x := by
  rw [nth_tb f n 0 x h, Nat.zero_add]

theorem nth_lt (f : Nat → Bool) : ∀ n k x, Seeds.nthB (tb f k n) x = true → x < n
  | 0, _, _, h => Bool.noConfusion h
  | n + 1, _, 0, _ => Nat.succ_pos n
  | n + 1, k, x + 1, h => Nat.succ_lt_succ (nth_lt f n (k + 1) x h)

theorem tb_disj (f g : Nat → Bool) (h : ∀ c, ¬ (f c = true ∧ g c = true)) : ∀ n k, Factor.disjM (tb f k n) (tb g k n)
  | 0, _ => trivial
  | n + 1, k => ⟨h k, tb_disj f g h n (k + 1)⟩

theorem tb_sub (f g : Nat → Bool) (h : ∀ c, f c = true → g c = true) (n x : Nat) (e : Seeds.nthB (tb f 0 n) x = true) :
    Seeds.nthB (tb g 0 n) x = true := by
  have l := nth_lt f n 0 x e
  rw [nth_tb0 f n x l] at e
  rw [nth_tb0 g n x l]
  exact h x e

/-- the links c < n with st c -/
def bl (st : Nat → Bool) : Nat → List Nat
  | 0 => []
  | n + 1 => cond (st n) (n :: bl st n) (bl st n)

theorem bl_mem (st : Nat → Bool) : ∀ n b, b ∈ bl st n → b < n ∧ st b = true
  | 0, _, h => nomatch h
  | n + 1, b, h => by
    cases e : st n with
    | true =>
      have h' : b ∈ n :: bl st n := by
        have q : bl st (n + 1) = n :: bl st n := by
          show cond (st n) (n :: bl st n) (bl st n) = _
          rw [e]
          rfl
        rw [← q]
        exact h
      cases h' with
      | head => exact ⟨Nat.lt_succ_self n, e⟩
      | tail _ k => exact ⟨Nat.lt_succ_of_lt (bl_mem st n b k).1, (bl_mem st n b k).2⟩
    | false =>
      have h' : b ∈ bl st n := by
        have q : bl st (n + 1) = bl st n := by
          show cond (st n) (n :: bl st n) (bl st n) = _
          rw [e]
          rfl
        rw [← q]
        exact h
      exact ⟨Nat.lt_succ_of_lt (bl_mem st n b h').1, (bl_mem st n b h').2⟩

/-- a marked link occurs exactly once -/
theorem bl_split (st : Nat → Bool) (d : Nat) (hd : st d = true) : ∀ n, d < n →
    ∃ l₁ l₂, bl st n = l₁ ++ d :: l₂ ∧ (∀ b, b ∈ l₁ → b ≠ d) ∧ (∀ b, b ∈ l₂ → b ≠ d)
  | 0, h => absurd h (Nat.not_lt_zero d)
  | n + 1, h => by
    cases Nat.lt_or_ge d n with
    | inl g =>
      obtain ⟨l₁, l₂, e, h1, h2⟩ := bl_split st d hd n g
      cases q : st n with
      | true =>
        refine ⟨n :: l₁, l₂, ?_, fun b hb => ?_, h2⟩
        · show cond (st n) (n :: bl st n) (bl st n) = _
          rw [q, e]
          rfl
        · cases hb with
          | head => exact fun e' => Nat.lt_irrefl d (by rw [e'] at g; exact g)
          | tail _ k => exact h1 b k
      | false =>
        refine ⟨l₁, l₂, ?_, h1, h2⟩
        show cond (st n) (n :: bl st n) (bl st n) = _
        rw [q, e]
        rfl
    | inr g =>
      have e : n = d := Nat.le_antisymm g (Nat.le_of_lt_succ h)
      refine ⟨[], bl st n, ?_, (fun _ k => nomatch k), fun b hb e' => ?_⟩
      · show cond (st n) (n :: bl st n) (bl st n) = _
        rw [e, hd]
        rfl
      · have k := (bl_mem st n b hb).1
        rw [e', e] at k
        exact Nat.lt_irrefl d k

/-! ## the reflection -/

structure Mir (n : Nat) (σ : Nat → Nat) (st p l r : Nat → Bool) : Prop where
  inv : ∀ c, σ (σ c) = c
  lt : ∀ c, c < n → σ c < n
  out : ∀ c, n ≤ c → σ c = c
  pfix : ∀ c, p c = true → σ c = c ∧ st c = false
  lr : ∀ c, l c = true → r (σ c) = true
  dpl : ∀ c, ¬ (p c = true ∧ (l c || r c) = true)
  dlr : ∀ c, ¬ (l c = true ∧ r c = true)

/-- the reflection as a substitution -/
def sR (N n : Nat) (σ : Nat → Nat) (st : Nat → Bool) (v : Nat) : MP := subst (sL N (bl st n)) (mpV (TransLink.renV (2 * N * N) σ v))

theorem sR_dec (N n : Nat) (σ : Nat → Nat) (st : Nat → Bool) (d r : Nat) (hr : r < 2 * N * N) :
    PEq (sR N n σ st (d * (2 * N * N) + r)) (sL N (bl st n) (σ d * (2 * N * N) + r)) := by
  unfold sR
  rw [TransLink.isRen (2 * N * N) σ d r hr]
  exact subst_V _ _

/-- the point reflected by θ -/
def pt (N n : Nat) (σ : Nat → Nat) (st : Nat → Bool) (ρ : Nat → Q) : Nat → Q := fun v => evP ρ (sR N n σ st v)

/-- **the matrix of a link at the reflected point** -/
theorem lk_sR (N n : Nat) (σ : Nat → Nat) (st : Nat → Bool) (ρ : Nat → Q) (d : Nat) (hd : σ d < n) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (pt N n σ st ρ) (cmVar N (d * (2 * N * N))) i j =
      cond (st (σ d)) (qStar (evCM ρ (cmVar N (σ d * (2 * N * N)))) i j) (evCM ρ (cmVar N (σ d * (2 * N * N))) i j) := by
  rw [MatEval.ev_cmVar, Nat.add_assoc (d * (2 * N * N)) _ 1]
  have a0 : pt N n σ st ρ (d * (2 * N * N) + 2 * (i * N + j)) = _ := sR_dec N n σ st d _ (MatEval.coord_lt0 N i j hi hj) ρ
  have a1 : pt N n σ st ρ (d * (2 * N * N) + (2 * (i * N + j) + 1)) = _ := sR_dec N n σ st d _ (MatEval.coord_lt1 N i j hi hj) ρ
  rw [a0, a1]
  cases e : st (σ d) with
  | true =>
    obtain ⟨l₁, l₂, eb, h1, h2⟩ := bl_split st (σ d) e n hd
    rw [eb, sL_star N _ _ (MatEval.coord_lt0 N i j hi hj) l₁ l₂ h1 h2 ρ, sL_star N _ _ (MatEval.coord_lt1 N i j hi hj) l₁ l₂ h1 h2 ρ,
      stD_re N _ i j hi hj, stD_im N _ i j hi hj]
    show _ = ((evCM ρ (cmVar N (σ d * (2 * N * N))) j i).1, ratR.neg (evCM ρ (cmVar N (σ d * (2 * N * N))) j i).2)
    rw [MatEval.ev_cmVar, Nat.add_assoc (σ d * (2 * N * N)) _ 1]
    rfl
  | false =>
    have hb : ∀ b, b ∈ bl st n → b ≠ σ d := fun b hb q => by
      have k := (bl_mem st n b hb).2
      rw [q, e] at k
      exact Bool.noConfusion k
    rw [sL_ev_out N _ _ (MatEval.coord_lt0 N i j hi hj) _ hb ρ, sL_ev_out N _ _ (MatEval.coord_lt1 N i j hi hj) _ hb ρ]
    show _ = evCM ρ (cmVar N (σ d * (2 * N * N))) i j
    rw [MatEval.ev_cmVar, Nat.add_assoc (σ d * (2 * N * N)) _ 1]

theorem ev_sR (N n : Nat) (σ : Nat → Nat) (st : Nat → Bool) (ρ : Nat → Q) (F : MP) : evP ρ (subst (sR N n σ st) F) = evP (pt N n σ st ρ) F :=
  evP_subst ρ _ F

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the reflection preserves the product Haar integral** -/
theorem integ_sR (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hB : 0 < 2 * G.N * G.N) (n : Nat) (σ : Nat → Nat) (st p l r : Nat → Bool)
    (M : Mir n σ st p l r) (F : MP) : integN G h n (subst (sR G.N n σ st) F) = integN G h n F := by
  have P : Perm n σ σ := ⟨M.lt, fun c _ => M.inv c, fun d _ => M.inv d⟩
  rw [← integN_ren G h n hB σ σ _ P (TransLink.isRen (2 * G.N * G.N) σ) F,
    ← StarBlk.integN_starL G h hh hgrp hOX n (bl st n) (fun b hb => (bl_mem st n b hb).1) (renP (TransLink.renV (2 * G.N * G.N) σ) F)]
  refine integN_peq G h hh n _ _ (fun ρ => ?_)
  rw [starL_val G.N (bl st n) _ ρ, evP_subst, evP_subst, ev_renP]
  exact StarB0.evP_congr _ _ (fun v => subst_V _ _ ρ) F

/-- the polynomial lives on the links with the mark q -/
def On (B : Nat) (q : Nat → Bool) (F : MP) : Prop := VarsIn (fun v => ∃ d r, r < B ∧ v = d * B + r ∧ q d = true) F

include hh in
/-- **reflection positivity** -/
theorem rp_half (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hB : 0 < 2 * G.N * G.N) (n : Nat) (σ : Nat → Nat) (st p l r : Nat → Bool)
    (M : Mir n σ st p l r) (F : MP) (hF : On (2 * G.N * G.N) (fun d => p d || l d) F) :
    ratO.le ratR.zero (integN G h n (mpMul F (subst (sR G.N n σ st) F))) := by
  have or_l : ∀ a b : Bool, a = true → (a || b) = true := fun a b e => by rw [e]; rfl
  have or_r : ∀ a b : Bool, b = true → (a || b) = true := fun a b e => by rw [e]; cases a <;> rfl
  have lenR := len_tb r n 0
  have okq : ∀ (q : Nat → Bool) d r', r' < 2 * G.N * G.N → q d = true → blkOK (2 * G.N * G.N) (tb q 0 n) (d * (2 * G.N * G.N) + r') = true := fun q d r' hr' e => by
    cases Nat.lt_or_ge d n with
    | inl g => exact Sides.blkOK_of_nth _ _ _ _ hr' (by rw [nth_tb0 q n d g]; exact e)
    | inr g => exact LatSides.blk_beyond _ _ _ _ hr' (by rw [len_tb]; exact g)
  refine RPPoly.rp_subst G h hh n (sR G.N n σ st) (integ_sR G h hh hgrp hOX hB n σ st p l r M) (tb p 0 n) (tb l 0 n) (tb r 0 n) (tb (fun c => l c || r c) 0 n)
    (len_tb _ _ _) (len_tb _ _ _) lenR (len_tb _ _ _) (tb_disj _ _ M.dpl n 0) (tb_disj _ _ M.dlr n 0)
    (tb_sub _ _ (fun c e => or_l _ _ e) n) (tb_sub _ _ (fun c e => or_r _ _ e) n) (fun v hv => ?_) (fun v hv => ?_) F (fun t ht v hv => ?_)
  · obtain ⟨d, r', hr', e⟩ := dec_ex (2 * G.N * G.N) hB v
    rw [e] at hv ⊢
    have a : σ d = d ∧ ∀ b, b ∈ bl st n → b ≠ d := by
      cases LatSides.blk_dec _ _ d r' hr' hv with
      | inl g =>
        rw [len_tb] at g
        exact ⟨M.out d g, fun b hb q => Nat.lt_irrefl n (Nat.lt_of_le_of_lt g (by rw [← q]; exact (bl_mem st n b hb).1))⟩
      | inr g =>
        rw [nth_tb0 p n d (nth_lt p n 0 d g)] at g
        obtain ⟨h1, h2⟩ := M.pfix d g
        refine ⟨h1, fun b hb q => ?_⟩
        have k := (bl_mem st n b hb).2
        rw [q, h2] at k
        exact Bool.noConfusion k
    refine peq_trans (sR_dec G.N n σ st d r' hr') ?_
    rw [a.1]
    exact sL_fix G.N d r' hr' _ a.2
  · obtain ⟨d, r', hr', e⟩ := dec_ex (2 * G.N * G.N) hB v
    rw [e] at hv ⊢
    have a : ∀ r2, r2 < 2 * G.N * G.N → blkOK (2 * G.N * G.N) (tb r 0 n) (σ d * (2 * G.N * G.N) + r2) = true := fun r2 h2 => by
      cases LatSides.blk_dec _ _ d r' hr' hv with
      | inl g =>
        rw [len_tb] at g
        rw [M.out d g]
        exact LatSides.blk_beyond _ _ _ _ h2 (by rw [len_tb]; exact g)
      | inr g =>
        rw [nth_tb0 l n d (nth_lt l n 0 d g)] at g
        exact okq r _ _ h2 (M.lr d g)
    have k : depOnN n (tb r 0 n) (evC G.N (sL G.N (bl st n) (σ d * (2 * G.N * G.N) + r'))) :=
      dep_vars G.N _ _ lenR _ (fun t ht u hu => by
        obtain ⟨r2, h2, eu⟩ := sL_vars G.N (σ d) r' hr' (bl st n) t ht u hu
        rw [eu]
        exact a r2 h2)
    intro c c' hc hc' ag
    have k' := k c c' hc hc' ag
    exact (sR_dec G.N n σ st d r' hr' _).trans (k'.trans (sR_dec G.N n σ st d r' hr' _).symm)
  · obtain ⟨d, r', hr', e, q⟩ := hF t ht v hv
    rw [e]
    cases ep : p d with
    | true => exact Or.inl (okq p d r' hr' ep)
    | false =>
      have q' : (p d || l d) = true := q
      rw [ep] at q'
      exact Or.inr (okq l d r' hr' q')

theorem on_comb (B : Nat) (q : Nat → Bool) (F H : MP) (c : Q) (hF : On B q F) (hH : On B q H) : On B q (mpAdd F (mpMul (mpC c) H)) :=
  vars_app _ _ _ hF (vars_mul _ _ _ (fun t ht u hu => by
    change t ∈ [(c, ([] : List Nat))] at ht
    cases ht with
    | head => exact nomatch hu
    | tail _ k => exact nomatch k) hH)

include hh in
/-- the expansion of the square of F + c H -/
theorem expand (n : Nat) (s : Nat → MP) (F H : MP) (c : Q) (hc : ratR.mul c c = ratR.one) :
    integN G h n (mpMul (mpAdd F (mpMul (mpC c) H)) (subst s (mpAdd F (mpMul (mpC c) H)))) =
      ratR.add (ratR.add (integN G h n (mpMul F (subst s F))) (integN G h n (mpMul H (subst s H))))
        (ratR.mul c (ratR.add (integN G h n (mpMul F (subst s H))) (integN G h n (mpMul H (subst s F))))) := by
  rw [integN_peq G h hh n _ (mpAdd (mpAdd (mpMul F (subst s F)) (mpMul H (subst s H)))
    (mpMul (mpC c) (mpAdd (mpMul F (subst s H)) (mpMul H (subst s F))))) (fun ρ => by
      rw [LinkW.eM, LinkW.eA, LinkW.eM, evP_subst, LinkW.eA, LinkW.eM, LinkW.eA, LinkW.eA, LinkW.eM, LinkW.eM, LinkW.eM, LinkW.eA, LinkW.eM, LinkW.eM,
        evP_subst, evP_subst, evP_C, evP_C]
      generalize evP (fun v => evP ρ (s v)) F = f'
      generalize evP (fun v => evP ρ (s v)) H = h'
      generalize evP ρ F = f
      generalize evP ρ H = g
      refine Eq.trans (b := ratR.add (ratR.add (ratR.mul f f') (ratR.mul (ratR.mul c c) (ratR.mul g h'))) (ratR.mul c (ratR.add (ratR.mul f h') (ratR.mul g f')))) (by lib_ring) ?_
      rw [hc]
      lib_ring), HaarGenS.integN_app, HaarGenS.integN_app, HaarGenE.integN_smul, HaarGenS.integN_app]
  rfl

include hh in
/-- **two half weights**: the mixed integrals are at most the mean of the diagonal ones, with either sign c = ±1 -/
theorem rp_two (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hB : 0 < 2 * G.N * G.N) (n : Nat) (σ : Nat → Nat) (st p l r : Nat → Bool)
    (M : Mir n σ st p l r) (F H : MP) (hF : On (2 * G.N * G.N) (fun d => p d || l d) F) (hH : On (2 * G.N * G.N) (fun d => p d || l d) H)
    (c : Q) (hc : ratR.mul c c = ratR.one) :
    ratO.le ratR.zero (ratR.add (ratR.add (integN G h n (mpMul F (subst (sR G.N n σ st) F))) (integN G h n (mpMul H (subst (sR G.N n σ st) H))))
        (ratR.mul c (ratR.add (integN G h n (mpMul F (subst (sR G.N n σ st) H))) (integN G h n (mpMul H (subst (sR G.N n σ st) F)))))) := by
  rw [← expand G h hh n (sR G.N n σ st) F H c hc]
  exact rp_half G h hh hgrp hOX hB n σ st p l r M _ (on_comb _ _ F H c hF hH)

end

end RpPair

#print axioms RpPair.bl_split
#print axioms RpPair.lk_sR
#print axioms RpPair.integ_sR
#print axioms RpPair.rp_half
#print axioms RpPair.rp_two
