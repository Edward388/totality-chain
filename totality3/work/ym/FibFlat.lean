/-
  ym/FibFlat — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c2): in the tree gauge all configurations with
  small plaquettes lie near the flat ones, which are given by the three closing links alone.
  Notation of ym/FibNear, but the closing links x_μ = u(m + μ) are arbitrary unit quaternions.  The base value of the link (z, μ) is x_μ when
  the link wraps around the cube (the coordinate of z in the direction μ is q) and 1 otherwise.
    link_in   a link which does not wrap is a product of at most Nf q factors of defect at most s
    link_wr   **a link which wraps, times x_μ*, is such a product**
    flat      so for every link U with base value B: U B* is a product of at most Nf q factors
    flat_df   **|U B* − 1|² ≤ (Nf q)² s for every link**, Nf q a polynomial of degree 2 in the side
  No condition on x is used.  So in the coordinates (x, y B(x)*) the configurations of small energy have the second part near 1, whatever x is:
  the configurations with links −1, which exclude a cut-off around one point (ym/CutNo), are covered.
  Lean 4 core only, no axioms.
-/
import ym.FibNear

namespace FibFlat

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec TwistGap SheetSum RectStokes CombGauge TorusComb TorusNear
open SU2Char (cN)
open BoxKer (Tr In cu)
open SliceTree (nu un dz)
open SliceTorus (Us us_un)
open TreeHol (closing)
open FibNear (Tn Cn undo uP lv root last hti uc_nu)

/-- from the two estimates in the comb gauge to the link: g the path to z, g' the path to the other end, r the path to the last site -/
theorem alg {R : Type} (K : DetChain.CRing R) (g g' r H x U : H4 R) (hg : qn K g = K.one) (hg' : qn K g' = K.one) (hr : qn K r = K.one) (hH : qn K H = K.one)
    (hx : qn K x = K.one) :
    qm K (qm K (qm K (qm K (qc K g) (qm K (qm K (qm K g U) (qc K g')) (qc K H))) (qc K (qm K (qm K (qm K r x) (qc K r)) (qc K H)))) r) (cj K x (qm K (qc K r) g')) = qm K U (qc K x) := by
  unfold RectStokes.cj
  repeat rw [qc_qm]
  repeat rw [TorusComb.qcc]
  repeat rw [qm_assoc]
  rw [can K g _ hg, can K H _ hH]
  have cr' : ∀ z, qm K r (qm K (qc K r) z) = z := fun z => by rw [← qm_assoc, inv_r K r hr, one_qm]
  have cg' : ∀ z, qm K (qc K g') (qm K g' z) = z := fun z => can K g' z hg'
  have cx : ∀ z, qm K (qc K x) (qm K x z) = z := fun z => can K x z hx
  have ci : ∀ z, qm K (qc K r) (qm K r z) = z := fun z => can K r z hr
  repeat first | rw [cr'] | rw [cg'] | rw [cx] | rw [ci]

def Nf (q : Nat) : Nat := (((Tn q + Tn q) + (3 * (q + 1) + 32 * ((q + 1) * (q + 1)))) + Cn q + Tn q) + (Tn q + (Tn q + Tn q))

/-- the coordinate of a site in the direction μ -/
def co (z : Tr) : Nat → Nat
  | 0 => z.1
  | 1 => z.2.1
  | _ + 2 => z.2.2

/-- the base value -/
def bv (q : Nat) (x : Nat → H4 Q) (z : Tr) (μ : Nat) : H4 Q := match Nat.decEq (co z μ) q with
  | isTrue _ => x μ
  | isFalse _ => qo ratR
theorem bv_t (q : Nat) (x : Nat → H4 Q) (z : Tr) (μ : Nat) (h : co z μ = q) : bv q x z μ = x μ := by
  unfold bv
  cases Nat.decEq (co z μ) q with
  | isTrue _ => rfl
  | isFalse n => exact absurd h n
theorem bv_f (q : Nat) (x : Nat → H4 Q) (z : Tr) (μ : Nat) (h : co z μ < q) : bv q x z μ = qo ratR := by
  unfold bv
  cases Nat.decEq (co z μ) q with
  | isTrue e =>
    rw [e] at h
    exact absurd h (Nat.lt_irrefl q)
  | isFalse _ => rfl

section
variable (q m : Nat) (u : Nat → H4 Q) (hu : ∀ i, qn ratR (u i) = ratR.one) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1)
  (hT : ∀ i, i < m → u i = qo ratR) (s : Q) (hs : Sm ratR ratO s (Us (q + 1) m u))

include hu hV hT hs in
theorem link_in (i j k i' j' k' μ : Nat) (hi : i ≤ q) (hj : j ≤ q) (hk : k ≤ q) (hi' : i' ≤ q) (hj' : j' ≤ q) (hk' : k' ≤ q)
    (e : sft 1 (i, j, k, 0) μ = (i', j', k', 0)) : Fu ratR ratO (Uc (Us (q + 1) m u) (i, j, k, 0) μ) (Nf q) s := by
  have v := lv q m u hu s hs (i, j, k, 0) (hti q i j k hj hk) μ
  rw [e] at v
  have a := fu_mul ratR ratO s _ _ _ _ (fu_mul ratR ratO s _ _ _ _ (fu_inv ratR ratO s _ _ (root q m u hu hV hT s hs i j k hi hj hk)) v) (root q m u hu hV hT s hs i' j' k' hi' hj' hk')
  rw [FibNear.back ratR _ _ _ (uP q m u hu _) (uP q m u hu _)] at a
  refine fu_mono ratR ratO s _ _ _ a (Nat.add_le_add ?_ (Nat.le_add_left _ _))
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

include hu hV hT hs in
theorem link_wr (i j k i' j' k' μ : Nat) (hμ : μ < 3) (hi : i ≤ q) (hj : j ≤ q) (hk : k ≤ q) (hi' : i' ≤ q) (hj' : j' ≤ q) (hk' : k' ≤ q)
    (e : sft 1 (i, j, k, 0) μ = sft (q + 1) (i', j', k', 0) μ) : Fu ratR ratO (qm ratR (Uc (Us (q + 1) m u) (i, j, k, 0) μ) (qc ratR (u (m + μ)))) (Nf q) s := by
  have w := near_wr ratR ratO s (Us (q + 1) m u) (us_un (q + 1) m u hu) hs (q + 1) (fun z ρ μ => SliceTorus.per (q + 1) m u hV z μ ρ) μ (i, j, k, 0) (hti q i j k hj hk)
    i' j' k' 0 (Nat.le_succ_of_le hi') (Nat.le_succ_of_le hj') (Nat.le_succ_of_le hk') (Nat.zero_le _) e
  have uH : qn ratR (Hol ratR (Us (q + 1) m u) (q + 1) μ (0, 0, 0, 0)) = ratR.one :=
    hol_un ratR (Pc ratR (Us (q + 1) m u)) (fun ρ z => sft (q + 1) z ρ) (uP q m u hu) μ _
  have r := last q m u hu hV hT s hs
  have b : Fu ratR ratO (qm ratR (qm ratR (qm ratR (Pc ratR (Us (q + 1) m u) (q, q, q, 0)) (u (m + μ))) (qc ratR (Pc ratR (Us (q + 1) m u) (q, q, q, 0)))) (qc ratR (Hol ratR (Us (q + 1) m u) (q + 1) μ (0, 0, 0, 0)))) (Cn q) s :=
    closing q m u hu hV hT s hs μ hμ
  have t := fu_cj ratR ratO s (u (m + μ)) _ _ (hu _) (fu_mul ratR ratO s _ _ _ _ (fu_inv ratR ratO s _ _ r) (root q m u hu hV hT s hs i' j' k' hi' hj' hk'))
  have a := fu_mul ratR ratO s _ _ _ _ (fu_mul ratR ratO s _ _ _ _ (fu_mul ratR ratO s _ _ _ _ (fu_mul ratR ratO s _ _ _ _ (fu_inv ratR ratO s _ _ (root q m u hu hV hT s hs i j k hi hj hk)) w)
    (fu_inv ratR ratO s _ _ b)) r) t
  rw [alg ratR _ _ _ _ _ _ (uP q m u hu _) (uP q m u hu _) (uP q m u hu _) uH (hu _)] at a
  exact a

include hu hV hT hs in
theorem flat0 (i j k : Nat) (hi : i ≤ q) (hj : j ≤ q) (hk : k ≤ q) : ∀ μ, μ < 3 →
    Fu ratR ratO (qm ratR (Uc (Us (q + 1) m u) (i, j, k, 0) μ) (qc ratR (bv q (fun μ => u (m + μ)) (i, j, k) μ))) (Nf q) s
  | 0, h => by
    cases Nat.lt_or_ge i q with
    | inl g =>
      rw [bv_f q _ (i, j, k) 0 g]
      exact Eq.mp (congrArg (fun x => Fu ratR ratO x (Nf q) s) (qm_one ratR _).symm) (link_in q m u hu hV hT s hs i j k (i + 1) j k 0 hi hj hk g hj hk rfl)
    | inr g =>
      have e : i = q := Nat.le_antisymm hi g
      rw [bv_t q _ (i, j, k) 0 e]
      exact link_wr q m u hu hV hT s hs i j k 0 j k 0 h hi hj hk (Nat.zero_le q) hj hk (by
        rw [e]
        exact congrArg (fun t => ((t, j, k, 0) : TorusComb.Pt)) (Nat.zero_add (q + 1)).symm)
  | 1, h => by
    cases Nat.lt_or_ge j q with
    | inl g =>
      rw [bv_f q _ (i, j, k) 1 g]
      exact Eq.mp (congrArg (fun x => Fu ratR ratO x (Nf q) s) (qm_one ratR _).symm) (link_in q m u hu hV hT s hs i j k i (j + 1) k 1 hi hj hk hi g hk rfl)
    | inr g =>
      have e : j = q := Nat.le_antisymm hj g
      rw [bv_t q _ (i, j, k) 1 e]
      exact link_wr q m u hu hV hT s hs i j k i 0 k 1 h hi hj hk hi (Nat.zero_le q) hk (by
        rw [e]
        exact congrArg (fun t => ((i, t, k, 0) : TorusComb.Pt)) (Nat.zero_add (q + 1)).symm)
  | 2, h => by
    cases Nat.lt_or_ge k q with
    | inl g =>
      rw [bv_f q _ (i, j, k) 2 g]
      exact Eq.mp (congrArg (fun x => Fu ratR ratO x (Nf q) s) (qm_one ratR _).symm) (link_in q m u hu hV hT s hs i j k i j (k + 1) 2 hi hj hk hi hj g rfl)
    | inr g =>
      have e : k = q := Nat.le_antisymm hk g
      rw [bv_t q _ (i, j, k) 2 e]
      exact link_wr q m u hu hV hT s hs i j k i j 0 2 h hi hj hk hi hj (Nat.zero_le q) (by
        rw [e]
        exact congrArg (fun t => ((i, j, t, 0) : TorusComb.Pt)) (Nat.zero_add (q + 1)).symm)
  | μ + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 μ))

/-- the base value of the link with the number k -/
def bk (x : Nat → H4 Q) (k : Nat) : H4 Q := bv q x (dz (cu (q + 1)) (un (cu (q + 1)) m k).1) (un (cu (q + 1)) m k).2

include hu hV hT hs in
/-- **every link is near its base value** -/
theorem flat (k : Nat) (hk : k < m + m + 3 + m) : Fu ratR ratO (qm ratR (u k) (qc ratR (bk q m (fun μ => u (m + μ)) k))) (Nf q) s := by
  obtain ⟨a, b, e⟩ := NuCode.nu_un (cu (q + 1)) m hV k hk
  have r := flat0 q m u hu hV hT s hs _ _ _ (Nat.le_of_lt_succ a.1) (Nat.le_of_lt_succ a.2.1) (Nat.le_of_lt_succ a.2.2) _ b
  rw [uc_nu q m u _ _ _ (Nat.le_of_lt_succ a.1) (Nat.le_of_lt_succ a.2.1) (Nat.le_of_lt_succ a.2.2) _ b] at r
  exact Eq.mp (congrArg (fun t => Fu ratR ratO (qm ratR (u t) (qc ratR (bk q m (fun μ => u (m + μ)) k))) (Nf q) s) e) r

include hu hV hT hs in
theorem flat_df (s0 : ratO.le ratR.zero s) (k : Nat) (hk : k < m + m + 3 + m) :
    ratO.le (SheetSum.df ratR (qm ratR (u k) (qc ratR (bk q m (fun μ => u (m + μ)) k)))) (ratR.mul (cN ratR (Nf q * Nf q)) s) :=
  fu_df ratR ratO s one_nn s0 _ _ (flat q m u hu hV hT s hs k hk)
end

end FibFlat
#print axioms FibFlat.alg
#print axioms FibFlat.bv_t
#print axioms FibFlat.bv_f
#print axioms FibFlat.link_in
#print axioms FibFlat.link_wr
#print axioms FibFlat.flat0
#print axioms FibFlat.flat
#print axioms FibFlat.flat_df
