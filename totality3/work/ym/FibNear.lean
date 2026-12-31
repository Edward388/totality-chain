/-
  ym/FibNear — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c1): in the tree gauge, small plaquettes and
  small closing links make every link small.
  The links of the cube of side q + 1 are numbered as in ym/SliceTree: the first m form a tree, the links m, m+1, m+2 close the three
  directions.  Suppose that the tree links are 1, that all plaquettes have defect at most s, and that each closing link is a product of at
  most c unit quaternions of defect at most s (c = 0: the closing links are 1).
    root     the comb path to every site is a product of at most Tn q such factors, along the tree to the last site and back from the site 0
    hol      the holonomies of the comb gauge are products of at most c + Cn q factors
    links    **every link is a product of at most Nn q c factors**
    links_df **so |U − 1|² ≤ (Nn q c)² s for every link U**, Nn q c a polynomial of degree 2 in the side
    fib      the same for the configuration pt3 x y with b · energy < d + 1 and 2 (d + 1) ≤ b s
  This is the inequality of Poincare type which the cut-off around one point needs in the fibre over fixed holonomies.
  Lean 4 core only, no axioms.
-/
import ym.TreeHol
import ym.NuCode

namespace FibNear

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec TwistGap SheetSum RectStokes CombGauge TorusComb TorusNear NearComm
open SliceGp (Cf vl vl_un cfG)
open SU2Char (cN)
open BoxKer (Tr In cu si)
open SliceTree (nu td td_spec Pb un dz)
open SliceTorus (Us us_un)
open FlatLoss (join)
open TreeHol (tree_lk ptq td0 closing)

/-! ## algebra -/

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (s : R)

theorem back (g h x : H4 R) (hg : qn K g = K.one) (hh : qn K h = K.one) : qm K (qm K (qc K g) (qm K (qm K g x) (qc K h))) h = x := by
  rw [qm_assoc K g x, can K g _ hg, qm_assoc K x, inv_l K h hh, qm_one]

theorem undo (a h : H4 R) (hh : qn K h = K.one) : qm K (qm K a (qc K h)) h = a := by
  rw [qm_assoc K a, inv_l K h hh, qm_one]

theorem ex_d : ∀ q k : Nat, k ≤ q → ∃ d, k + d = q ∧ d ≤ q
  | q, 0, _ => ⟨q, Nat.zero_add q, Nat.le_refl q⟩
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | q + 1, k + 1, h => by
    obtain ⟨d, e, l⟩ := ex_d q k (Nat.le_of_succ_le_succ h)
    exact ⟨d, (Nat.succ_add k d).trans (congrArg Nat.succ e), Nat.le_succ_of_le l⟩

/-- a chain of near neighbours up to its end -/
theorem down (f : Nat → H4 R) (N q : Nat) (uf : ∀ k, qn K (f k) = K.one) (h : ∀ k, k < q → Fu K O (qm K (f k) (qc K (f (k + 1)))) N s) :
    ∀ d k, k + d = q → Fu K O (qm K (f k) (qc K (f q))) (d * N) s
  | 0, k, e => by
    have e' : k = q := e
    rw [e', inv_r K _ (uf q), Nat.zero_mul]
    exact fu_nil K O s
  | d + 1, k, e => by
    have lt : k < q := by
      rw [← e]
      exact SliceTree.ltp k (d + 1) (Nat.succ_pos d)
    have i := down f N q uf h d (k + 1) ((Nat.succ_add k d).trans e)
    exact fu_mono K O s _ _ _ (tele K O s _ _ _ _ _ (uf (k + 1)) (h k lt) i) (Nat.le_of_eq (by lib_nat))

theorem down' (f : Nat → H4 R) (N q : Nat) (uf : ∀ k, qn K (f k) = K.one) (h : ∀ k, k < q → Fu K O (qm K (f k) (qc K (f (k + 1)))) N s)
    (k : Nat) (hk : k ≤ q) : Fu K O (qm K (f k) (qc K (f q))) (q * N) s := by
  obtain ⟨d, e, l⟩ := ex_d q k hk
  exact fu_mono K O s _ _ _ (down K O s f N q uf h d k e) (Nat.mul_le_mul l (Nat.le_refl N))
end

/-! ## the numbers of factors -/

def Tn (q : Nat) : Nat := q * (3 * (q + 1)) + (q * (3 * (q + 1)) + q * (3 * (q + 1)))
def Cn (q : Nat) : Nat := q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))
def Nn (q c : Nat) : Nat := (Tn q + Tn q) + ((3 * (q + 1) + 32 * ((q + 1) * (q + 1))) + (c + Cn q)) + (Tn q + Tn q)

/-! ## the slice -/

section
variable (q m : Nat) (u : Nat → H4 Q) (hu : ∀ i, qn ratR (u i) = ratR.one) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1)
  (hT : ∀ i, i < m → u i = qo ratR)

theorem t2 (i j k : Nat) (h : k < q) : td (cu (q + 1)) (i, j, k) = 2 := by
  rcases td_spec (cu (q + 1)) (i, j, k) with ⟨_, e⟩ | ⟨n, _⟩ | ⟨n, _⟩
  · exact e
  · have c : k = q := Nat.succ.inj n
    rw [c] at h
    exact absurd h (Nat.lt_irrefl q)
  · have c : k = q := Nat.succ.inj n
    rw [c] at h
    exact absurd h (Nat.lt_irrefl q)
theorem t1 (i j : Nat) (h : j < q) : td (cu (q + 1)) (i, j, q) = 1 := by
  rcases td_spec (cu (q + 1)) (i, j, q) with ⟨n, _⟩ | ⟨_, _, e⟩ | ⟨_, n, _⟩
  · exact absurd rfl n
  · exact e
  · have c : j = q := Nat.succ.inj n
    rw [c] at h
    exact absurd h (Nat.lt_irrefl q)

/-- the links of the torus are those of the slice -/
theorem uc_nu (i j k : Nat) (hi : i ≤ q) (hj : j ≤ q) (hk : k ≤ q) : ∀ μ, μ < 3 → Uc (Us (q + 1) m u) (i, j, k, 0) μ = u (nu (cu (q + 1)) m (i, j, k) μ)
  | 0, _ => by
    show u (nu (cu (q + 1)) m (SliceTorus.pt (q + 1) i j k) 0) = _
    rw [ptq q i j k (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hj) (Nat.lt_succ_of_le hk)]
  | 1, _ => by
    show u (nu (cu (q + 1)) m (SliceTorus.pt (q + 1) i j k) 1) = _
    rw [ptq q i j k (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hj) (Nat.lt_succ_of_le hk)]
  | 2, _ => by
    show u (nu (cu (q + 1)) m (SliceTorus.pt (q + 1) i j k) 2) = _
    rw [ptq q i j k (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hj) (Nat.lt_succ_of_le hk)]
  | μ + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 μ))

theorem hti (i j k : Nat) (hj : j ≤ q) (hk : k ≤ q) : ht (i, j, k, 0) ≤ 3 * (q + 1) := by
  show 0 + (k + j) ≤ 3 * (q + 1)
  rw [Nat.zero_add]
  exact Nat.le_trans (Nat.add_le_add hk hj) (by lib_nat_le)

include hV hT in
theorem w2 (i j k : Nat) (hi : i ≤ q) (hj : j ≤ q) (hk : k < q) : Uc (Us (q + 1) m u) (i, j, k, 0) 2 = qo ratR := by
  rw [uc_nu q m u i j k hi hj (Nat.le_of_lt hk) 2 (by decide)]
  have t := tree_lk q m u hV hT (i, j, k) ⟨Nat.lt_succ_of_le hi, Nat.lt_succ_of_le hj, Nat.lt_succ_of_lt hk⟩ (fun e => Nat.lt_irrefl q (by
    have c : k = q := congrArg (fun z : Tr => z.2.2) e
    rw [c] at hk
    exact hk))
  rw [t2 q i j k hk] at t
  exact t
include hV hT in
theorem w1 (i j : Nat) (hi : i ≤ q) (hj : j < q) : Uc (Us (q + 1) m u) (i, j, q, 0) 1 = qo ratR := by
  rw [uc_nu q m u i j q hi (Nat.le_of_lt hj) (Nat.le_refl q) 1 (by decide)]
  have t := tree_lk q m u hV hT (i, j, q) ⟨Nat.lt_succ_of_le hi, Nat.lt_succ_of_lt hj, Nat.lt_succ_self q⟩ (fun e => Nat.lt_irrefl q (by
    have c : j = q := congrArg (fun z : Tr => z.2.1) e
    rw [c] at hj
    exact hj))
  rw [t1 q i j hj] at t
  exact t
include hV hT in
theorem w0 (i : Nat) (hi : i < q) : Uc (Us (q + 1) m u) (i, q, q, 0) 0 = qo ratR := by
  rw [uc_nu q m u i q q (Nat.le_of_lt hi) (Nat.le_refl q) (Nat.le_refl q) 0 (by decide)]
  have t := tree_lk q m u hV hT (i, q, q) ⟨Nat.lt_succ_of_lt hi, Nat.lt_succ_self q, Nat.lt_succ_self q⟩ (fun e => Nat.lt_irrefl q (by
    have c : i = q := congrArg Prod.fst e
    rw [c] at hi
    exact hi))
  rw [td0] at t
  exact t

variable (s : Q) (hs : Sm ratR ratO s (Us (q + 1) m u))

include hu in
theorem uP (z : TorusComb.Pt) : qn ratR (Pc ratR (Us (q + 1) m u) z) = ratR.one := u3 ratR (Us (q + 1) m u) (us_un (q + 1) m u hu) _ _ _ _

include hu hs in
theorem lv (z : TorusComb.Pt) (hz : ht z ≤ 3 * (q + 1)) (μ : Nat) :
    Fu ratR ratO (qm ratR (qm ratR (Pc ratR (Us (q + 1) m u) z) (Uc (Us (q + 1) m u) z μ)) (qc ratR (Pc ratR (Us (q + 1) m u) (sft 1 z μ)))) (3 * (q + 1)) s :=
  fu_mono ratR ratO s _ _ _ (vlk ratR ratO s (Us (q + 1) m u) (us_un (q + 1) m u hu) hs z μ) hz

include hu hs in
theorem stp (z : TorusComb.Pt) (hz : ht z ≤ 3 * (q + 1)) (μ : Nat) (e : Uc (Us (q + 1) m u) z μ = qo ratR) :
    Fu ratR ratO (qm ratR (Pc ratR (Us (q + 1) m u) z) (qc ratR (Pc ratR (Us (q + 1) m u) (sft 1 z μ)))) (3 * (q + 1)) s := by
  have v := lv q m u hu s hs z hz μ
  rw [e, qm_one] at v
  exact v

include hu hV hT hs in
/-- along the tree to the last site -/
theorem to_r (i j k : Nat) (hi : i ≤ q) (hj : j ≤ q) (hk : k ≤ q) :
    Fu ratR ratO (qm ratR (Pc ratR (Us (q + 1) m u) (i, j, k, 0)) (qc ratR (Pc ratR (Us (q + 1) m u) (q, q, q, 0)))) (Tn q) s := by
  have a := down' ratR ratO s (fun k => Pc ratR (Us (q + 1) m u) (i, j, k, 0)) (3 * (q + 1)) q (fun k => uP q m u hu _)
    (fun k h => stp q m u hu s hs (i, j, k, 0) (hti q i j k hj (Nat.le_of_lt h)) 2 (w2 q m u hV hT i j k hi hj h)) k hk
  have b := down' ratR ratO s (fun j => Pc ratR (Us (q + 1) m u) (i, j, q, 0)) (3 * (q + 1)) q (fun k => uP q m u hu _)
    (fun j h => stp q m u hu s hs (i, j, q, 0) (hti q i j q (Nat.le_of_lt h) (Nat.le_refl q)) 1 (w1 q m u hV hT i j hi h)) j hj
  have c := down' ratR ratO s (fun i => Pc ratR (Us (q + 1) m u) (i, q, q, 0)) (3 * (q + 1)) q (fun k => uP q m u hu _)
    (fun i h => stp q m u hu s hs (i, q, q, 0) (hti q i q q (Nat.le_refl q) (Nat.le_refl q)) 0 (w0 q m u hV hT i h)) i hi
  exact tele ratR ratO s _ _ _ _ _ (uP q m u hu _) a (tele ratR ratO s _ _ _ _ _ (uP q m u hu _) b c)

include hu hV hT hs in
theorem last : Fu ratR ratO (Pc ratR (Us (q + 1) m u) (q, q, q, 0)) (Tn q) s := by
  have a := to_r q m u hu hV hT s hs 0 0 0 (Nat.zero_le q) (Nat.zero_le q) (Nat.zero_le q)
  have e : Pc ratR (Us (q + 1) m u) (0, 0, 0, 0) = qo ratR := rfl
  rw [e, one_qm] at a
  have b := fu_inv ratR ratO s _ _ a
  rw [TorusComb.qcc] at b
  exact b

include hu hV hT hs in
/-- **the comb path to every site is near 1** -/
theorem root (i j k : Nat) (hi : i ≤ q) (hj : j ≤ q) (hk : k ≤ q) : Fu ratR ratO (Pc ratR (Us (q + 1) m u) (i, j, k, 0)) (Tn q + Tn q) s := by
  have a := fu_mul ratR ratO s _ _ _ _ (to_r q m u hu hV hT s hs i j k hi hj hk) (last q m u hu hV hT s hs)
  rw [undo ratR _ _ (uP q m u hu _)] at a
  exact a

variable (c : Nat) (hc : ∀ μ, μ < 3 → Fu ratR ratO (u (m + μ)) c s)

include hu hV hT hs hc in
/-- **the holonomies are near 1** -/
theorem hol (μ : Nat) (hμ : μ < 3) : Fu ratR ratO (Hol ratR (Us (q + 1) m u) (q + 1) μ (0, 0, 0, 0)) (c + Cn q) s := by
  have a := fu_cj ratR ratO s (Pc ratR (Us (q + 1) m u) (q, q, q, 0)) _ _ (uP q m u hu _) (hc μ hμ)
  have b : Fu ratR ratO (qm ratR (RectStokes.cj ratR (Pc ratR (Us (q + 1) m u) (q, q, q, 0)) (u (m + μ))) (qc ratR (Hol ratR (Us (q + 1) m u) (q + 1) μ (0, 0, 0, 0)))) (Cn q) s :=
    closing q m u hu hV hT s hs μ hμ
  have d := fu_mul ratR ratO s _ _ _ _ (fu_inv ratR ratO s _ _ a) b
  rw [can ratR _ _ (fu_un ratR ratO s _ _ a)] at d
  have e := fu_inv ratR ratO s _ _ d
  rw [TorusComb.qcc] at e
  exact e

include hu hV hT hs hc in
theorem lk_in (i j k i' j' k' μ : Nat) (hi : i ≤ q) (hj : j ≤ q) (hk : k ≤ q) (hi' : i' ≤ q) (hj' : j' ≤ q) (hk' : k' ≤ q)
    (e : sft 1 (i, j, k, 0) μ = (i', j', k', 0)) : Fu ratR ratO (Uc (Us (q + 1) m u) (i, j, k, 0) μ) (Nn q c) s := by
  have v := lv q m u hu s hs (i, j, k, 0) (hti q i j k hj hk) μ
  rw [e] at v
  have a := fu_mul ratR ratO s _ _ _ _ (fu_mul ratR ratO s _ _ _ _ (fu_inv ratR ratO s _ _ (root q m u hu hV hT s hs i j k hi hj hk)) v) (root q m u hu hV hT s hs i' j' k' hi' hj' hk')
  rw [back ratR _ _ _ (uP q m u hu _) (uP q m u hu _)] at a
  exact fu_mono ratR ratO s _ _ _ a (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _) _)

include hu hV hT hs hc in
theorem lk_wr (i j k i' j' k' μ : Nat) (hμ : μ < 3) (hi : i ≤ q) (hj : j ≤ q) (hk : k ≤ q) (hi' : i' ≤ q) (hj' : j' ≤ q) (hk' : k' ≤ q)
    (e : sft 1 (i, j, k, 0) μ = sft (q + 1) (i', j', k', 0) μ) : Fu ratR ratO (Uc (Us (q + 1) m u) (i, j, k, 0) μ) (Nn q c) s := by
  have w := near_wr ratR ratO s (Us (q + 1) m u) (us_un (q + 1) m u hu) hs (q + 1) (fun z ρ μ => SliceTorus.per (q + 1) m u hV z μ ρ) μ (i, j, k, 0) (hti q i j k hj hk)
    i' j' k' 0 (Nat.le_succ_of_le hi') (Nat.le_succ_of_le hj') (Nat.le_succ_of_le hk') (Nat.zero_le _) e
  have h := hol q m u hu hV hT s hs c hc μ hμ
  have v := fu_mul ratR ratO s _ _ _ _ w h
  rw [undo ratR _ _ (fu_un ratR ratO s _ _ h)] at v
  have a := fu_mul ratR ratO s _ _ _ _ (fu_mul ratR ratO s _ _ _ _ (fu_inv ratR ratO s _ _ (root q m u hu hV hT s hs i j k hi hj hk)) v) (root q m u hu hV hT s hs i' j' k' hi' hj' hk')
  rw [back ratR _ _ _ (uP q m u hu _) (uP q m u hu _)] at a
  exact a

include hu hV hT hs hc in
theorem lk_all (i j k : Nat) (hi : i ≤ q) (hj : j ≤ q) (hk : k ≤ q) : ∀ μ, μ < 3 → Fu ratR ratO (Uc (Us (q + 1) m u) (i, j, k, 0) μ) (Nn q c) s
  | 0, h => by
    cases Nat.lt_or_ge i q with
    | inl g => exact lk_in q m u hu hV hT s hs c hc i j k (i + 1) j k 0 hi hj hk g hj hk rfl
    | inr g =>
      have e : i = q := Nat.le_antisymm hi g
      exact lk_wr q m u hu hV hT s hs c hc i j k 0 j k 0 h hi hj hk (Nat.zero_le q) hj hk (by
        rw [e]
        exact congrArg (fun t => ((t, j, k, 0) : TorusComb.Pt)) (Nat.zero_add (q + 1)).symm)
  | 1, h => by
    cases Nat.lt_or_ge j q with
    | inl g => exact lk_in q m u hu hV hT s hs c hc i j k i (j + 1) k 1 hi hj hk hi g hk rfl
    | inr g =>
      have e : j = q := Nat.le_antisymm hj g
      exact lk_wr q m u hu hV hT s hs c hc i j k i 0 k 1 h hi hj hk hi (Nat.zero_le q) hk (by
        rw [e]
        exact congrArg (fun t => ((i, t, k, 0) : TorusComb.Pt)) (Nat.zero_add (q + 1)).symm)
  | 2, h => by
    cases Nat.lt_or_ge k q with
    | inl g => exact lk_in q m u hu hV hT s hs c hc i j k i j (k + 1) 2 hi hj hk hi hj g rfl
    | inr g =>
      have e : k = q := Nat.le_antisymm hk g
      exact lk_wr q m u hu hV hT s hs c hc i j k i j 0 2 h hi hj hk hi hj (Nat.zero_le q) (by
        rw [e]
        exact congrArg (fun t => ((i, j, t, 0) : TorusComb.Pt)) (Nat.zero_add (q + 1)).symm)
  | μ + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 μ))

include hu hV hT hs hc in
/-- **every link of the slice is near 1** -/
theorem links (k : Nat) (hk : k < m + m + 3 + m) : Fu ratR ratO (u k) (Nn q c) s := by
  obtain ⟨a, b, e⟩ := NuCode.nu_un (cu (q + 1)) m hV k hk
  have r := lk_all q m u hu hV hT s hs c hc _ _ _ (Nat.le_of_lt_succ a.1) (Nat.le_of_lt_succ a.2.1) (Nat.le_of_lt_succ a.2.2) _ b
  rw [uc_nu q m u _ _ _ (Nat.le_of_lt_succ a.1) (Nat.le_of_lt_succ a.2.1) (Nat.le_of_lt_succ a.2.2) _ b] at r
  exact Eq.mp (congrArg (fun k => Fu ratR ratO (u k) (Nn q c) s) e) r

include hu hV hT hs hc in
theorem links_df (s0 : ratO.le ratR.zero s) (k : Nat) (hk : k < m + m + 3 + m) : ratO.le (SheetSum.df ratR (u k)) (ratR.mul (cN ratR (Nn q c * Nn q c)) s) :=
  fu_df ratR ratO s one_nn s0 _ _ (links q m u hu hV hT s hs c hc k hk)
end

/-! ## the coordinates of the blocks -/

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (b s : Q) (b0 : ratO.le ratR.zero b) (bn : b ≠ ratR.zero) (s0 : ratO.le ratR.zero s) (d : Nat)
  (hs : ratO.le (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.mul b s))
  (x : Cf ratR 3) (y : Cf ratR (m + m)) (hx : SliceCut.big (m + m + 3 + m) b (Pb (cu (q + 1)) m) d (SliceCut.pt3 (m + m) 3 m x y) = false)
  (c : Nat) (hc : ∀ μ, μ < 3 → Fu ratR ratO (vl ratR 3 x μ) c s)

include hV b0 bn s0 hs hx hc in
/-- **a configuration of the fibre with small energy is near 1** -/
theorem fib (k : Nat) (hk : k < m + m) : ratO.le (SheetSum.df ratR (vl ratR (m + m) y k)) (ratR.mul (cN ratR (Nn q c * Nn q c)) s) := by
  have e1 : ∀ i, i < m → vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y) i = qo ratR := fun i hi =>
    (TreeHol.vl_jl (m + m + 3) m (cfG ratR m).on (join (m + m) 3 x y) i hi).trans (BlockMove.vl_on m i)
  have e2 : ∀ μ, μ < 3 → vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y) (m + μ) = vl ratR 3 x μ := fun μ hμ =>
    (TreeHol.vl_jr (m + m + 3) m (cfG ratR m).on (join (m + m) 3 x y) μ).trans (TreeHol.vl_jl (m + m) 3 x y μ hμ)
  have e3 : vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y) (m + (3 + k)) = vl ratR (m + m) y k :=
    (TreeHol.vl_jr (m + m + 3) m (cfG ratR m).on (join (m + m) 3 x y) (3 + k)).trans (TreeHol.vl_jr (m + m) 3 x y k)
  have lt : m + (3 + k) < m + m + 3 + m := by
    have t := Nat.add_lt_add_left (Nat.add_lt_add_left hk 3) m
    exact Nat.lt_of_lt_of_le t (Nat.le_of_eq (by lib_nat))
  have r := links_df q m (vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y)) (vl_un ratR _ _) hV e1 s
    (SliceTorus.small (q + 1) m hV b s b0 bn s0 d hs (SliceCut.pt3 (m + m) 3 m x y) hx) c (fun μ hμ => by
      rw [e2 μ hμ]
      exact hc μ hμ) s0 (m + (3 + k)) lt
  rw [e3] at r
  exact r
end

end FibNear
#print axioms FibNear.back
#print axioms FibNear.undo
#print axioms FibNear.ex_d
#print axioms FibNear.down
#print axioms FibNear.down'
#print axioms FibNear.t2
#print axioms FibNear.t1
#print axioms FibNear.uc_nu
#print axioms FibNear.hti
#print axioms FibNear.w2
#print axioms FibNear.w1
#print axioms FibNear.w0
#print axioms FibNear.uP
#print axioms FibNear.lv
#print axioms FibNear.stp
#print axioms FibNear.to_r
#print axioms FibNear.last
#print axioms FibNear.root
#print axioms FibNear.hol
#print axioms FibNear.lk_in
#print axioms FibNear.lk_wr
#print axioms FibNear.lk_all
#print axioms FibNear.links
#print axioms FibNear.links_df
#print axioms FibNear.fib
