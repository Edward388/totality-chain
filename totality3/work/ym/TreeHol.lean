/-
  ym/TreeHol — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-2): the closing links in the tree gauge and the
  holonomies of the comb gauge.
  In the numbering of ym/SliceTree the first m links form a tree and the links m, m+1, m+2 close the three directions of the cube of side
  q + 1 at its last site r = (q, q, q).  If the tree links are 1 and all plaquettes have defect at most s, then with g the comb path to r
    closing    **g x_μ g* H_μ* is a product of at most 6 q (q+1) + 35 (q+1)² unit quaternions of defect at most s**, x_μ the closing
               link and H_μ the holonomy of the comb gauge at 0
    closing_df so |g x_μ g* − H_μ|² is at most the square of this number times s
    at_x       the same in the coordinates of ym/GoodTr: the configuration pt3 x y with b · energy < d + 1 and 2 (d + 1) ≤ b s
  So the three coordinates x of a block are, up to one common conjugation and the error above, the holonomies which lie near one axis by
  ym/SliceTorus.  Lean 4 core only, no axioms.
-/
import ym.SliceTorus
import ym.BlockMove

namespace TreeHol

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec TwistGap SheetSum RectStokes CombGauge TorusComb TorusNear NearComm
open SliceGp (Cf vl vl_un cfG)
open SU2Char (cN)
open BoxKer (Tr In cu si)
open SliceTree (nu td td_spec nu_c nu_t dz_si si_m lt_ne Pb)
open SliceTorus (Us us_un md_lo)
open FlatLoss (join)

/-! ## a line of links -/

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (s : R) {A : Type} (P : A → H4 R) (U : A → Nat → H4 R) (sh : A → Nat → A)

/-- the product of the first n links of the line from z in the direction ν -/
def lpr (ν : Nat) (z : A) : Nat → H4 R
  | 0 => qo K
  | n + 1 => qm K (lpr ν z n) (U (it sh ν z n) ν)

theorem lin_fu (uP : ∀ z, qn K (P z) = K.one) (ν : Nat) (z : A) (k : Nat) : ∀ n, (∀ i, i < n → Fu K O (V K P U sh (it sh ν z i) ν) k s) →
    Fu K O (qm K (qm K (P z) (lpr K U sh ν z n)) (qc K (P (it sh ν z n)))) (n * k) s
  | 0, _ => by
    show Fu K O (qm K (qm K (P z) (qo K)) (qc K (P z))) (0 * k) s
    rw [qm_one, inv_r K _ (uP z), Nat.zero_mul]
    exact fu_nil K O s
  | n + 1, h => by
    have i := lin_fu uP ν z k n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have t := fu_mul K O s _ _ _ _ i (h n (Nat.lt_succ_self n))
    have e : qm K (qm K (qm K (P z) (lpr K U sh ν z n)) (qc K (P (it sh ν z n)))) (V K P U sh (it sh ν z n) ν) =
        qm K (qm K (P z) (lpr K U sh ν z (n + 1))) (qc K (P (it sh ν z (n + 1)))) := by
      show qm K (qm K (qm K (P z) (lpr K U sh ν z n)) (qc K (P (it sh ν z n)))) (qm K (qm K (P (it sh ν z n)) (U (it sh ν z n) ν)) (qc K (P (sh (it sh ν z n) ν)))) =
        qm K (qm K (P z) (qm K (lpr K U sh ν z n) (U (it sh ν z n) ν))) (qc K (P (sh (it sh ν z n) ν)))
      repeat rw [qm_assoc]
      rw [can K _ _ (uP _)]
    rw [e, show n * k + k = (n + 1) * k by lib_nat] at t
    exact t

theorem lpr_one (ν : Nat) (z : A) : ∀ n, (∀ i, i < n → U (it sh ν z i) ν = qo K) → lpr K U sh ν z n = qo K
  | 0, _ => rfl
  | n + 1, h => by
    show qm K (lpr K U sh ν z n) (U (it sh ν z n) ν) = qo K
    rw [lpr_one ν z n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), qm_one]

theorem cmb3 (g p x h : H4 R) (up : qn K p = K.one) (uh : qn K h = K.one) :
    qm K (qm K (qc K (qm K p (qc K g))) (qm K (qm K (qm K p x) (qc K p)) (qc K h))) (cj K h (qm K p (qc K g))) = qm K (qm K (qm K g x) (qc K g)) (qc K h) := by
  unfold cj
  rw [qc_qm, qcc K]
  repeat rw [qm_assoc]
  rw [can K p _ up, can K h _ uh, can K p _ up]
end

/-! ## the torus -/

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (s : R) (U : Nat → Nat → Nat → Nat → Nat → H4 R) (hU : ∀ i j k l μ, qn K (U i j k l μ) = K.one)
include hU

/-- a line of q links 1 and one link X which closes the torus -/
theorem clo_fu (hs : Sm K O s U) (q : Nat) (per : ∀ z ρ μ, Uc U (sft (q + 1) z ρ) μ = Uc U z μ) (ν : Nat) (a : TorusComb.Pt) (ha : ht a + q ≤ 3 * (q + 1))
    (c1 : a.1 ≤ q + 1) (c2 : a.2.1 ≤ q + 1) (c3 : a.2.2.1 ≤ q + 1) (c4 : a.2.2.2 ≤ q + 1)
    (X : H4 R) (H1 : ∀ i, i < q → Uc U (sft i a ν) ν = qo K) (H2 : Uc U (sft q a ν) ν = X) :
    Fu K O (qm K (qm K (qm K (Pc K U a) X) (qc K (Pc K U a))) (qc K (Hol K U (q + 1) ν (0, 0, 0, 0)))) ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) s ∧
    Fu K O (qm K (Pc K U a) (qc K (Pc K U (sft q a ν)))) (q * (3 * (q + 1))) s := by
  have uP : ∀ z, qn K (Pc K U z) = K.one := fun z => u3 K U hU _ _ _ _
  have vk : ∀ i, i < q + 1 → Fu K O (V K (Pc K U) (Uc U) (fun z μ => sft 1 z μ) (it (fun z μ => sft 1 z μ) ν a i) ν) (3 * (q + 1)) s := fun i hi => by
    rw [it_sft]
    exact fu_mono K O s _ _ _ (vlk K O s U hU hs _ ν) (Nat.le_trans (ht_sft i a ν) (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ hi) _) ha))
  have one : ∀ i, i < q → Uc U (it (fun z μ => sft 1 z μ) ν a i) ν = qo K := fun i hi => by
    rw [it_sft]
    exact H1 i hi
  have pq := lpr_one K (Uc U) (fun z μ => sft 1 z μ) ν a q one
  have l1 := lin_fu K O s (Pc K U) (Uc U) (fun z μ => sft 1 z μ) uP ν a (3 * (q + 1)) (q + 1) vk
  have l2 := lin_fu K O s (Pc K U) (Uc U) (fun z μ => sft 1 z μ) uP ν a (3 * (q + 1)) q (fun i hi => vk i (Nat.lt_succ_of_lt hi))
  rw [pq, qm_one, it_sft] at l2
  refine ⟨?_, l2⟩
  have px : lpr K (Uc U) (fun z μ => sft 1 z μ) ν a (q + 1) = X := by
    show qm K (lpr K (Uc U) (fun z μ => sft 1 z μ) ν a q) (Uc U (it (fun z μ => sft 1 z μ) ν a q) ν) = X
    rw [pq, it_sft, H2, one_qm]
  rw [px, it_sft] at l1
  have t := fu_mul K O s _ _ _ _ l1 (hol_all K O s U hU hs (q + 1) per ν a.1 a.2.1 a.2.2.1 a.2.2.2 c1 c2 c3 c4)
  have e : qm K (qm K (qm K (Pc K U a) X) (qc K (Pc K U (sft (q + 1) a ν)))) (qm K (Hol K U (q + 1) ν a) (qc K (Hol K U (q + 1) ν (0, 0, 0, 0)))) =
      qm K (qm K (qm K (Pc K U a) X) (qc K (Pc K U a))) (qc K (Hol K U (q + 1) ν (0, 0, 0, 0))) := by
    show qm K (qm K (qm K (Pc K U a) X) (qc K (Pc K U (sft (q + 1) a ν)))) (qm K (qm K (Pc K U (sft (q + 1) a ν)) (qc K (Pc K U a))) (qc K (Hol K U (q + 1) ν (0, 0, 0, 0)))) = _
    repeat rw [qm_assoc]
    rw [can K _ _ (uP _)]
  exact Eq.mp (congrArg (fun x => Fu K O x ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) s) e) t

/-- **the closing link in the gauge of the end of the line** -/
theorem tree_fu (hs : Sm K O s U) (q : Nat) (per : ∀ z ρ μ, Uc U (sft (q + 1) z ρ) μ = Uc U z μ) (ν : Nat) (a r : TorusComb.Pt) (er : sft q a ν = r) (ha : ht a + q ≤ 3 * (q + 1))
    (c1 : a.1 ≤ q + 1) (c2 : a.2.1 ≤ q + 1) (c3 : a.2.2.1 ≤ q + 1) (c4 : a.2.2.2 ≤ q + 1)
    (X : H4 R) (H1 : ∀ i, i < q → Uc U (sft i a ν) ν = qo K) (H2 : Uc U (sft q a ν) ν = X) :
    Fu K O (qm K (qm K (qm K (Pc K U r) X) (qc K (Pc K U r))) (qc K (Hol K U (q + 1) ν (0, 0, 0, 0)))) (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) s := by
  obtain ⟨A, C⟩ := clo_fu K O s U hU hs q per ν a ha c1 c2 c3 c4 X H1 H2
  rw [er] at C
  have uP : ∀ z, qn K (Pc K U z) = K.one := fun z => u3 K U hU _ _ _ _
  have uH : qn K (Hol K U (q + 1) ν (0, 0, 0, 0)) = K.one := hol_un K (Pc K U) (fun ρ z => sft (q + 1) z ρ) uP ν _
  have f := fu_mul K O s _ _ _ _ (fu_mul K O s _ _ _ _ (fu_inv K O s _ _ C) A) (fu_cj K O s (Hol K U (q + 1) ν (0, 0, 0, 0)) _ _ uH C)
  rw [cmb3 K (Pc K U r) (Pc K U a) X (Hol K U (q + 1) ν (0, 0, 0, 0)) (uP a) uH] at f
  exact f
end

/-! ## the slice -/

section
variable (q m : Nat) (u : Nat → H4 Q) (hu : ∀ i, qn ratR (u i) = ratR.one) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1)
  (hT : ∀ i, i < m → u i = qo ratR)

theorem ptq (i j k : Nat) (hi : i < q + 1) (hj : j < q + 1) (hk : k < q + 1) : SliceTorus.pt (q + 1) i j k = (i, j, k) := by
  unfold SliceTorus.pt
  rw [md_lo _ i hi, md_lo _ j hj, md_lo _ k hk]

include hV in
theorem si_root : si (cu (q + 1)) (q, q, q) = m := by
  have r : (q * (q + 1) + q) * (q + 1) + q + 1 = (q + 1) * (q + 1) * (q + 1) := by lib_nat
  exact Nat.succ.inj (r.trans hV)

include hV hT in
/-- the tree links -/
theorem tree_lk (z : Tr) (h : In (cu (q + 1)) z) (ne : z ≠ (q, q, q)) : u (nu (cu (q + 1)) m z (td (cu (q + 1)) z)) = qo ratR := by
  have n : si (cu (q + 1)) z ≠ m := fun e => ne (by
    have a := dz_si (cu (q + 1)) z h
    have b := dz_si (cu (q + 1)) (q, q, q) ⟨Nat.lt_succ_self q, Nat.lt_succ_self q, Nat.lt_succ_self q⟩
    rw [e] at a
    rw [si_root q m hV] at b
    exact a.symm.trans b)
  rw [nu_t (cu (q + 1)) m z _ n rfl]
  exact hT _ (lt_ne _ _ (si_m (cu (q + 1)) m hV z h) n)

theorem td0 (i : Nat) : td (cu (q + 1)) (i, q, q) = 0 := by
  rcases td_spec (cu (q + 1)) (i, q, q) with ⟨n, _⟩ | ⟨_, n, _⟩ | ⟨_, _, e⟩
  · exact absurd rfl n
  · exact absurd rfl n
  · exact e
theorem td1 (j : Nat) (h : j < q) : td (cu (q + 1)) (q, j, q) = 1 := by
  rcases td_spec (cu (q + 1)) (q, j, q) with ⟨n, _⟩ | ⟨_, _, e⟩ | ⟨_, n, _⟩
  · exact absurd rfl n
  · exact e
  · have c : j = q := Nat.succ.inj n
    rw [c] at h
    exact absurd h (Nat.lt_irrefl q)
theorem td2 (k : Nat) (h : k < q) : td (cu (q + 1)) (q, q, k) = 2 := by
  rcases td_spec (cu (q + 1)) (q, q, k) with ⟨_, e⟩ | ⟨n, _⟩ | ⟨n, _⟩
  · exact e
  · have c : k = q := Nat.succ.inj n
    rw [c] at h
    exact absurd h (Nat.lt_irrefl q)
  · have c : k = q := Nat.succ.inj n
    rw [c] at h
    exact absurd h (Nat.lt_irrefl q)

include hV hT in
theorem ln0a (i : Nat) (hi : i < q) : Uc (Us (q + 1) m u) (sft i ((0, q, q, 0) : TorusComb.Pt) 0) 0 = qo ratR := by
  show u (nu (cu (q + 1)) m (SliceTorus.pt (q + 1) (0 + i) q q) 0) = qo ratR
  rw [Nat.zero_add, ptq q i q q (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self q) (Nat.lt_succ_self q)]
  have t := tree_lk q m u hV hT (i, q, q) ⟨Nat.lt_succ_of_lt hi, Nat.lt_succ_self q, Nat.lt_succ_self q⟩ (fun e => Nat.lt_irrefl q (by
    have c : i = q := congrArg Prod.fst e
    rw [c] at hi
    exact hi))
  rw [td0] at t
  exact t
include hV in
theorem ln0b : Uc (Us (q + 1) m u) (sft q ((0, q, q, 0) : TorusComb.Pt) 0) 0 = u (m + 0) := by
  show u (nu (cu (q + 1)) m (SliceTorus.pt (q + 1) (0 + q) q q) 0) = u (m + 0)
  rw [Nat.zero_add, ptq q q q q (Nat.lt_succ_self q) (Nat.lt_succ_self q) (Nat.lt_succ_self q), nu_c (cu (q + 1)) m (q, q, q) 0 (si_root q m hV)]

include hV hT in
theorem ln1a (i : Nat) (hi : i < q) : Uc (Us (q + 1) m u) (sft i ((q, 0, q, 0) : TorusComb.Pt) 1) 1 = qo ratR := by
  show u (nu (cu (q + 1)) m (SliceTorus.pt (q + 1) q (0 + i) q) 1) = qo ratR
  rw [Nat.zero_add, ptq q q i q (Nat.lt_succ_self q) (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self q)]
  have t := tree_lk q m u hV hT (q, i, q) ⟨Nat.lt_succ_self q, Nat.lt_succ_of_lt hi, Nat.lt_succ_self q⟩ (fun e => Nat.lt_irrefl q (by
    have c : i = q := congrArg (fun z : Tr => z.2.1) e
    rw [c] at hi
    exact hi))
  rw [td1 q i hi] at t
  exact t
include hV in
theorem ln1b : Uc (Us (q + 1) m u) (sft q ((q, 0, q, 0) : TorusComb.Pt) 1) 1 = u (m + 1) := by
  show u (nu (cu (q + 1)) m (SliceTorus.pt (q + 1) q (0 + q) q) 1) = u (m + 1)
  rw [Nat.zero_add, ptq q q q q (Nat.lt_succ_self q) (Nat.lt_succ_self q) (Nat.lt_succ_self q), nu_c (cu (q + 1)) m (q, q, q) 1 (si_root q m hV)]

include hV hT in
theorem ln2a (i : Nat) (hi : i < q) : Uc (Us (q + 1) m u) (sft i ((q, q, 0, 0) : TorusComb.Pt) 2) 2 = qo ratR := by
  show u (nu (cu (q + 1)) m (SliceTorus.pt (q + 1) q q (0 + i)) 2) = qo ratR
  rw [Nat.zero_add, ptq q q q i (Nat.lt_succ_self q) (Nat.lt_succ_self q) (Nat.lt_succ_of_lt hi)]
  have t := tree_lk q m u hV hT (q, q, i) ⟨Nat.lt_succ_self q, Nat.lt_succ_self q, Nat.lt_succ_of_lt hi⟩ (fun e => Nat.lt_irrefl q (by
    have c : i = q := congrArg (fun z : Tr => z.2.2) e
    rw [c] at hi
    exact hi))
  rw [td2 q i hi] at t
  exact t
include hV in
theorem ln2b : Uc (Us (q + 1) m u) (sft q ((q, q, 0, 0) : TorusComb.Pt) 2) 2 = u (m + 2) := by
  show u (nu (cu (q + 1)) m (SliceTorus.pt (q + 1) q q (0 + q)) 2) = u (m + 2)
  rw [Nat.zero_add, ptq q q q q (Nat.lt_succ_self q) (Nat.lt_succ_self q) (Nat.lt_succ_self q), nu_c (cu (q + 1)) m (q, q, q) 2 (si_root q m hV)]

include hu hV hT in
/-- **the closing links are the holonomies of the comb gauge, up to one conjugation and small factors** -/
theorem closing (s : Q) (hs : Sm ratR ratO s (Us (q + 1) m u)) : ∀ μ, μ < 3 →
    Fu ratR ratO (qm ratR (qm ratR (qm ratR (Pc ratR (Us (q + 1) m u) (q, q, q, 0)) (u (m + μ))) (qc ratR (Pc ratR (Us (q + 1) m u) (q, q, q, 0)))) (qc ratR (Hol ratR (Us (q + 1) m u) (q + 1) μ (0, 0, 0, 0)))) (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) s
  | 0, _ => tree_fu ratR ratO s (Us (q + 1) m u) (us_un (q + 1) m u hu) hs q (fun z ρ μ => SliceTorus.per (q + 1) m u hV z μ ρ) 0 (0, q, q, 0) (q, q, q, 0) (congrArg (fun t => (t, q, q, 0)) (Nat.zero_add q))
      (by show 0 + (q + q) + q ≤ 3 * (q + 1); lib_nat_le) (Nat.zero_le _) (Nat.le_succ q) (Nat.le_succ q) (Nat.zero_le _) (u (m + 0)) (ln0a q m u hV hT) (ln0b q m u hV)
  | 1, _ => tree_fu ratR ratO s (Us (q + 1) m u) (us_un (q + 1) m u hu) hs q (fun z ρ μ => SliceTorus.per (q + 1) m u hV z μ ρ) 1 (q, 0, q, 0) (q, q, q, 0) (congrArg (fun t => (q, t, q, 0)) (Nat.zero_add q))
      (by show 0 + (q + 0) + q ≤ 3 * (q + 1); lib_nat_le) (Nat.le_succ q) (Nat.zero_le _) (Nat.le_succ q) (Nat.zero_le _) (u (m + 1)) (ln1a q m u hV hT) (ln1b q m u hV)
  | 2, _ => tree_fu ratR ratO s (Us (q + 1) m u) (us_un (q + 1) m u hu) hs q (fun z ρ μ => SliceTorus.per (q + 1) m u hV z μ ρ) 2 (q, q, 0, 0) (q, q, q, 0) (congrArg (fun t => (q, q, t, 0)) (Nat.zero_add q))
      (by show 0 + (0 + q) + q ≤ 3 * (q + 1); lib_nat_le) (Nat.le_succ q) (Nat.le_succ q) (Nat.zero_le _) (Nat.zero_le _) (u (m + 2)) (ln2a q m u hV hT) (ln2b q m u hV)
  | μ + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 μ))

include hu hV hT in
theorem closing_df (s : Q) (s0 : ratO.le ratR.zero s) (hs : Sm ratR ratO s (Us (q + 1) m u)) (μ : Nat) (hμ : μ < 3) :
    ratO.le (SheetSum.df ratR (qm ratR (qm ratR (qm ratR (Pc ratR (Us (q + 1) m u) (q, q, q, 0)) (u (m + μ))) (qc ratR (Pc ratR (Us (q + 1) m u) (q, q, q, 0)))) (qc ratR (Hol ratR (Us (q + 1) m u) (q + 1) μ (0, 0, 0, 0)))))
      (ratR.mul (cN ratR ((q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) * (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))))) s) :=
  fu_df ratR ratO s one_nn s0 _ _ (closing q m u hu hV hT s hs μ hμ)
end

/-! ## the coordinates of the blocks -/

theorem vl_jl (n : Nat) : ∀ (j : Nat) (x : Cf ratR j) (y : Cf ratR n) (i : Nat), i < j → vl ratR (n + j) (join n j x y) i = vl ratR j x i
  | 0, _, _, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, _, _, 0, _ => rfl
  | j + 1, x, y, i + 1, h => vl_jl n j x.2 y i (Nat.lt_of_succ_lt_succ h)
theorem vl_jr (n : Nat) : ∀ (j : Nat) (x : Cf ratR j) (y : Cf ratR n) (i : Nat), vl ratR (n + j) (join n j x y) (j + i) = vl ratR n y i
  | 0, _, _, i => by
    rw [Nat.zero_add]
    rfl
  | j + 1, x, y, i => by
    rw [Nat.succ_add]
    exact vl_jr n j x.2 y i

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (b s : Q) (b0 : ratO.le ratR.zero b) (bn : b ≠ ratR.zero) (s0 : ratO.le ratR.zero s) (d : Nat)
  (hs : ratO.le (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.mul b s))
  (x : Cf ratR 3) (y : Cf ratR (m + m)) (hx : SliceCut.big (m + m + 3 + m) b (Pb (cu (q + 1)) m) d (SliceCut.pt3 (m + m) 3 m x y) = false)

include hV b0 bn s0 hs hx in
/-- **the coordinates x of a block with small fields** -/
theorem at_x (μ : Nat) (hμ : μ < 3) :
    ratO.le (SheetSum.df ratR (qm ratR (qm ratR (qm ratR (Pc ratR (SliceTorus.Ux (q + 1) m (SliceCut.pt3 (m + m) 3 m x y)) (q, q, q, 0)) (vl ratR 3 x μ))
        (qc ratR (Pc ratR (SliceTorus.Ux (q + 1) m (SliceCut.pt3 (m + m) 3 m x y)) (q, q, q, 0)))) (qc ratR (Hol ratR (SliceTorus.Ux (q + 1) m (SliceCut.pt3 (m + m) 3 m x y)) (q + 1) μ (0, 0, 0, 0)))))
      (ratR.mul (cN ratR ((q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) * (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))))) s) := by
  have e1 : ∀ i, i < m → vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y) i = qo ratR := fun i hi =>
    (vl_jl (m + m + 3) m (cfG ratR m).on (join (m + m) 3 x y) i hi).trans (BlockMove.vl_on m i)
  have e2 : vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y) (m + μ) = vl ratR 3 x μ :=
    (vl_jr (m + m + 3) m (cfG ratR m).on (join (m + m) 3 x y) μ).trans (vl_jl (m + m) 3 x y μ hμ)
  have c := closing_df q m (vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y)) (vl_un ratR _ _) hV e1 s s0
    (SliceTorus.small (q + 1) m hV b s b0 bn s0 d hs (SliceCut.pt3 (m + m) 3 m x y) hx) μ hμ
  rw [e2] at c
  exact c
end

end TreeHol

#print axioms TreeHol.clo_fu
#print axioms TreeHol.closing
#print axioms TreeHol.at_x
