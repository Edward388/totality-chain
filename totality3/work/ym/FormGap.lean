/-
  ym/FormGap — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route b, the gap): **the form of a slice has a gap, for all
  holonomies.**
  The form Q0 of ym/BoxAff on the slice of side q + 1 with the links and the plaquettes of ym/SliceTree: fields y, y' (the small coordinates of the
  links at the two times) and k (the gauge transformation) which are 1 at w = 0, with y, y' = 1 on the tree and at the closing links and k = 1 at the
  root.
    ylk      ym/TreeCurl for the links nu z μ
    points   |y|², |y'|² ≤ Q0(w) · Cy at all links and |k|² ≤ Q0(w) · Cz at all sites
    gap      **γ (Σ_l (|y_l|² + |y'_l|²) + Σ_z |k_z|²) ≤ Q0(w) for every γ ≥ 0 with γ (2 |L| Cy + |S| Cz) ≤ 1**: the hypothesis of BoxAff.box
  Here |·|² is the square of the vector part.  Hypothesis: the plaquettes of the two backgrounds have |P_v|² ≤ p with 32 q² p ≤ 1.  The constants
  are explicit polynomials in q², the holonomies do not enter; they grow with the side, so this is no bound uniform in the box.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.KTree
import ym.BoxAff
import ym.BaseNear

namespace FormGap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec
open TwistGap (H4 V3 qn qm qc nr)
open SheetSum (qo qa qg)
open RectStokes
open SU2Char (cN)
open CurlMove (plq)
open PlaqBack (fo rd)
open LinkAbs (gt)
open GaussSum (sm)
open AffSq (Q0 z0)
open BoxAff (Fs)
open LineGap (db)
open TwistBox (fm mem_fm rg rg_lt)
open BoxKer (Tr si up3 In pl3 cu up3_in sts3 sts3_in)
open SliceTree (nu td td_spec nu_c nu_t si_m pc Pb Lb sL tL sL_nu tL_nu)
open SliceTorus (fm_of rg_of sts_of pb_of)
open TreeCurl (o3 Bd sq2)
open KTree (Ck)

/-! ## lists -/

theorem mp_of {A F : Type} (f : A → F) (a : A) : ∀ L : List A, a ∈ L → f a ∈ L.map f
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: L, List.Mem.tail _ h => List.Mem.tail _ (mp_of f a L h)
theorem ap_l {F : Type} (a : F) (l' : List F) : ∀ l : List F, a ∈ l → a ∈ l ++ l'
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: l, List.Mem.tail _ h => List.Mem.tail _ (ap_l a l' l h)
theorem ap_r {F : Type} (a : F) (l' : List F) (h : a ∈ l') : ∀ l : List F, a ∈ l ++ l'
  | [] => h
  | _ :: l => List.Mem.tail _ (ap_r a l' h l)
theorem lb_of (L : Tr) (m : Nat) (z : Tr) (h : In L z) (μ : Nat) (hμ : μ < 3) : nu L m z μ ∈ Lb L m :=
  fm_of _ z _ (fm_of _ μ _ (List.Mem.head _) _ (rg_of _ _ hμ)) _ (sts_of L z h)

/-- a sum of terms with one bound -/
theorem sm_c {A : Type} (f : A → Q) (c : Q) : ∀ L : List A, (∀ a, a ∈ L → ratO.le (f a) c) → ratO.le (sm ratR f L) (ratR.mul (cN ratR L.length) c)
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.zero = ratR.mul ratR.zero c
    lib_ring)
  | a :: L, h => of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (h a (List.Mem.head _)))
      (to_sub ratR ratO _ _ (sm_c f c L (fun b hb => h b (List.Mem.tail _ hb))))) (by
    show ratR.add (ratR.mul (ratR.add ratR.one (cN ratR L.length)) c) (ratR.neg (ratR.add (f a) (sm ratR f L))) = _
    generalize sm ratR f L = x
    generalize f a = y
    generalize cN ratR L.length = n
    lib_ring)

/-- the vector part -/
theorem nrq (h : H4 Q) : ratO.le (nr ratR h.v) (qn ratR h) := of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO h.w) (by
  cases h with | mk w v =>
  cases v
  dsimp only [TwistGap.qn, TwistGap.nr, TwistGap.dot]
  lib_ring)

theorem fo_cg (x g g' : Nat → H4 Q) (h : ∀ l, g l = g' l) (p : Nat × Nat × Nat × Nat) : fo ratR x g p = fo ratR x g' p := by
  unfold PlaqBack.fo CurlMove.hh
  rw [h p.1, h p.2.1, h p.2.2.1, h p.2.2.2]

/-! ## the links of the slice -/

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1)

include hV in
/-- the tree links are the first ones -/
theorem nu_tr (z : Tr) (h : In (cu (q + 1)) z) (ne : z ≠ (q, q, q)) (μ : Nat) (e : td (cu (q + 1)) z = μ) : nu (cu (q + 1)) m z μ < m := by
  have n : si (cu (q + 1)) z ≠ m := fun e => ne (by
    have a := SliceTree.dz_si (cu (q + 1)) z h
    have b := SliceTree.dz_si (cu (q + 1)) (q, q, q) ⟨Nat.lt_succ_self q, Nat.lt_succ_self q, Nat.lt_succ_self q⟩
    rw [e] at a
    rw [TreeHol.si_root q m hV] at b
    exact a.symm.trans b)
  rw [nu_t (cu (q + 1)) m z μ n e.symm]
  exact SliceTree.lt_ne _ _ (si_m (cu (q + 1)) m hV z h) n

theorem td_2 (i j k : Nat) (h : k < q) : td (cu (q + 1)) (i, j, k) = 2 := by
  rcases td_spec (cu (q + 1)) (i, j, k) with ⟨_, e⟩ | ⟨n, _⟩ | ⟨n, _⟩
  · exact e
  · have c : k = q := Nat.succ.inj n
    rw [c] at h
    exact absurd h (Nat.lt_irrefl q)
  · have c : k = q := Nat.succ.inj n
    rw [c] at h
    exact absurd h (Nat.lt_irrefl q)
theorem td_1 (i j : Nat) (h : j < q) : td (cu (q + 1)) (i, j, q) = 1 := by
  rcases td_spec (cu (q + 1)) (i, j, q) with ⟨n, _⟩ | ⟨_, _, e⟩ | ⟨_, n, _⟩
  · exact absurd rfl n
  · exact e
  · have c : j = q := Nat.succ.inj n
    rw [c] at h
    exact absurd h (Nat.lt_irrefl q)

variable (pp : Q) (p0 : ratO.le ratR.zero pp) (hs : ratO.le (db (db (db (db (db (ratR.mul (sq2 q) pp)))))) ratR.one)

include hV p0 hs in
/-- **the small coordinates of the links by the curl** -/
theorem ylk (B Y : Nat → H4 Q) (uB : ∀ l, qn ratR (B l) = ratR.one) (hT : ∀ l, l < m → (Y l).v = o3) (hR : ∀ μ, μ < 3 → (Y (m + μ)).v = o3) (g : Q)
    (g0 : ratO.le ratR.zero g) (hp : ∀ p, p ∈ Pb (cu (q + 1)) m → ratO.le (nr ratR (plq ratR B p).v) pp)
    (hG : ∀ p, p ∈ Pb (cu (q + 1)) m → ratO.le (nr ratR (qa ratR (fo ratR B (rd ratR B Y) p) (qg ratR (fo ratR B (rd ratR B (fun _ => qo ratR)) p))).v) g)
    (z : Tr) (hz : In (cu (q + 1)) z) (μ : Nat) (hμ : μ < 3) : ratO.le (nr ratR (Y (nu (cu (q + 1)) m z μ)).v) (ratR.mul g (Bd (sq2 q) ratR.one)) := by
  have ir : In (cu (q + 1)) (q, q, q) := ⟨Nat.lt_succ_self q, Nat.lt_succ_self q, Nat.lt_succ_self q⟩
  have rr : ∀ μ, μ < 3 → (Y (nu (cu (q + 1)) m (q, q, q) μ)).v = o3 := fun μ h => by
    rw [nu_c (cu (q + 1)) m (q, q, q) μ (TreeHol.si_root q m hV)]
    exact hR μ h
  exact TreeCurl.tree q (fun z μ => B (nu (cu (q + 1)) m z μ)) (fun z μ => uB _)
    (fun z p => qm ratR (qm ratR (B (pc (cu (q + 1)) m z p).1) (B (pc (cu (q + 1)) m z p).2.1)) (qc ratR (B (pc (cu (q + 1)) m z p).2.2.1)))
    (fun z p => plq ratR B (pc (cu (q + 1)) m z p))
    (fun z p => un_mul ratR _ _ (un_mul ratR _ _ (uB _) (uB _)) ((qn_qc ratR _).trans (uB _)))
    (fun z p => PlaqBack.plq_un ratR B uB _) (fun z p => rfl) (fun z μ => (Y (nu (cu (q + 1)) m z μ)).v) g pp g0 p0
    (fun z hz p hpl => by
      have h := hG _ (pb_of (cu (q + 1)) m z hz p hpl)
      rw [TreeCurl.fo_form B Y uB] at h
      exact h)
    (fun z hz p hpl => hp _ (pb_of (cu (q + 1)) m z hz p hpl)) hs
    (fun i j k hi hj hk => hT _ (nu_tr q m hV (i, j, k) (TreeCurl.inn q i j k hi hj (Nat.le_of_lt hk)) (fun e => Nat.lt_irrefl q (by
      have c : k = q := congrArg (fun z : Tr => z.2.2) e
      rw [c] at hk
      exact hk)) 2 (td_2 q i j k hk)))
    (fun i j hi hj => hT _ (nu_tr q m hV (i, j, q) (TreeCurl.inn q i j q hi (Nat.le_of_lt hj) (Nat.le_refl q)) (fun e => Nat.lt_irrefl q (by
      have c : j = q := congrArg (fun z : Tr => z.2.1) e
      rw [c] at hj
      exact hj)) 1 (td_1 q i j hj)))
    (fun i hi => hT _ (nu_tr q m hV (i, q, q) (TreeCurl.inn q i q q (Nat.le_of_lt hi) (Nat.le_refl q) (Nat.le_refl q)) (fun e => Nat.lt_irrefl q (by
      have c : i = q := congrArg (fun z : Tr => z.1) e
      rw [c] at hi
      exact hi)) 0 (TreeHol.td0 q i)))
    (rr 0 (Nat.succ_pos 2)) (rr 1 (Nat.succ_lt_succ (Nat.succ_pos 1))) (rr 2 (Nat.lt_succ_self 2)) z hz μ hμ

/-! ## the form -/

/-- the constant for the links -/
def Cy : Q := Bd (sq2 q) ratR.one
/-- the constant for the covariant difference of k -/
def Ct : Q := ratR.add (db ratR.one) (db (ratR.add (db (Cy q)) (db (Cy q))))
/-- the constant for the sites -/
def Cz : Q := ratR.mul (Ct q) (Ck (sq2 q) ratR.one)

variable (B B' : Nat → H4 Q) (uB : ∀ l, qn ratR (B l) = ratR.one) (uB' : ∀ l, qn ratR (B' l) = ratR.one) (y y' k : Nat → (Nat → Q) → H4 Q)
  (hp : ∀ p, p ∈ Pb (cu (q + 1)) m → ratO.le (nr ratR (plq ratR B p).v) pp) (hp' : ∀ p, p ∈ Pb (cu (q + 1)) m → ratO.le (nr ratR (plq ratR B' p).v) pp)
  (y0 : ∀ l, y l z0 = qo ratR) (y0' : ∀ l, y' l z0 = qo ratR) (k0 : ∀ i, k i z0 = qo ratR) (w : Nat → Q)
  (hT : ∀ l, l < m → (y l w).v = o3) (hR : ∀ μ, μ < 3 → (y (m + μ) w).v = o3) (hT' : ∀ l, l < m → (y' l w).v = o3) (hR' : ∀ μ, μ < 3 → (y' (m + μ) w).v = o3)
  (hk : (k m w).v = o3)

/-- the form of the slice -/
def Qs (w : Nat → Q) : Q := Q0 (Fs (sL (cu (q + 1)) m) (tL (cu (q + 1)) m) B B' y y' k (Lb (cu (q + 1)) m) (Pb (cu (q + 1)) m)) w

theorem q_nn : ratO.le ratR.zero (Qs q m B B' y y' k w) := GaussSum.sm_nn ratR ratO _ _ (fun f _ => PlaqQuad.qn0 ratR ratO _)

/-- one term of the form -/
theorem trm (f : (Nat → Q) → H4 Q) (hf : f ∈ Fs (sL (cu (q + 1)) m) (tL (cu (q + 1)) m) B B' y y' k (Lb (cu (q + 1)) m) (Pb (cu (q + 1)) m)) :
    ratO.le (nr ratR (qa ratR (f w) (qg ratR (f z0))).v) (Qs q m B B' y y' k w) :=
  ratO.le_trans _ _ _ (nrq _) (BaseNear.mem_le (fun f : (Nat → Q) → H4 Q => qn ratR (qa ratR (f w) (qg ratR (f z0)))) (fun f => PlaqQuad.qn0 ratR ratO _) _ f hf)

include hV p0 hs uB uB' hp hp' y0 y0' k0 hT hR hT' hR' hk in
/-- **all coordinates by the form** -/
theorem points : (∀ z, In (cu (q + 1)) z → ∀ μ, μ < 3 → ratO.le (nr ratR (y (nu (cu (q + 1)) m z μ) w).v) (ratR.mul (Qs q m B B' y y' k w) (Cy q)) ∧
      ratO.le (nr ratR (y' (nu (cu (q + 1)) m z μ) w).v) (ratR.mul (Qs q m B B' y y' k w) (Cy q))) ∧
    ∀ z, In (cu (q + 1)) z → ratO.le (nr ratR (k (si (cu (q + 1)) z) w).v) (ratR.mul (Qs q m B B' y y' k w) (Cz q)) := by
  have g0 := q_nn q m B B' y y' k w
  have a1 : ∀ z, In (cu (q + 1)) z → ∀ μ, μ < 3 → ratO.le (nr ratR (y (nu (cu (q + 1)) m z μ) w).v) (ratR.mul (Qs q m B B' y y' k w) (Cy q)) :=
    ylk q m hV pp p0 hs B (fun l => y l w) uB hT hR _ g0 hp (fun p h => by
      have t := trm q m B B' y y' k w _ (ap_r _ _ (ap_l _ _ _ (mp_of (fun p w => fo ratR B (fun l => cj ratR (qc ratR (B l)) (y l w)) p) p _ h)) _)
      have e : fo ratR B (fun l => cj ratR (qc ratR (B l)) (y l z0)) p = fo ratR B (rd ratR B (fun _ => qo ratR)) p := fo_cg B _ _ (fun l => by
        show cj ratR (qc ratR (B l)) (y l z0) = cj ratR (qc ratR (B l)) (qo ratR)
        rw [y0 l]) p
      have t2 : ratO.le (nr ratR (qa ratR (fo ratR B (rd ratR B (fun l => y l w)) p) (qg ratR (fo ratR B (fun l => cj ratR (qc ratR (B l)) (y l z0)) p))).v) _ := t
      rw [e] at t2
      exact t2)
  have a2 : ∀ z, In (cu (q + 1)) z → ∀ μ, μ < 3 → ratO.le (nr ratR (y' (nu (cu (q + 1)) m z μ) w).v) (ratR.mul (Qs q m B B' y y' k w) (Cy q)) :=
    ylk q m hV pp p0 hs B' (fun l => y' l w) uB' hT' hR' _ g0 hp' (fun p h => by
      have t := trm q m B B' y y' k w _ (ap_r _ _ (ap_r _ _ (mp_of (fun p w => fo ratR B' (fun l => cj ratR (qc ratR (B' l)) (y' l w)) p) p _ h) _) _)
      have e : fo ratR B' (fun l => cj ratR (qc ratR (B' l)) (y' l z0)) p = fo ratR B' (rd ratR B' (fun _ => qo ratR)) p := fo_cg B' _ _ (fun l => by
        show cj ratR (qc ratR (B' l)) (y' l z0) = cj ratR (qc ratR (B' l)) (qo ratR)
        rw [y0' l]) p
      have t2 : ratO.le (nr ratR (qa ratR (fo ratR B' (rd ratR B' (fun l => y' l w)) p) (qg ratR (fo ratR B' (fun l => cj ratR (qc ratR (B' l)) (y' l z0)) p))).v) _ := t
      rw [e] at t2
      exact t2)
  refine ⟨fun z hz μ hμ => ⟨a1 z hz μ hμ, a2 z hz μ hμ⟩, ?_⟩
  have et : ratR.add (db (Qs q m B B' y y' k w)) (db (ratR.add (db (ratR.mul (Qs q m B B' y y' k w) (Cy q))) (db (ratR.mul (Qs q m B B' y y' k w) (Cy q))))) =
      ratR.mul (Qs q m B B' y y' k w) (Ct q) := by
    unfold Ct db
    generalize Qs q m B B' y y' k w = x
    generalize Cy q = c
    lib_ring
  have hD : ∀ z, In (cu (q + 1)) z → ∀ μ, μ < 3 → ratO.le (nr ratR (AdGap.df3 ratR (AdGap.rot ratR (B' (nu (cu (q + 1)) m z μ)) (k (si (cu (q + 1)) (up3 (cu (q + 1)) z μ)) w).v)
      (k (si (cu (q + 1)) z) w).v)) (ratR.mul (Qs q m B B' y y' k w) (Ct q)) := fun z hz μ hμ => by
    have t := trm q m B B' y y' k w _ (ap_l _ _ _ (mp_of (fun l w => gt ratR (k (sL (cu (q + 1)) m l) w) (y' l w) (k (tL (cu (q + 1)) m l) w) (B' l) (y l w) (B l)) _ _
      (lb_of (cu (q + 1)) m z hz μ hμ)))
    have t2 : ratO.le (nr ratR (qa ratR (gt ratR (k (sL (cu (q + 1)) m (nu (cu (q + 1)) m z μ)) w) (y' (nu (cu (q + 1)) m z μ) w) (k (tL (cu (q + 1)) m (nu (cu (q + 1)) m z μ)) w)
        (B' (nu (cu (q + 1)) m z μ)) (y (nu (cu (q + 1)) m z μ) w) (B (nu (cu (q + 1)) m z μ)))
      (qg ratR (gt ratR (k (sL (cu (q + 1)) m (nu (cu (q + 1)) m z μ)) z0) (y' (nu (cu (q + 1)) m z μ) z0) (k (tL (cu (q + 1)) m (nu (cu (q + 1)) m z μ)) z0)
        (B' (nu (cu (q + 1)) m z μ)) (y (nu (cu (q + 1)) m z μ) z0) (B (nu (cu (q + 1)) m z μ))))).v) _ := t
    rw [k0, k0, y0, y0', KTree.gt_form, sL_nu (cu (q + 1)) m hV z hz μ hμ, tL_nu (cu (q + 1)) m hV z hz μ hμ] at t2
    have r := KTree.kd _ _ _ _ _ _ _ _ t2 (a1 z hz μ hμ) (a2 z hz μ hμ)
    rw [et] at r
    exact r
  have T0 : ratO.le ratR.zero (ratR.mul (Qs q m B B' y y' k w) (Ct q)) :=
    ratO.le_trans _ _ _ (TwistGap.nr0 ratR ratO _) (hD (q, q, q) ⟨Nat.lt_succ_self q, Nat.lt_succ_self q, Nat.lt_succ_self q⟩ 0 (Nat.succ_pos 2))
  intro z hz
  refine ratO.le_trans _ _ _ (KTree.ktree q (fun z μ => B' (nu (cu (q + 1)) m z μ)) (fun z μ => uB' _) (fun z => (k (si (cu (q + 1)) z) w).v) _ T0 hD (by
    show (k (si (cu (q + 1)) (q, q, q)) w).v = o3
    rw [TreeHol.si_root q m hV]
    exact hk) z hz) (R2aAbs.leq ratR ratO _ _ (by
    unfold Cz
    generalize Qs q m B B' y y' k w = x
    generalize Ct q = c
    generalize Ck (sq2 q) ratR.one = d
    lib_ring))

/-- the size of the coordinates -/
def Nm (w : Nat → Q) : Q := ratR.add (sm ratR (fun l => ratR.add (nr ratR (y l w).v) (nr ratR (y' l w).v)) (Lb (cu (q + 1)) m))
  (sm ratR (fun z => nr ratR (k (si (cu (q + 1)) z) w).v) (sts3 (cu (q + 1))))
/-- the constant of the gap -/
def Mg : Q := ratR.add (ratR.mul (cN ratR (Lb (cu (q + 1)) m).length) (ratR.add (Cy q) (Cy q))) (ratR.mul (cN ratR (sts3 (cu (q + 1))).length) (Cz q))

include hV p0 hs uB uB' hp hp' y0 y0' k0 hT hR hT' hR' hk in
/-- **the gap of the form of a slice** -/
theorem gap (γ : Q) (γ0 : ratO.le ratR.zero γ) (hγ : ratO.le (ratR.mul γ (Mg q m)) ratR.one) : ratO.le (ratR.mul γ (Nm q m y y' k w)) (Qs q m B B' y y' k w) := by
  obtain ⟨a, b⟩ := points q m hV pp p0 hs B B' uB uB' y y' k hp hp' y0 y0' k0 w hT hR hT' hR' hk
  have s1 := sm_c (fun l => ratR.add (nr ratR (y l w).v) (nr ratR (y' l w).v)) (ratR.mul (Qs q m B B' y y' k w) (ratR.add (Cy q) (Cy q))) (Lb (cu (q + 1)) m) (fun l hl => by
    obtain ⟨z, hz, hl⟩ := mem_fm _ _ _ hl
    obtain ⟨μ, hμ, hl⟩ := mem_fm _ _ _ hl
    cases hl with
    | tail _ h => exact nomatch h
    | head =>
      obtain ⟨u, v⟩ := a z (sts3_in _ z hz) μ (rg_lt _ _ hμ)
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ u) (to_sub ratR ratO _ _ v)) ?_
      generalize nr ratR (y (nu (cu (q + 1)) m z μ) w).v = x1
      generalize nr ratR (y' (nu (cu (q + 1)) m z μ) w).v = x2
      generalize Qs q m B B' y y' k w = x3
      generalize Cy q = x4
      lib_ring)
  have s2 := sm_c (fun z => nr ratR (k (si (cu (q + 1)) z) w).v) (ratR.mul (Qs q m B B' y y' k w) (Cz q)) (sts3 (cu (q + 1))) (fun z hz => b z (sts3_in _ z hz))
  have s3 := ratO.mul_nonneg _ _ γ0 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ s1) (to_sub ratR ratO _ _ s2))
  have s4 := ratO.mul_nonneg _ _ (q_nn q m B B' y y' k w) (to_sub ratR ratO _ _ hγ)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ s3 s4) ?_
  unfold Nm Mg
  generalize sm ratR (fun l => ratR.add (nr ratR (y l w).v) (nr ratR (y' l w).v)) (Lb (cu (q + 1)) m) = x1
  generalize sm ratR (fun z => nr ratR (k (si (cu (q + 1)) z) w).v) (sts3 (cu (q + 1))) = x2
  generalize Qs q m B B' y y' k w = x3
  generalize Cy q = x4
  generalize Cz q = x5
  generalize cN ratR (Lb (cu (q + 1)) m).length = n1
  generalize cN ratR (sts3 (cu (q + 1))).length = n2
  lib_ring
end

end FormGap
#print axioms FormGap.mp_of
#print axioms FormGap.ap_l
#print axioms FormGap.ap_r
#print axioms FormGap.lb_of
#print axioms FormGap.sm_c
#print axioms FormGap.nrq
#print axioms FormGap.fo_cg
#print axioms FormGap.nu_tr
#print axioms FormGap.td_2
#print axioms FormGap.td_1
#print axioms FormGap.ylk
#print axioms FormGap.q_nn
#print axioms FormGap.trm
#print axioms FormGap.points
#print axioms FormGap.gap
