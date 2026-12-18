/-
  ym/BoxProd — T45C-g5 step g5-9c (ii), conclusion: the masked Wilson integrals of two periodic boxes agree.  Let φ be
  the injection of plaquette positions of ym/PlaqIdx.  If the mask M of the small box contains no plaquette at the
  cut, the mask M′ of the large box is the image of M, and the observable X′ has the value of X at ρ ∘ phiV, then
      ∫_{H+d} X′ Π_{M′} w = ∫_H X Π_M w
  for the truncated Wilson weights w = 1 + Σ_{k<n} a_k w_p^k of every gauge group.
    prodB_sh, prodC_val   the masked product as a product over positions
    pow_val, sumC_val     truncated exponentials of equal values
    wpF_val               the plaquette variables at i and φ i
    prod_emb              the masked products agree
    box_Z                 **the masked integrals agree**
  Lean 4 core only, no axioms.
-/
import ym.PlaqIdx
import ym.DupAlgHE

namespace BoxProd

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing PlaqAlg HaarGenP
  Seeds HaarE HaarPolyE DupAlgHE SiteSum TorusSites TorusDeg TorusFar WilsonMatch GapWilson BoxMap PlaqMap PlaqIdx

theorem prodB_sh (g : Nat → Q) : ∀ n k, prodB g (k + 1) n = prodB (fun i => g (i + 1)) k n
  | 0, _ => rfl
  | n + 1, k => by
    show mulQ (g (k + 1)) (prodB g (k + 1 + 1) n) = mulQ (g (k + 1)) (prodB (fun i => g (i + 1)) (k + 1) n)
    rw [prodB_sh g n (k + 1)]

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem prodC_val (L : Nat) (ρ : Nat → Q) (f : Nat → MP) : ∀ (M : List Bool) (k : Nat),
    evP ρ (prodC ratR ratO (HaarGenE.haarGen G h hh L) f k M) =
      prodB (fun i => cond (nthB M i) (evP ρ (f (k + i))) oneQ) 0 M.length
  | [], _ => evP_C ρ oneQ
  | b :: M, k => by
    show evP ρ (mpMul (cond b (f k) (mpC oneQ)) (prodC ratR ratO (HaarGenE.haarGen G h hh L) f (k + 1) M)) =
      mulQ (cond b (evP ρ (f (k + 0))) oneQ) (prodB (fun i => cond (nthB (b :: M) i) (evP ρ (f (k + i))) oneQ) (0 + 1) M.length)
    refine (evP_mul ρ (cond b (f k) (mpC oneQ)) (prodC ratR ratO (HaarGenE.haarGen G h hh L) f (k + 1) M)).trans ?_
    rw [prodC_val L ρ f M (k + 1), prodB_sh, WSplit.ev_cond, evP_C]
    refine congrArg (mulQ (cond b (evP ρ (f k)) oneQ)) ?_
    refine RevBlock.prodB_congr_lt _ _ _ (fun i _ => ?_)
    show cond (nthB M i) (evP ρ (f (k + 1 + i))) oneQ = cond (nthB M i) (evP ρ (f (k + (i + 1)))) oneQ
    rw [Nat.add_assoc, Nat.add_comm 1 i]

include hh in
theorem pow_val (L L' : Nat) (ρ ρ' : Nat → Q) (W W' : MP) (e : evP ρ W = evP ρ' W') : ∀ k,
    evP ρ (PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L) W k) =
      evP ρ' (PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L') W' k)
  | 0 => (evP_C ρ oneQ).trans (evP_C ρ' oneQ).symm
  | k + 1 => by
    show evP ρ (mpMul (PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L) W k) W) =
      evP ρ' (mpMul (PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L') W' k) W')
    refine ((evP_mul ρ (PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L) W k) W).trans ?_).trans
      (evP_mul ρ' (PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L') W' k) W').symm
    rw [pow_val L L' ρ ρ' W W' e k, e]

include hh in
theorem sumC_val (L L' : Nat) (ρ ρ' : Nat → Q) (a : Nat → Q) (W W' : MP) (e : evP ρ W = evP ρ' W') : ∀ n,
    evP ρ (PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh L) a W n) =
      evP ρ' (PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh L') a W' n)
  | 0 => (evP_C ρ zeroQ).trans (evP_C ρ' zeroQ).symm
  | n + 1 => by
    show evP ρ (mpAdd (PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh L) a W n)
        (mpMul (mpC (a n)) (PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L) W n))) =
      evP ρ' (mpAdd (PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh L') a W' n)
        (mpMul (mpC (a n)) (PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L') W' n)))
    refine ((evP_add ρ (PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh L) a W n)
        (mpMul (mpC (a n)) (PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L) W n))).trans ?_).trans
      (evP_add ρ' (PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh L') a W' n)
        (mpMul (mpC (a n)) (PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L') W' n))).symm
    have m1 := evP_mul ρ (mpC (a n)) (PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L) W n)
    have m2 := evP_mul ρ' (mpC (a n)) (PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L') W' n)
    rw [m1, m2, evP_C ρ (a n), evP_C ρ' (a n), sumC_val L L' ρ ρ' a W W' e n, pow_val G h hh L L' ρ ρ' W W' e n]

/-- the truncated weight of plaquette i of the box H -/
def wt (H : Nat) (a : Nat → Q) (n i : Nat) : MP :=
  wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H))
    (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) a (wpF G H i) n) ratR.one i

theorem plen (H : Nat) : (plaqL H).length = (PL H).length := by rw [plaqL_eq]; exact len_map' _ _

theorem wpF_at (H i : Nat) (hi : i < (PL H).length) : wpF G H i = wq G.N (quadOf H (getA p00 (PL H) i)) := by
  rw [wpF_lt G H i (by rw [plen]; exact hi), plaqL_eq, nthQ_map p00 (quadOf H) (PL H) i hi]

/-- **the plaquette variables at i and φ i** -/
theorem wpF_val (hN : 0 < G.N) (H d : Nat) (ρ : Nat → Q) (i j : Nat) (hi : i < (PL H).length) (hj : j < (PL (H + d)).length)
    (im : Im H d i j) (hcut : ∀ t c1 c2 c3 pl, t < 2 * H → c1 < 2 * H → c2 < 2 * H → c3 < 2 * H →
      getA p00 (PL H) i = (site H t c1 c2 c3, pl) → NoCut H t c1 c2 c3) :
    evP (ρE G.N H d ρ) (wpF G H i) = evP ρ (wpF G (H + d) j) := by
  obtain ⟨t, c1, c2, c3, pl, h0, h1, h2, h3, e1, e2⟩ := im
  rw [wpF_at G H i hi, wpF_at G (H + d) j hj, e1, e2,
    quad_emb H d t c1 c2 c3 h0 h1 h2 h3 (hcut t c1 c2 c3 pl h0 h1 h2 h3 e1) pl]
  exact wq_val G.N hN H d ρ _

theorem wt_val (H H' : Nat) (a : Nat → Q) (n i j : Nat) (ρ ρ' : Nat → Q) (e : evP ρ (wpF G H i) = evP ρ' (wpF G H' j)) :
    evP ρ (wt G h hh H a n i) = evP ρ' (wt G h hh H' a n j) := by
  show evP ρ (mpAdd (mpC oneQ) (PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) a (wpF G H i) n)) =
    evP ρ' (mpAdd (mpC oneQ) (PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H')) a (wpF G H' j) n))
  refine ((evP_add ρ (mpC oneQ) (PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) a (wpF G H i) n)).trans ?_).trans
    (evP_add ρ' (mpC oneQ) (PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H')) a (wpF G H' j) n)).symm
  rw [evP_C ρ oneQ, evP_C ρ' oneQ, sumC_val G h hh (nLinks H) (nLinks H') ρ ρ' a _ _ e n]

/-- the mask of the small box avoids the cut -/
def MCut (H : Nat) (M : List Bool) : Prop := ∀ i, i < (PL H).length → nthB M i = true →
  ∀ t c1 c2 c3 pl, t < 2 * H → c1 < 2 * H → c2 < 2 * H → c3 < 2 * H →
    getA p00 (PL H) i = (site H t c1 c2 c3, pl) → NoCut H t c1 c2 c3

theorem cond_t {α : Type} (u v : α) : cond true u v = u := rfl

theorem cond_f {α : Type} (u v : α) : cond false u v = v := rfl

theorem cond_congr {α : Type} (b c : Bool) (u v w : α) (hb : b = c) (huv : c = true → u = v) :
    cond b u w = cond c v w := by
  cases hb
  cases b with
  | false => rfl
  | true => rw [huv rfl]

/-- one factor of the masked products -/
theorem pt_eq (hN : 0 < G.N) (H d : Nat) (a : Nat → Q) (n : Nat) (φ : Nat → Nat)
    (hr : ∀ i, i < (PL H).length → φ i < (PL (H + d)).length)
    (him : ∀ i, i < (PL H).length → Im H d i (φ i))
    (M M' : List Bool) (hcut : MCut H M)
    (hφ : ∀ i, i < (PL H).length → nthB M' (φ i) = nthB M i) (ρ : Nat → Q) (i : Nat) (hi : i < (PL H).length) :
    cond (nthB M' (φ i)) (evP ρ (wt G h hh (H + d) a n (φ i))) oneQ =
      cond (nthB M i) (evP (ρE G.N H d ρ) (wt G h hh H a n i)) oneQ := by
  exact cond_congr _ _ _ _ _ (hφ i hi) (fun e =>
    (wt_val G h hh H (H + d) a n i (φ i) (ρE G.N H d ρ) ρ
      (wpF_val G hN H d ρ i (φ i) hi (hr i hi) (him i hi) (hcut i hi e))).symm)

/-- the masked product, as a product over all factors -/
theorem prod_all (H : Nat) (a : Nat → Q) (n : Nat) (M : List Bool) (hM : M.length = (PL H).length) (ρ : Nat → Q) :
    evP ρ (prodC ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (wt G h hh H a n) 0 M) =
      prodB (fun i => cond (nthB M i) (evP ρ (wt G h hh H a n (0 + i))) oneQ) 0 (PL H).length := by
  rw [prodC_val G h hh, hM]

/-- **the masked products agree** -/
theorem prod_emb (hN : 0 < G.N) (H d : Nat) (a : Nat → Q) (n : Nat) (φ : Nat → Nat)
    (hr : ∀ i, i < (PL H).length → φ i < (PL (H + d)).length)
    (hinj : ∀ i j, i < (PL H).length → j < (PL H).length → φ i = φ j → i = j)
    (him : ∀ i, i < (PL H).length → Im H d i (φ i))
    (M M' : List Bool) (hM : M.length = (PL H).length) (hM' : M'.length = (PL (H + d)).length) (hcut : MCut H M)
    (hφ : ∀ i, i < (PL H).length → nthB M' (φ i) = nthB M i)
    (hout : ∀ b, b < (PL (H + d)).length → (∀ i, i < (PL H).length → φ i ≠ b) → nthB M' b = false) (ρ : Nat → Q) :
    evP ρ (prodC ratR ratO (HaarGenE.haarGen G h hh (nLinks (H + d))) (wt G h hh (H + d) a n) 0 M') =
      evP (ρE G.N H d ρ) (prodC ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (wt G h hh H a n) 0 M) := by
  rw [prod_all G h hh (H + d) a n M' hM' ρ, prod_all G h hh H a n M hM (ρE G.N H d ρ),
    LinkEmb.prodB_emb φ (PL (H + d)).length (PL H).length _ hr hinj (fun b hb hne => by
      show cond (nthB M' b) _ oneQ = oneQ
      rw [hout b hb hne]
      rfl)]
  refine RevBlock.prodB_congr_lt _ _ _ (fun i hi => ?_)
  show cond (nthB M' (φ i)) (evP ρ (wt G h hh (H + d) a n (0 + φ i))) oneQ =
    cond (nthB M i) (evP (ρE G.N H d ρ) (wt G h hh H a n (0 + i))) oneQ
  rw [Nat.zero_add, Nat.zero_add]
  exact pt_eq G h hh hN H d a n φ hr him M M' hcut hφ ρ i hi

/-! ## variables -/

theorem inBlk_of (B n : Nat) (S : List Bool) (hS : S.length = n) (F : MP) (hF : BlockDep.VarsIn B S F) :
    ∀ t, t ∈ F → LinkEmb.InBlk B n t.2 := fun t ht v hv => by
  obtain ⟨b, r, e, hr, hb⟩ := hF t ht v hv
  refine ⟨b, r, ?_, hr, e⟩
  cases Nat.lt_or_ge b n with
  | inl g => exact g
  | inr g => rw [nthB_ge S b (by rw [hS]; exact g)] at hb; exact absurd hb Bool.noConfusion

include hh in
theorem vi_prodC (L : Nat) (S : List Bool) (f : Nat → MP) (hf : ∀ i, BlockDep.VarsIn (2 * G.N * G.N) S (f i)) :
    ∀ (M : List Bool) (k : Nat), BlockDep.VarsIn (2 * G.N * G.N) S (prodC ratR ratO (HaarGenE.haarGen G h hh L) f k M)
  | [], _ => BlockDep.vi_C _ S _
  | true :: M, k => BlockDep.vi_mul _ _ (hf k) (vi_prodC L S f hf M (k + 1))
  | false :: M, k => BlockDep.vi_mul _ _ (BlockDep.vi_C _ S _) (vi_prodC L S f hf M (k + 1))

theorem vi_wpF (H i : Nat) : BlockDep.VarsIn (2 * G.N * G.N) (AreaUpper.tr (nLinks H)) (wpF G H i) := by
  cases e : Nat.blt i (plaqL H).length with
  | true =>
    have hi : i < (plaqL H).length := Nat.le_of_ble_eq_true e
    have hl := quad_lt H _ (nthQ_mem _ i hi)
    rw [wpF_lt G H i hi]
    exact vi_wq G _ _ (Reach.nth_tr _ _ hl.1) (Reach.nth_tr _ _ hl.2.1) (Reach.nth_tr _ _ hl.2.2.1) (Reach.nth_tr _ _ hl.2.2.2)
  | false =>
    show BlockDep.VarsIn _ _ (cond (Nat.blt i (plaqL H).length) _ _)
    rw [e]
    exact BlockDep.vi_C _ _ _

theorem vi_wt (H : Nat) (a : Nat → Q) (n i : Nat) :
    BlockDep.VarsIn (2 * G.N * G.N) (AreaUpper.tr (nLinks H)) (wt G h hh H a n i) :=
  BlockDep.vi_app (BlockDep.vi_C _ _ _) (vi_sumC G h hh (nLinks H) _ a _ (vi_wpF G H i) n)

/-- **the masked integrals of the two boxes agree** -/
theorem box_Z (hN : 0 < G.N) (H d : Nat) (a : Nat → Q) (n : Nat) (φ : Nat → Nat)
    (hr : ∀ i, i < (PL H).length → φ i < (PL (H + d)).length)
    (hinj : ∀ i j, i < (PL H).length → j < (PL H).length → φ i = φ j → i = j)
    (him : ∀ i, i < (PL H).length → Im H d i (φ i))
    (M M' : List Bool) (hM : M.length = (PL H).length) (hM' : M'.length = (PL (H + d)).length) (hcut : MCut H M)
    (hφ : ∀ i, i < (PL H).length → nthB M' (φ i) = nthB M i)
    (hout : ∀ b, b < (PL (H + d)).length → (∀ i, i < (PL H).length → φ i ≠ b) → nthB M' b = false)
    (X X' : MP) (hX : BlockDep.VarsIn (2 * G.N * G.N) (AreaUpper.tr (nLinks H)) X)
    (eX : ∀ ρ, evP ρ X' = evP (ρE G.N H d ρ) X) :
    ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks (H + d))) (wt G h hh (H + d) a n) M' X' =
      ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (wt G h hh H a n) M X := by
  show integN G h (nLinks (H + d)) (mpMul X' (prodC ratR ratO (HaarGenE.haarGen G h hh (nLinks (H + d))) (wt G h hh (H + d) a n) 0 M')) =
    integN G h (nLinks H) (mpMul X (prodC ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (wt G h hh H a n) 0 M))
  rw [← integG_eq, ← integG_eq]
  refine box_pair G h hh H d _ _ (inBlk_of _ _ _ (AreaUpper.len_tr _) _
    (BlockDep.vi_mul _ _ hX (vi_prodC G h hh (nLinks H) _ _ (vi_wt G h hh H a n) M 0))) (fun ρ => ?_)
  refine ((evP_mul ρ X' (prodC ratR ratO (HaarGenE.haarGen G h hh (nLinks (H + d))) (wt G h hh (H + d) a n) 0 M')).trans ?_).trans
    (evP_mul (ρE G.N H d ρ) X (prodC ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (wt G h hh H a n) 0 M)).symm
  rw [eX ρ, prod_emb G h hh hN H d a n φ hr hinj him M M' hM hM' hcut hφ hout ρ]

end

end BoxProd

#print axioms BoxProd.prodC_val
#print axioms BoxProd.wpF_val
#print axioms BoxProd.cond_t
#print axioms BoxProd.cond_f
#print axioms BoxProd.cond_congr
#print axioms BoxProd.pt_eq
#print axioms BoxProd.prod_all
#print axioms BoxProd.prod_emb
#print axioms BoxProd.box_Z
