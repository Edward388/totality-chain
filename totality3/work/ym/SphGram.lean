/-
  ym/SphGram — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 30b-4): polynomials on the sphere of quaternions of bounded
  degree are bounded, with a Lipschitz constant, by their mean square.
    ip          the moment of a product
    pr          the part of P along a list of orthogonal polynomials
    gs          **for every finite list of polynomials an orthogonal list with positive squares which spans them at the unit quaternions**
                (a remainder with square 0 vanishes there by SphStrict.strict, so nothing has to be known about the relations between them)
    bessel      the square of one coefficient is at most the mean square
    bound       **|P| ≤ B s and |P(z) − P(y)| ≤ B s h at unit points with |z − y| ≤ h, when the mean square is at most s²**
  Lean 4 core only, no axioms.
-/
import ym.SphStrict

namespace SphGram

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.HaarScale SphPos HomPos RadMom LeftInv SphNet SphStrict
open YMChain (Pos)

def ip (P b : MP) : Q := momP (mpMul P b)
def cf (b P : MP) : Q := ratR.mul (ip P b) (invQ (ip b b))
def pr (P : MP) : List MP → MP
  | [] => []
  | b :: bs => mpAdd (mpScale (cf b P) [] b) (pr P bs)
def OS : List MP → Prop
  | [] => True
  | b :: bs => MPIdent.VarsLt 4 b ∧ Pos ratR ratO (ip b b) ∧ (∀ c, c ∈ bs → ip c b = ratR.zero) ∧ OS bs
def Sp (bs : List MP) (P : MP) : Prop := ∀ ρ, n4 ρ = ratR.one → evP ρ P = evP ρ (pr P bs)

theorem vs (c : Q) (P : MP) (h : MPIdent.VarsLt 4 P) : MPIdent.VarsLt 4 (mpScale c [] P) := MPIdent.vl_scale c (m := []) (fun _ k => nomatch k) h

theorem ev_s (ρ : Nat → Q) (c : Q) (P : MP) : evP ρ (mpScale c [] P) = ratR.mul c (evP ρ P) := by
  rw [evP_scale]
  show ratR.mul (ratR.mul c ratR.one) (evP ρ P) = _
  lib_ring

/-! ## the moment of a product -/

/-- linear in the first factor -/
theorem ip_l (k : Q) (b P c : MP) (hb : MPIdent.VarsLt 4 b) (hP : MPIdent.VarsLt 4 P) (hc : MPIdent.VarsLt 4 c) :
    ip (mpAdd (mpScale k [] b) P) c = ratR.add (ratR.mul k (ip b c)) (ip P c) := by
  have h : momP (mpMul (mpAdd (mpScale k [] b) P) c) = momP (mpAdd (mpScale k [] (mpMul b c)) (mpMul P c)) :=
    mom_unit _ _ (MPIdent.vl_mul hc (MPIdent.vl_app (vs k b hb) hP)) (MPIdent.vl_app (vs k _ (MPIdent.vl_mul hc hb)) (MPIdent.vl_mul hc hP)) (fun ρ _ => by
      rw [evP_mul, evP_add, ev_s, evP_add, ev_s, evP_mul, evP_mul]
      show ratR.mul (ratR.add (ratR.mul k (evP ρ b)) (evP ρ P)) (evP ρ c) = ratR.add (ratR.mul k (ratR.mul (evP ρ b) (evP ρ c))) (ratR.mul (evP ρ P) (evP ρ c))
      lib_ring)
  refine h.trans ((HaarLin.momP_app _ _).trans ?_)
  rw [HaarLin.momP_scale]
  rfl

theorem ip_s (b c : MP) (hb : MPIdent.VarsLt 4 b) (hc : MPIdent.VarsLt 4 c) : ip b c = ip c b :=
  mom_unit _ _ (MPIdent.vl_mul hc hb) (MPIdent.vl_mul hb hc) (fun ρ _ => by
    rw [evP_mul, evP_mul]
    show ratR.mul (evP ρ b) (evP ρ c) = ratR.mul (evP ρ c) (evP ρ b)
    lib_ring)

theorem ip_e (P P' c : MP) (hP : MPIdent.VarsLt 4 P) (hP' : MPIdent.VarsLt 4 P') (hc : MPIdent.VarsLt 4 c) (h : ∀ ρ, n4 ρ = ratR.one → evP ρ P = evP ρ P') : ip P c = ip P' c :=
  mom_unit _ _ (MPIdent.vl_mul hc hP) (MPIdent.vl_mul hc hP') (fun ρ hρ => by rw [evP_mul, evP_mul, h ρ hρ])

theorem ip_nn (P : MP) (hP : MPIdent.VarsLt 4 P) : ratO.le ratR.zero (ip P P) := sph_pos _ (MPIdent.vl_mul hP hP) (fun ρ _ => by
  rw [evP_mul]
  exact sq0 _)

/-! ## orthogonal lists -/

theorem os_vl : ∀ bs : List MP, OS bs → ∀ b, b ∈ bs → MPIdent.VarsLt 4 b
  | [], _, _, h => nomatch h
  | c :: bs, o, b, h => by
    cases h with
    | head => exact o.1
    | tail _ k => exact os_vl bs o.2.2.2 b k

theorem pr_vl (P : MP) : ∀ bs : List MP, (∀ b, b ∈ bs → MPIdent.VarsLt 4 b) → MPIdent.VarsLt 4 (pr P bs)
  | [], _ => fun _ h => nomatch h
  | b :: bs, h => MPIdent.vl_app (vs _ b (h b (List.Mem.head _))) (pr_vl P bs (fun c hc => h c (List.Mem.tail _ hc)))

theorem pr_z (P c : MP) (hc : MPIdent.VarsLt 4 c) : ∀ bs : List MP, (∀ b, b ∈ bs → MPIdent.VarsLt 4 b) → (∀ b, b ∈ bs → ip b c = ratR.zero) → ip (pr P bs) c = ratR.zero
  | [], _, _ => rfl
  | b :: bs, v, h => by
    show ip (mpAdd (mpScale (cf b P) [] b) (pr P bs)) c = _
    rw [ip_l _ _ _ _ (v b (List.Mem.head _)) (pr_vl P bs (fun c hc => v c (List.Mem.tail _ hc))) hc, h b (List.Mem.head _),
      pr_z P c hc bs (fun c hc => v c (List.Mem.tail _ hc)) (fun c hc => h c (List.Mem.tail _ hc))]
    lib_ring

theorem cf_mul (b P : MP) (h : Pos ratR ratO (ip b b)) : ratR.mul (cf b P) (ip b b) = ip P b := by
  have i : ratR.mul (ip b b) (invQ (ip b b)) = ratR.one := mul_invQ _ h.2
  unfold cf
  refine Eq.trans (b := ratR.mul (ip P b) (ratR.mul (ip b b) (invQ (ip b b)))) (by lib_ring) ?_
  rw [i]
  lib_ring

/-- the part along the list has the same products with it -/
theorem pr_ip (P : MP) : ∀ bs : List MP, OS bs → ∀ c, c ∈ bs → ip (pr P bs) c = ip P c
  | [], _, _, h => nomatch h
  | b :: bs, o, c, h => by
    have v := os_vl bs o.2.2.2
    show ip (mpAdd (mpScale (cf b P) [] b) (pr P bs)) c = _
    cases h with
    | head =>
      rw [ip_l _ _ _ _ o.1 (pr_vl P bs v) o.1, pr_z P b o.1 bs v o.2.2.1, cf_mul b P o.2.1]
      lib_ring
    | tail _ k =>
      rw [ip_l _ _ _ _ o.1 (pr_vl P bs v) (v c k), ip_s b c o.1 (v c k), o.2.2.1 c k, pr_ip P bs o.2.2.2 c k]
      lib_ring

theorem sq_z (r : MP) (hr : MPIdent.VarsLt 4 r) (h : ip r r = ratR.zero) (ρ : Nat → Q) (hρ : n4 ρ = ratR.one) : evP ρ r = ratR.zero := by
  have t := strict (mpMul r r) (MPIdent.vl_mul hr hr) (fun ρ _ => by
    rw [evP_mul]
    exact sq0 _) h ρ hρ
  rw [evP_mul] at t
  exact FarkasQ.mul_z _ t

/-- one more polynomial -/
theorem gs1 (bs : List MP) (o : OS bs) (m : MP) (hm : MPIdent.VarsLt 4 m) :
    ∃ bs', OS bs' ∧ Sp bs' m ∧ ∀ P, MPIdent.VarsLt 4 P → Sp bs P → Sp bs' P := by
  have v := os_vl bs o
  have vp := pr_vl m bs v
  have hr : MPIdent.VarsLt 4 (mpAdd (mpScale (ratR.neg ratR.one) [] (pr m bs)) m) := MPIdent.vl_app (vs _ _ vp) hm
  have er : ∀ ρ, evP ρ (mpAdd (mpScale (ratR.neg ratR.one) [] (pr m bs)) m) = ratR.add (evP ρ m) (ratR.neg (evP ρ (pr m bs))) := fun ρ => by
    rw [evP_add, ev_s]
    show ratR.add (ratR.mul (ratR.neg ratR.one) (evP ρ (pr m bs))) (evP ρ m) = _
    lib_ring
  have oc : ∀ c, c ∈ bs → ip (mpAdd (mpScale (ratR.neg ratR.one) [] (pr m bs)) m) c = ratR.zero := fun c hc => by
    rw [ip_l _ _ _ _ vp hm (v c hc), pr_ip m bs o c hc]
    lib_ring
  generalize mpAdd (mpScale (ratR.neg ratR.one) [] (pr m bs)) m = r at hr er oc
  cases LibSqrtLip.decQ (ip r r) ratR.zero with
  | isTrue e =>
    refine ⟨bs, o, fun ρ hρ => ?_, fun _ _ h => h⟩
    have z := sq_z r hr e ρ hρ
    rw [er] at z
    refine Eq.trans (b := ratR.add (ratR.add (evP ρ m) (ratR.neg (evP ρ (pr m bs)))) (evP ρ (pr m bs))) (by lib_ring) ?_
    rw [z]
    lib_ring
  | isFalse e =>
    have pg : Pos ratR ratO (ip r r) := ⟨ip_nn r hr, e⟩
    have oc' : ∀ c, c ∈ bs → ip c r = ratR.zero := fun c hc => (ip_s c r (v c hc) hr).trans (oc c hc)
    refine ⟨r :: bs, ⟨hr, pg, oc', o⟩, fun ρ _ => ?_, fun P hP h ρ hρ => ?_⟩
    · -- the coefficient of r is 1
      have c1 : cf r m = ratR.one := by
        have a : ip m r = ip (mpAdd (mpScale ratR.one [] r) (pr m bs)) r := ip_e _ _ _ hm (MPIdent.vl_app (vs _ _ hr) vp) hr (fun ρ _ => by
          rw [evP_add, ev_s, er]
          show evP ρ m = ratR.add (ratR.mul ratR.one (ratR.add (evP ρ m) (ratR.neg (evP ρ (pr m bs))))) (evP ρ (pr m bs))
          lib_ring)
        rw [ip_l _ _ _ _ hr vp hr, pr_z m r hr bs v oc'] at a
        unfold cf
        rw [a]
        refine Eq.trans (b := ratR.mul (ip r r) (invQ (ip r r))) (by lib_ring) ?_
        exact mul_invQ _ e
      show evP ρ m = evP ρ (mpAdd (mpScale (cf r m) [] r) (pr m bs))
      rw [evP_add, ev_s, c1, er]
      show evP ρ m = ratR.add (ratR.mul ratR.one (ratR.add (evP ρ m) (ratR.neg (evP ρ (pr m bs))))) (evP ρ (pr m bs))
      lib_ring
    · have c0 : cf r P = ratR.zero := by
        have a : ip P r = ip (pr P bs) r := ip_e _ _ _ hP (pr_vl P bs v) hr h
        rw [pr_z P r hr bs v oc'] at a
        unfold cf
        rw [a]
        lib_ring
      show evP ρ P = evP ρ (mpAdd (mpScale (cf r P) [] r) (pr P bs))
      rw [evP_add, ev_s, c0, ← h ρ hρ]
      show evP ρ P = ratR.add (ratR.mul ratR.zero (evP ρ r)) (evP ρ P)
      lib_ring

/-- **orthogonalisation** -/
theorem gs : ∀ ms : List MP, (∀ m, m ∈ ms → MPIdent.VarsLt 4 m) → ∃ bs, OS bs ∧ ∀ m, m ∈ ms → Sp bs m
  | [], _ => ⟨[], trivial, fun _ h => nomatch h⟩
  | m :: ms, h => by
    obtain ⟨bs, o, s⟩ := gs ms (fun p hp => h p (List.Mem.tail _ hp))
    obtain ⟨bs', o', s1, s2⟩ := gs1 bs o m (h m (List.Mem.head _))
    exact ⟨bs', o', fun p hp => by
      cases hp with
      | head => exact s1
      | tail _ k => exact s2 p (h p (List.Mem.tail _ k)) (s p k)⟩

/-- the span is closed under sums -/
theorem sp_add (k : Q) (P R : MP) (hP : MPIdent.VarsLt 4 P) (hR : MPIdent.VarsLt 4 R) (bs : List MP) (v : ∀ b, b ∈ bs → MPIdent.VarsLt 4 b) (h : Sp bs P) (h' : Sp bs R) :
    Sp bs (mpAdd (mpScale k [] P) R) := fun ρ hρ => by
  have g : ∀ bs : List MP, (∀ b, b ∈ bs → MPIdent.VarsLt 4 b) → evP ρ (pr (mpAdd (mpScale k [] P) R) bs) = ratR.add (ratR.mul k (evP ρ (pr P bs))) (evP ρ (pr R bs)) := by
    intro bs
    induction bs with
    | nil =>
      intro _
      show ratR.zero = ratR.add (ratR.mul k ratR.zero) ratR.zero
      lib_ring
    | cons b bs ih =>
      intro v
      show evP ρ (mpAdd (mpScale (cf b (mpAdd (mpScale k [] P) R)) [] b) (pr (mpAdd (mpScale k [] P) R) bs)) =
        ratR.add (ratR.mul k (evP ρ (mpAdd (mpScale (cf b P) [] b) (pr P bs)))) (evP ρ (mpAdd (mpScale (cf b R) [] b) (pr R bs)))
      rw [evP_add, evP_add, evP_add, ev_s, ev_s, ev_s, ih (fun c hc => v c (List.Mem.tail _ hc))]
      unfold cf
      rw [ip_l _ _ _ _ hP hR (v b (List.Mem.head _))]
      generalize evP ρ (pr P bs) = x
      generalize evP ρ (pr R bs) = y
      show ratR.add (ratR.mul (ratR.mul (ratR.add (ratR.mul k (ip P b)) (ip R b)) (invQ (ip b b))) (evP ρ b)) (ratR.add (ratR.mul k x) y) =
        ratR.add (ratR.mul k (ratR.add (ratR.mul (ratR.mul (ip P b) (invQ (ip b b))) (evP ρ b)) x)) (ratR.add (ratR.mul (ratR.mul (ip R b) (invQ (ip b b))) (evP ρ b)) y)
      lib_ring
  rw [g bs v, evP_add, ev_s, h ρ hρ, h' ρ hρ]
  rfl

/-! ## bounds by the mean square -/

/-- **one coefficient** -/
theorem bessel (b P : MP) (hb : MPIdent.VarsLt 4 b) (hP : MPIdent.VarsLt 4 P) (g : Pos ratR ratO (ip b b)) : ratO.le (ratR.mul (ratR.mul (cf b P) (cf b P)) (ip b b)) (ip P P) := by
  have hr : MPIdent.VarsLt 4 (mpAdd (mpScale (ratR.neg (cf b P)) [] b) P) := MPIdent.vl_app (vs _ _ hb) hP
  have t := ip_nn _ hr
  rw [ip_l _ _ _ _ hb hP hr, ip_s b _ hb hr, ip_s P _ hP hr, ip_l _ _ _ _ hb hP hb, ip_l _ _ _ _ hb hP hP, ip_s b P hb hP] at t
  have e := cf_mul b P g
  generalize cf b P = k at t e ⊢
  rw [← e] at t
  exact UVRec.of_cert ratR ratO _ _ _ t (by
    generalize ip b b = x
    lib_ring)

theorem cf_ab (b P : MP) (hb : MPIdent.VarsLt 4 b) (hP : MPIdent.VarsLt 4 P) (g : Pos ratR ratO (ip b b)) (s : Q) (hs : ratO.le ratR.zero s) (h : ratO.le (ip P P) (ratR.mul s s)) :
    ab ratR ratO (cf b P) (ratR.mul s (ratR.add ratR.one (invQ (ip b b)))) := by
  have b1 := UVRec.to_sub ratR ratO _ _ (ratO.le_trans _ _ _ (bessel b P hb hP g) h)
  have i : ratR.mul (ip b b) (invQ (ip b b)) = ratR.one := mul_invQ _ g.2
  have pi := inv_pos _ g
  generalize invQ (ip b b) = j at i pi ⊢
  have c1 := ratO.mul_nonneg _ _ pi.1 b1
  have c2 := ratO.mul_nonneg _ _ (sq0 s) (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ one_nn pi.1) (sq0 j))
  refine sq_ab _ _ (ratO.mul_nonneg _ _ hs (UVRec.nn_add ratR ratO _ _ one_nn pi.1)) (UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ c1 c2) ?_)
  generalize cf b P = k
  generalize ip b b = x at i ⊢
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul s (ratR.add ratR.one j)) (ratR.mul s (ratR.add ratR.one j))) (ratR.neg (ratR.mul (ratR.mul k k) (ratR.mul x j)))) ?_ (by lib_ring)
  rw [i]
  lib_ring

/-- **bounds by the mean square** -/
theorem bound : ∀ bs : List MP, OS bs → ∃ B, ratO.le ratR.zero B ∧ ∀ (P : MP) (s : Q), MPIdent.VarsLt 4 P → ratO.le ratR.zero s → ratO.le (ip P P) (ratR.mul s s) →
    (∀ y, (∀ v, ab ratR ratO (y v) ratR.one) → ab ratR ratO (evP y (pr P bs)) (ratR.mul B s)) ∧
    ∀ y z h, (∀ v, ab ratR ratO (y v) ratR.one) → (∀ v, ab ratR ratO (z v) ratR.one) → Nr y z h →
      ab ratR ratO (ratR.add (evP z (pr P bs)) (ratR.neg (evP y (pr P bs)))) (ratR.mul (ratR.mul B s) h)
  | [], _ => ⟨ratR.zero, ratO.le_refl _, fun P s _ _ _ => ⟨fun y _ => by
      show ab ratR ratO ratR.zero _
      rw [show ratR.mul ratR.zero s = ratR.zero by lib_ring]
      exact TrunProd.ab_self _ (ratO.le_refl _), fun y z h _ _ _ => by
      show ab ratR ratO (ratR.add ratR.zero (ratR.neg ratR.zero)) _
      rw [show ratR.add ratR.zero (ratR.neg ratR.zero) = ratR.zero by lib_ring, show ratR.mul (ratR.mul ratR.zero s) h = ratR.zero by lib_ring]
      exact TrunProd.ab_self _ (ratO.le_refl _)⟩⟩
  | b :: bs, o => by
    obtain ⟨B, hB, k⟩ := bound bs o.2.2.2
    obtain ⟨C, hC, bc⟩ := poly_bd b
    obtain ⟨L, hL, bl⟩ := poly_lip b
    have pj := (inv_pos _ o.2.1).1
    have p1 := UVRec.nn_add ratR ratO _ _ one_nn pj
    have q1 := ratO.mul_nonneg _ _ p1 hC
    have q2 := ratO.mul_nonneg _ _ p1 hL
    refine ⟨ratR.add (ratR.add (ratR.mul (ratR.add ratR.one (invQ (ip b b))) C) (ratR.mul (ratR.add ratR.one (invQ (ip b b))) L)) B,
      UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ q1 q2) hB, fun P s hP hs h => ?_⟩
    obtain ⟨k1, k2⟩ := k P s hP hs h
    have c := cf_ab b P o.1 hP o.2.1 s hs h
    have ev : ∀ y, evP y (pr P (b :: bs)) = ratR.add (ratR.mul (cf b P) (evP y b)) (evP y (pr P bs)) := fun y => by
      show evP y (mpAdd (mpScale (cf b P) [] b) (pr P bs)) = _
      rw [evP_add, ev_s]
      rfl
    generalize ratR.add ratR.one (invQ (ip b b)) = j at q1 q2 c ⊢
    refine ⟨fun y hy => ?_, fun y z h' hy hz n => ?_⟩
    · rw [ev]
      refine ab_le ratR ratO _ _ _ (ab_add ratR ratO _ _ _ _ (TrunProd.ab_mul2 _ _ _ _ c (bc y hy)) (k1 y hy)) (UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ q2 hs) (by lib_ring))
    · rw [ev, ev, show ratR.add (ratR.add (ratR.mul (cf b P) (evP z b)) (evP z (pr P bs))) (ratR.neg (ratR.add (ratR.mul (cf b P) (evP y b)) (evP y (pr P bs)))) =
        ratR.add (ratR.mul (cf b P) (ratR.add (evP z b) (ratR.neg (evP y b)))) (ratR.add (evP z (pr P bs)) (ratR.neg (evP y (pr P bs)))) by lib_ring]
      have h0 := ab_nn ratR ratO _ _ (n 0)
      refine ab_le ratR ratO _ _ _ (ab_add ratR ratO _ _ _ _ (TrunProd.ab_mul2 _ _ _ _ c (bl y z h' hy hz n)) (k2 y z h' hy hz n))
        (UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ q1 hs) h0) (by lib_ring))

end SphGram

#print axioms SphGram.ip_l
#print axioms SphGram.ip_s
#print axioms SphGram.pr_z
#print axioms SphGram.pr_ip
#print axioms SphGram.sq_z
#print axioms SphGram.gs1
#print axioms SphGram.gs
#print axioms SphGram.sp_add
#print axioms SphGram.bessel
#print axioms SphGram.cf_ab
#print axioms SphGram.bound
