/-
  ym/CubSph — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 30b): for every degree D the Haar integral of SU(2) on
  polynomials of degree at most D is a finite sum over rational unit quaternions with rational weights ≥ 0.
    near2     for S > 0 a rational s > 0 with S ≤ s² ≤ 4 S
    key       for a finite net, a polynomial of the span which is ≥ 0 on the net has moment ≥ 0: it is ≥ −e on the sphere with e small
              against its mean square, and ∫ (K s − P)(P + e) ≥ 0
    cub       **CubLink.CubEx D for every D**, by the lemma of Farkas (ym/FarkasQ) on the net
  Lean 4 core only, no axioms.
-/
import ym.SphGram

namespace CubSph

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.HaarScale SphPos HomPos RadMom LeftInv SphNet SphStrict SphGram
open YMChain (Pos)
open BoxModes (li)
open GaussSum (sm)

/-- a rational number close to a square root -/
theorem near2 (S : Q) (hS : Pos ratR ratO S) : ∃ s, Pos ratR ratO s ∧ ratO.le S (ratR.mul s s) ∧ ratO.le (ratR.mul s s) (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) S) := by
  have f1 : ratO.le ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) := UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ one_nn (UVRec.nn_add ratR ratO _ _ one_nn one_nn)) (by lib_ring)
  obtain ⟨h, hh, h1, h2⟩ := qmin S ratR.one hS one_pos
  obtain ⟨r, hr, r1, r2⟩ := sqrt_near _ h (pos_mul _ _ (HomPos.pos_ge _ f1) hS) hh
  refine ⟨r, hr, ?_, r1⟩
  cases ratO.le_total S (ratR.mul r r) with
  | inl a => exact a
  | inr a =>
    exfalso
    have a' := UVRec.to_sub ratR ratO _ _ a
    have x := UVRec.to_sub ratR ratO _ _ r2
    have pS := pos_mul _ _ hS hS
    -- x + (S − r²) = h r − 3 S
    have x3 := UVRec.nn_add ratR ratO _ _ x a'
    have hS3 := UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hh.1 hr.1) (UVRec.nn_add ratR ratO _ _ hS.1 (UVRec.nn_add ratR ratO _ _ hS.1 hS.1))
    have t1 := ratO.mul_nonneg _ _ x3 hS3
    have t2 := ratO.mul_nonneg _ _ a' (sq0 h)
    have t3 := ratO.mul_nonneg _ _ hS.1 (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ h1) (ratO.mul_nonneg _ _ hh.1 (UVRec.to_sub ratR ratO _ _ h2)))
    have t4 := ratO.mul_nonneg _ _ (UVRec.nn_add ratR ratO _ _ f0 (UVRec.nn_add ratR ratO _ _ one_nn (UVRec.nn_add ratR ratO _ _ one_nn one_nn))) pS.1
    have t := UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ t1 (UVRec.nn_add ratR ratO _ _ t2 t3)) t4
    exact pS.2 (ratO.le_antisymm _ _ (UVRec.of_cert ratR ratO _ _ _ t (by lib_ring)) pS.1)
where
  f0 : ratO.le ratR.zero (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) := UVRec.nn_add ratR ratO _ _ one_nn (UVRec.nn_add ratR ratO _ _ one_nn (UVRec.nn_add ratR ratO _ _ one_nn one_nn))

/-- **≥ 0 on the net ⇒ moment ≥ 0** -/
theorem key (bs : List MP) (o : OS bs) : ∃ l : List (Nat → Q), (∀ σ, σ ∈ l → n4 σ = ratR.one) ∧
    ∀ P, MPIdent.VarsLt 4 P → Sp bs P → (∀ σ, σ ∈ l → ratO.le ratR.zero (evP σ P)) → ratO.le ratR.zero (momP P) := by
  obtain ⟨B, hB, bd⟩ := bound bs o
  have hK1 : ratO.le ratR.one (ratR.add B ratR.one) := UVRec.of_cert ratR ratO _ _ _ hB (by lib_ring)
  have hKB : ratO.le B (ratR.add B ratR.one) := UVRec.of_cert ratR ratO _ _ _ one_nn (by lib_ring)
  generalize ratR.add B ratR.one = K at hK1 hKB
  have pK := HomPos.pos_ge _ hK1
  have K0 := UVRec.to_sub ratR ratO _ _ hK1
  -- 4 K² ≥ 1 + 1
  have K2 : ratO.le ratR.one (ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) (ratR.mul K K)) (ratR.neg ratR.one)) := UVRec.of_cert ratR ratO _ _ _
    (UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ near2.f0 (UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ pK.1 K0) K0)) (UVRec.nn_add ratR ratO _ _ one_nn one_nn)) (by lib_ring)
  have p2 := HomPos.pos_ge _ K2
  have p4 : Pos ratR ratO (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) (ratR.mul K K)) := HomPos.pos_ge _ (UVRec.of_cert ratR ratO _ _ _ p2.1 rfl)
  have ph := inv_pos _ p4
  have ih : ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) (ratR.mul K K)) (invQ (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) (ratR.mul K K))) = ratR.one := mul_invQ _ p4.2
  generalize invQ (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) (ratR.mul K K)) = h at ph ih
  obtain ⟨l, l1, l2⟩ := net h ph
  refine ⟨l, fun σ hσ => (l1 σ hσ).1, fun P hP hs hn => ?_⟩
  cases LibSqrtLip.decQ (ip P P) ratR.zero with
  | isTrue e => exact sph_pos P hP (fun ρ hρ => R2aAbs.leq ratR ratO _ _ (sq_z P hP e ρ hρ).symm)
  | isFalse e =>
    have pS : Pos ratR ratO (ip P P) := ⟨ip_nn P hP, e⟩
    obtain ⟨s, ps, s1, s2⟩ := near2 _ pS
    obtain ⟨b1, b2⟩ := bd P s hP ps.1 s1
    have uu : ∀ ρ, n4 ρ = ratR.one → evP ρ P = evP (up ρ) (pr P bs) := fun ρ hρ => (ev_v4 ρ P hP).trans (hs (up ρ) hρ)
    have Ks := UVRec.to_sub ratR ratO _ _ hKB
    have hi : ∀ ρ, n4 ρ = ratR.one → ratO.le ratR.zero (ratR.add (ratR.mul K s) (ratR.neg (evP ρ P))) := fun ρ hρ => by
      have t := UVRec.to_sub ratR ratO _ _ (b1 (up ρ) (up_le ρ hρ)).1
      rw [← uu ρ hρ] at t
      exact ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ t (ratO.mul_nonneg _ _ Ks ps.1)) (R2aAbs.leq ratR ratO _ _ (by lib_ring))
    have lo : ∀ ρ, n4 ρ = ratR.one → ratO.le ratR.zero (ratR.add (evP ρ P) (ratR.mul (ratR.mul K s) h)) := fun ρ hρ => by
      obtain ⟨σ, hσ, n⟩ := l2 ρ hρ
      obtain ⟨uσ, cσ⟩ := l1 σ hσ
      have t := UVRec.to_sub ratR ratO _ _ (b2 (up ρ) σ h (up_le ρ hρ) cσ n).1
      rw [← uu ρ hρ, ← hs σ uσ] at t
      exact ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ t (hn σ hσ)) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ Ks ps.1) ph.1)) (R2aAbs.leq ratR ratO _ _ (by lib_ring))
    -- ∫ (K s − P)(P + K s h) ≥ 0
    have vc : ∀ c : Q, MPIdent.VarsLt 4 (mpC c) := fun c t ht v hv => by
      cases ht with
      | head => exact nomatch hv
      | tail _ q => exact nomatch q
    have T := sph_pos (mpAdd (mpScale (ratR.add (ratR.mul K s) (ratR.neg (ratR.mul (ratR.mul K s) h))) [] P) (mpAdd (mpScale (ratR.neg ratR.one) [] (mpMul P P)) (mpC (ratR.mul (ratR.mul K s) (ratR.mul (ratR.mul K s) h)))))
      (MPIdent.vl_app (vs _ _ hP) (MPIdent.vl_app (vs _ _ (MPIdent.vl_mul hP hP)) (vc _))) (fun ρ hρ => by
        have t := ratO.mul_nonneg _ _ (hi ρ hρ) (lo ρ hρ)
        rw [evP_add, evP_add, ev_s, ev_s, evP_C, evP_mul]
        generalize evP ρ P = x at t ⊢
        refine ratO.le_trans _ _ _ t (R2aAbs.leq ratR ratO _ _ ?_)
        show _ = ratR.add (ratR.mul (ratR.add (ratR.mul K s) (ratR.neg (ratR.mul (ratR.mul K s) h))) x) (ratR.add (ratR.mul (ratR.neg ratR.one) (ratR.mul x x)) (ratR.mul (ratR.mul K s) (ratR.mul (ratR.mul K s) h)))
        lib_ring)
    have eT : momP (mpAdd (mpScale (ratR.add (ratR.mul K s) (ratR.neg (ratR.mul (ratR.mul K s) h))) [] P) (mpAdd (mpScale (ratR.neg ratR.one) [] (mpMul P P)) (mpC (ratR.mul (ratR.mul K s) (ratR.mul (ratR.mul K s) h))))) =
        ratR.add (ratR.mul (ratR.add (ratR.mul K s) (ratR.neg (ratR.mul (ratR.mul K s) h))) (momP P)) (ratR.add (ratR.mul (ratR.neg ratR.one) (ip P P)) (ratR.mul (ratR.mul K s) (ratR.mul (ratR.mul K s) h))) := by
      refine (HaarLin.momP_app _ _).trans ?_
      rw [show momP (mpAdd (mpScale (ratR.neg ratR.one) [] (mpMul P P)) (mpC (ratR.mul (ratR.mul K s) (ratR.mul (ratR.mul K s) h)))) = _ from HaarLin.momP_app _ _, HaarLin.momP_scale, HaarLin.momP_scale, mom_c]
      rfl
    rw [eT] at T
    -- K² s² h ≤ ∫ P²
    have q := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (sq0 K) ph.1) (UVRec.to_sub ratR ratO _ _ s2)
    have T2 := UVRec.nn_add ratR ratO _ _ T q
    -- the factor K s (1 − h) is positive
    have pc : Pos ratR ratO (ratR.mul (ratR.mul K s) (ratR.mul h (ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) (ratR.mul K K)) (ratR.neg ratR.one)))) := pos_mul _ _ (pos_mul _ _ pK ps) (pos_mul _ _ ph p2)
    have ec : ratR.mul (ratR.mul K s) (ratR.mul h (ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) (ratR.mul K K)) (ratR.neg ratR.one))) = ratR.add (ratR.mul K s) (ratR.neg (ratR.mul (ratR.mul K s) h)) := by
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul K s) (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) (ratR.mul K K)) h)) (ratR.neg (ratR.mul (ratR.mul K s) h))) (by lib_ring) ?_
      rw [ih]
      lib_ring
    rw [ec] at pc
    have T3 : ratO.le ratR.zero (ratR.mul (ratR.add (ratR.mul K s) (ratR.neg (ratR.mul (ratR.mul K s) h))) (momP P)) := by
      refine ratO.le_trans _ _ _ T2 (R2aAbs.leq ratR ratO _ _ ?_)
      generalize momP P = I
      generalize ip P P = S
      refine Eq.trans (b := ratR.add (ratR.add (ratR.mul (ratR.add (ratR.mul K s) (ratR.neg (ratR.mul (ratR.mul K s) h))) I) (ratR.neg S)) (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.one))) (ratR.mul K K)) h) S)) (by lib_ring) ?_
      rw [ih]
      lib_ring
    generalize ratR.add (ratR.mul K s) (ratR.neg (ratR.mul (ratR.mul K s) h)) = c at pc T3
    have i : ratR.mul c (invQ c) = ratR.one := mul_invQ c pc.2
    refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ (inv_pos c pc).1 T3) (R2aAbs.leq ratR ratO _ _ ?_)
    refine Eq.trans (b := ratR.mul (ratR.mul c (invQ c)) (momP P)) (by lib_ring) ?_
    rw [i]
    lib_ring

/-! ## the monomials -/

def mons : Nat → List (List Nat)
  | 0 => [[]]
  | D + 1 => [] :: li (fun m => [0 :: m, 1 :: m, 2 :: m, 3 :: m]) (mons D)

theorem mons_in : ∀ (D : Nat) (m : List Nat), V4 m → m.length ≤ D → m ∈ mons D
  | 0, [], _, _ => List.Mem.head _
  | 0, _ :: _, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, [], _, _ => List.Mem.head _
  | D + 1, v :: m, h, l => by
    have i := mons_in D m (fun w hw => h w (List.Mem.tail _ hw)) (Nat.le_of_succ_le_succ l)
    refine List.Mem.tail _ (in_li _ m _ ?_ _ i)
    rcases GaussQuat.lt4 v (h v (List.Mem.head _)) with e | e | e | e <;> subst e
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
    · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

theorem v4_cons (v : Nat) (hv : v < 4) (m : List Nat) (h : V4 m) : V4 (v :: m) := fun w hw => by
  cases hw with
  | head => exact hv
  | tail _ k => exact h w k

theorem mons_v4 : ∀ (D : Nat) (m : List Nat), m ∈ mons D → V4 m
  | 0, m, h => by
    cases h with
    | head => exact fun _ k => nomatch k
    | tail _ k => exact nomatch k
  | D + 1, m, h => by
    cases h with
    | head => exact fun _ k => nomatch k
    | tail _ k =>
      obtain ⟨n, h1, h2⟩ := CubLink.li_mem _ _ _ k
      have i := mons_v4 D n h1
      cases h2 with
      | head => exact v4_cons 0 (by decide) n i
      | tail _ h2 =>
        cases h2 with
        | head => exact v4_cons 1 (by decide) n i
        | tail _ h2 =>
          cases h2 with
          | head => exact v4_cons 2 (by decide) n i
          | tail _ h2 =>
            cases h2 with
            | head => exact v4_cons 3 (by decide) n i
            | tail _ h2 => exact nomatch h2

/-- the polynomial with the coefficients y -/
def po (y : List Nat → Q) : List (List Nat) → MP
  | [] => []
  | m :: ks => (y m, m) :: po y ks

theorem po_vl (y : List Nat → Q) : ∀ ks : List (List Nat), (∀ m, m ∈ ks → V4 m) → MPIdent.VarsLt 4 (po y ks)
  | [], _ => fun _ h => nomatch h
  | m :: ks, h => fun t ht => by
    cases ht with
    | head => exact h m (List.Mem.head _)
    | tail _ k => exact po_vl y ks (fun n hn => h n (List.Mem.tail _ hn)) t k

theorem po_dg (D : Nat) (y : List Nat → Q) : ∀ ks : List (List Nat), (∀ m, m ∈ ks → m.length ≤ D) → CubLink.DegLe D (po y ks)
  | [], _ => fun _ h => nomatch h
  | m :: ks, h => fun t ht => by
    cases ht with
    | head => exact h m (List.Mem.head _)
    | tail _ k => exact po_dg D y ks (fun n hn => h n (List.Mem.tail _ hn)) t k

theorem po_ev (y : List Nat → Q) (σ : Nat → Q) : ∀ ks, evP σ (po y ks) = FarkasQ.dt ks (evMono σ) y
  | [] => rfl
  | m :: ks => by
    show ratR.add (ratR.mul (y m) (evMono σ m)) (evP σ (po y ks)) = ratR.add (ratR.mul (evMono σ m) (y m)) (FarkasQ.dt ks (evMono σ) y)
    rw [po_ev y σ ks]
    lib_ring

theorem po_mom (y : List Nat → Q) : ∀ ks, momP (po y ks) = FarkasQ.dt ks momMono y
  | [] => rfl
  | m :: ks => by
    show ratR.add (ratR.mul (y m) (momMono m)) (momP (po y ks)) = ratR.add (ratR.mul (momMono m) (y m)) (FarkasQ.dt ks momMono y)
    rw [po_mom y ks]
    lib_ring

theorem sp_nil (bs : List MP) : Sp bs [] := fun ρ _ => by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    show ratR.zero = evP ρ (mpAdd (mpScale (cf b []) [] b) (pr [] bs))
    rw [evP_add, ev_s, ← ih]
    show ratR.zero = ratR.add (ratR.mul (ratR.mul ratR.zero (invQ (ip b b))) (evP ρ b)) ratR.zero
    lib_ring

theorem sp_all (bs : List MP) (v : ∀ b, b ∈ bs → MPIdent.VarsLt 4 b) (D : Nat) (h : ∀ m, m ∈ mons D → Sp bs [(ratR.one, m)]) :
    ∀ P : MP, MPIdent.VarsLt 4 P → CubLink.DegLe D P → Sp bs P
  | [], _, _ => sp_nil bs
  | (c, m) :: r, hP, hD => by
    have vr : MPIdent.VarsLt 4 r := fun t ht => hP t (List.Mem.tail _ ht)
    have hm : V4 m := hP (c, m) (List.Mem.head _)
    have t := sp_add c [(ratR.one, m)] r (fun t ht => by
      cases ht with
      | head => exact hm
      | tail _ k => exact nomatch k) vr bs v (h m (mons_in D m hm (hD (c, m) (List.Mem.head _)))) (sp_all bs v D h r vr (fun t ht => hD t (List.Mem.tail _ ht)))
    have e : mpAdd (mpScale c [] [(ratR.one, m)]) r = (c, m) :: r := by
      show (ratR.mul c ratR.one, m) :: r = _
      rw [show ratR.mul c ratR.one = c by lib_ring]
    rw [e] at t
    exact t

/-! ## the points with their weights -/

/-- the weight is kept in the coordinate 4 -/
def enc (p : (Nat → Q) × Q) : Nat → Q
  | 0 => p.1 0
  | 1 => p.1 1
  | 2 => p.1 2
  | 3 => p.1 3
  | _ + 4 => p.2

theorem enc_mono (p : (Nat → Q) × Q) : ∀ m : List Nat, V4 m → evMono (enc p) m = evMono p.1 m
  | [], _ => rfl
  | v :: m, h => by
    show ratR.mul (enc p v) (evMono (enc p) m) = ratR.mul (p.1 v) (evMono p.1 m)
    rw [enc_mono p m (fun w hw => h w (List.Mem.tail _ hw))]
    rcases GaussQuat.lt4 v (h v (List.Mem.head _)) with e | e | e | e <;> subst e <;> rfl

theorem enc_sm (m : List Nat) (h : V4 m) : ∀ W : List ((Nat → Q) × Q),
    sm ratR (fun ρ => ratR.mul (ρ 4) (evMono ρ m)) (li (fun p => [enc p]) W) = sm ratR (fun p => ratR.mul p.2 (evMono p.1 m)) W
  | [] => rfl
  | p :: W => by
    show ratR.add (ratR.mul p.2 (evMono (enc p) m)) (sm ratR (fun ρ => ratR.mul (ρ 4) (evMono ρ m)) (li (fun p => [enc p]) W)) = ratR.add (ratR.mul p.2 (evMono p.1 m)) (sm ratR (fun p => ratR.mul p.2 (evMono p.1 m)) W)
    rw [enc_mono p m h, enc_sm m h W]

/-- exact on monomials ⇒ exact -/
theorem ex_all (w : (Nat → Q) → Q) (l : List (Nat → Q)) (D : Nat) (h : ∀ m, m ∈ mons D → sm ratR (fun ρ => ratR.mul (w ρ) (evMono ρ m)) l = momMono m) :
    ∀ P : MP, MPIdent.VarsLt 4 P → CubLink.DegLe D P → CubLink.Ex w l P
  | [], _, _ => by
    show sm ratR (fun ρ => ratR.mul (w ρ) ratR.zero) l = ratR.zero
    refine (CubLink.sm_cm _ (fun _ => ratR.add ratR.zero (ratR.mul ratR.zero ratR.zero)) l (fun ρ _ => by
      show ratR.mul (w ρ) ratR.zero = ratR.add ratR.zero (ratR.mul ratR.zero ratR.zero)
      lib_ring)).trans ?_
    induction l with
    | nil => rfl
    | cons a l ih =>
      show ratR.add (ratR.add ratR.zero (ratR.mul ratR.zero ratR.zero)) (sm ratR (fun _ => ratR.add ratR.zero (ratR.mul ratR.zero ratR.zero)) l) = ratR.zero
      have g : ∀ l : List (Nat → Q), sm ratR (fun _ => ratR.add ratR.zero (ratR.mul ratR.zero ratR.zero)) l = ratR.zero := fun l => by
        induction l with
        | nil => rfl
        | cons a l ih =>
          show ratR.add (ratR.add ratR.zero (ratR.mul ratR.zero ratR.zero)) (sm ratR (fun _ => ratR.add ratR.zero (ratR.mul ratR.zero ratR.zero)) l) = ratR.zero
          rw [ih]
          lib_ring
      rw [g l]
      lib_ring
  | (c, m) :: r, hP, hD => by
    have i : sm ratR (fun ρ => ratR.mul (w ρ) (evP ρ r)) l = momP r := ex_all w l D h r (fun t ht => hP t (List.Mem.tail _ ht)) (fun t ht => hD t (List.Mem.tail _ ht))
    have j := h m (mons_in D m (hP (c, m) (List.Mem.head _)) (hD (c, m) (List.Mem.head _)))
    show sm ratR (fun ρ => ratR.mul (w ρ) (ratR.add (ratR.mul c (evMono ρ m)) (evP ρ r))) l = ratR.add (ratR.mul c (momMono m)) (momP r)
    refine (CubLink.sm_cm _ (fun ρ => ratR.add (ratR.mul (w ρ) (evP ρ r)) (ratR.mul c (ratR.mul (w ρ) (evMono ρ m)))) l (fun ρ _ => by
      show ratR.mul (w ρ) (ratR.add (ratR.mul c (evMono ρ m)) (evP ρ r)) = ratR.add (ratR.mul (w ρ) (evP ρ r)) (ratR.mul c (ratR.mul (w ρ) (evMono ρ m)))
      lib_ring)).trans ?_
    rw [FarkasQ.sm_li, i, j]
    lib_ring

/-- **the Haar integral of SU(2) on polynomials of bounded degree is a finite sum with weights ≥ 0** -/
theorem cub (D : Nat) : CubLink.CubEx D := by
  have sv : ∀ m, m ∈ mons D → MPIdent.VarsLt 4 [(ratR.one, m)] := fun m hm t ht => by
    cases ht with
    | head => exact mons_v4 D m hm
    | tail _ k => exact nomatch k
  obtain ⟨bs, o, s⟩ := gs (li (fun m => ([[(ratR.one, m)]] : List MP)) (mons D)) (fun p hp => by
    obtain ⟨m, h1, h2⟩ := CubLink.li_mem _ _ _ hp
    cases h2 with
    | head => exact sv m h1
    | tail _ k => exact nomatch k)
  have spn := sp_all bs (os_vl bs o) D (fun m hm => s _ (in_li (fun m => ([[(ratR.one, m)]] : List MP)) m _ (List.Mem.head _) _ hm))
  obtain ⟨l, l1, l2⟩ := key bs o
  cases FarkasQ.farkas (mons D) l (fun σ => evMono σ) momMono with
  | inr h =>
    obtain ⟨y, h1, h2⟩ := h
    have vp := po_vl y (mons D) (mons_v4 D)
    have dg : CubLink.DegLe D (po y (mons D)) := po_dg D y _ (mons_len D)
    have t := l2 _ vp (spn _ vp dg) (fun σ hσ => by
      rw [po_ev]
      exact h1 σ hσ)
    rw [po_mom] at t
    exact absurd (ratO.le_antisymm _ _ (UVRec.of_cert ratR ratO _ _ _ t (by lib_ring)) h2.1) h2.2
  | inl h =>
    obtain ⟨W, h1, h2⟩ := h
    refine ⟨fun ρ => ρ 4, li (fun p => [enc p]) W, fun ρ hρ => ?_, fun ρ hρ => ?_, ex_all _ _ D (fun m hm => ?_)⟩
    · obtain ⟨p, a, b⟩ := CubLink.li_mem _ _ _ hρ
      cases b with
      | head => exact l1 p.1 (h1 p a).1
      | tail _ k => exact nomatch k
    · obtain ⟨p, a, b⟩ := CubLink.li_mem _ _ _ hρ
      cases b with
      | head => exact (h1 p a).2
      | tail _ k => exact nomatch k
    · exact (enc_sm m (mons_v4 D m hm) W).trans (h2 m hm)
where
  mons_len : ∀ (D : Nat) (m : List Nat), m ∈ mons D → m.length ≤ D
    | 0, m, h => by
      cases h with
      | head => exact Nat.le_refl 0
      | tail _ k => exact nomatch k
    | D + 1, m, h => by
      cases h with
      | head => exact Nat.zero_le _
      | tail _ k =>
        obtain ⟨n, h1, h2⟩ := CubLink.li_mem _ _ _ k
        have i := Nat.succ_le_succ (mons_len D n h1)
        cases h2 with
        | head => exact i
        | tail _ h2 =>
          cases h2 with
          | head => exact i
          | tail _ h2 =>
            cases h2 with
            | head => exact i
            | tail _ h2 =>
              cases h2 with
              | head => exact i
              | tail _ h2 => exact nomatch h2

end CubSph

#print axioms CubSph.near2
#print axioms CubSph.key
#print axioms CubSph.mons_in
#print axioms CubSph.mons_v4
#print axioms CubSph.po_ev
#print axioms CubSph.po_mom
#print axioms CubSph.sp_all
#print axioms CubSph.enc_sm
#print axioms CubSph.ex_all
#print axioms CubSph.cub
