/-
  lang/SimpleSplitLin — splitting fields over ℚ are simple extensions whose generator is a ℚ-linear combination of
  the roots (LGL P2d-0, T4, Tr23f-2, normality route (d), step d-1). For f ∈ ℚ[x] monic of degree n + 1 and
  separable there are an irreducible monic H = k ++ [1] over ℚ, roots as and rational coefficients cs in
  F = ℚ[w]/(H) with
      f^ι = ∏_{a ∈ as} (x − a)     and     θ = Σ_i ι(c_i) a_i                                (simple_split_lin)
  (θ the class of w). The induction is that of lang/SimpleSplit, with the invariant γ = Σ φ(c_i) r_i over the roots
  already adjoined, kept by lang/PrimQLin (γ′ = r + φ(c) γ); at the end σ_γ is injective (a map out of a field).
    lc, lc_map, lc_app, lc_scal, map_comm, simple_step_lin, simple_split_lin
  Lean 4 core plus lang/SimpleSplit and lang/PrimQLin; proofs by hand (lib_ring), no axioms.
-/
import lang.SimpleSplit
import lang.PrimQLin

namespace SimpleSplitLin

open DetChain
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open HenselDeg (ext_of_mk)
open ResEuclid (FieldT)
open LibRat (Q ratR)
open RatFieldT (ratFT)
open MonicD (MonicD)
open DerProd (Sep)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open SplitField (prodLin Splits)
open SplitRing (compH)
open QuotMap (polMapH)
open QuotEval (sigH)
open SimpleSplit (app_assoc' app_nil' map_app' mem_map_rev img_list pm_mk pm_prodLin split_map pm_inj img_sig)

section
variable {T : Type} (L : CRing T)

/-- the linear combination Σ c_i x_i (paired up to the shorter list). -/
def lc : List T → List T → T
  | [], _ => L.zero
  | _ :: _, [] => L.zero
  | c :: cs, x :: xs => L.add (L.mul c x) (lc cs xs)

theorem lc_app (c x : T) : ∀ cs xs : List T, cs.length = xs.length →
    lc L (cs ++ [c]) (xs ++ [x]) = L.add (lc L cs xs) (L.mul c x)
  | [], [], _ => by
    show L.add (L.mul c x) L.zero = L.add L.zero (L.mul c x)
    lib_ring
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | d :: cs, y :: xs, h => by
    show L.add (L.mul d y) (lc L (cs ++ [c]) (xs ++ [x])) = L.add (L.add (L.mul d y) (lc L cs xs)) (L.mul c x)
    rw [lc_app c x cs xs (Nat.succ.inj h)]
    lib_ring

theorem lc_scal (a : T) : ∀ cs xs : List T, lc L (cs.map (L.mul a)) xs = L.mul a (lc L cs xs)
  | [], _ => by
    show L.zero = L.mul a L.zero
    lib_ring
  | _ :: _, [] => by
    show L.zero = L.mul a L.zero
    lib_ring
  | c :: cs, x :: xs => by
    show L.add (L.mul (L.mul a c) x) (lc L (cs.map (L.mul a)) xs) = L.mul a (L.add (L.mul c x) (lc L cs xs))
    rw [lc_scal a cs xs]
    lib_ring

theorem lc_map {U : Type} (L' : CRing U) (ψ : RHom L L') : ∀ cs xs : List T,
    ψ.f (lc L cs xs) = lc L' (cs.map ψ.f) (xs.map ψ.f)
  | [], _ => ψ.zero
  | _ :: _, [] => ψ.zero
  | c :: cs, x :: xs => by
    show ψ.f (L.add (L.mul c x) (lc L cs xs)) = L'.add (L'.mul (ψ.f c) (ψ.f x)) (lc L' (cs.map ψ.f) (xs.map ψ.f))
    rw [ψ.add, ψ.mul, lc_map L' ψ cs xs]

end

theorem map_comm {X Y : Type} (f : X → X) (g : X → Y) (f' : Y → Y) (h : ∀ q, g (f q) = f' (g q)) :
    ∀ l : List X, (l.map f).map g = (l.map g).map f'
  | [] => rfl
  | q :: l => by
    show g (f q) :: (l.map f).map g = f' (g q) :: (l.map g).map f'
    rw [h q, map_comm f g f' h l]

theorem len_map' {X Y : Type} (g : X → Y) : ∀ l : List X, (l.map g).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map' g l)

theorem len_app1 {X : Type} (x : X) : ∀ l : List X, (l ++ [x]).length = l.length + 1
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_app1 x l)

/-- **the induction with the linear-combination invariant.** -/
theorem simple_step_lin (f : List Q) (nf : Nat) (hf : MonicD ratR f nf) : ∀ (m : Nat) (T : Type) (L : CRing T)
    (FL : FieldT L) (φ : RHom ratR L), GoodField.Good L FL →
    ∀ (done todo : List T), todo.length = m → mk L FL.Z (f.map φ.f) = prodLin L FL.Z (done ++ todo) →
    ∀ (k0 : Q) (ks : List Q), LibIrrDomain.Irr (polRing ratR ratFT.Z) (mk ratR ratFT.Z ((k0 :: ks) ++ [ratR.one])) →
    ∀ (γ : T) (hγ : ev L (((k0 :: ks) ++ [ratR.one]).map φ.f) γ = L.zero),
    (∀ r, r ∈ done → Exists fun a => (sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ).f a = r) →
    ∀ cs : List Q, cs.length = done.length → γ = lc L (cs.map φ.f) done →
    Exists fun k0' : Q => Exists fun ks' : List Q =>
      LibIrrDomain.Irr (polRing ratR ratFT.Z) (mk ratR ratFT.Z ((k0' :: ks') ++ [ratR.one])) ∧
      Exists fun as : List (QT ratR ratFT.Z (k0' :: ks')) => Exists fun cs' : List Q =>
        mk (qRing ratR ratFT.Z (k0' :: ks')) (QuotZT.qTestZ ratR ratFT.Z (k0' :: ks'))
            (f.map (iota ratR ratFT.Z (k0' :: ks')).f)
          = prodLin (qRing ratR ratFT.Z (k0' :: ks')) (QuotZT.qTestZ ratR ratFT.Z (k0' :: ks')) as ∧
        theta ratR ratFT.Z (k0' :: ks')
          = lc (qRing ratR ratFT.Z (k0' :: ks')) (cs'.map (iota ratR ratFT.Z (k0' :: ks')).f) as
  | 0, T, L, FL, φ, hG, done, todo, hlen, hsplit, k0, ks, hI, γ, hγ, hdone, cs, _, hcs => by
    cases todo with
    | cons _ _ => exact Nat.noConfusion hlen
    | nil =>
      rw [app_nil'] at hsplit
      obtain ⟨l', hl'⟩ := img_list _ done hdone
      refine ⟨k0, ks, hI, l', cs, ?_, ?_⟩
      · apply pm_inj (qRing ratR ratFT.Z (k0 :: ks)) L FL.Z (sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ)
          (QuotField.quotField ratR ratFT (k0 :: ks) (SepIrr.irr_res ratR ratFT (k0 :: ks) hI)) hG.2.1
        show (polMapH (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) L FL.Z
            (sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ)).f
            (mk (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) (f.map (iota ratR ratFT.Z (k0 :: ks)).f))
          = (polMapH (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) L FL.Z
            (sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ)).f (prodLin (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) l')
        rw [pm_mk, PrimQ.map_iota_sig L φ (k0 :: ks) γ hγ f, hsplit, hl', pm_prodLin]
      · apply QuotHom.inj_of_field (qRing ratR ratFT.Z (k0 :: ks))
          (QuotField.quotField ratR ratFT (k0 :: ks) (SepIrr.irr_res ratR ratFT (k0 :: ks) hI)) L hG.2.1
          (sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ)
        have eθ : (sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ).f (theta ratR ratFT.Z (k0 :: ks)) = γ :=
          QuotEval.sig_theta ratR ratFT.Z L φ (k0 :: ks) γ hγ
        rw [eθ, lc_map, PrimQ.map_iota_sig L φ (k0 :: ks) γ hγ cs,
          ← hl']
        exact hcs
  | m + 1, T, L, FL, φ, hG, done, todo, hlen, hsplit, k0, ks, hI, γ, hγ, hdone, cs, hcl, hcs => by
    cases todo with
    | nil => exact Nat.noConfusion hlen
    | cons r todo' =>
      have hlen' : todo'.length = m := Nat.succ.inj hlen
      have hGm : MonicD ratR ((k0 :: ks) ++ [ratR.one]) (ks.length + 1) :=
        ⟨NormCoprime.coef_app_len ratR ratR.one (k0 :: ks), NormCoprime.coef_app_gt ratR ratR.one (k0 :: ks)⟩
      obtain ⟨aH, cH, hBH⟩ := GoodField.sep_D ratR ratFT RatGood.char0_Q k0 ks hI
      obtain ⟨T', L', FL', ψ, hG', bs, hbs⟩ := SplitField.split_field (ks.length + 1) T L FL hG
        (((k0 :: ks) ++ [ratR.one]).map φ.f) (CompMonic.map_monic ratR L φ _ _ hGm)
        (DerProd.sep_map ratR L φ _ ⟨aH, cH, hBH⟩)
      have hgs : mk L' FL'.Z (((k0 :: ks) ++ [ratR.one]).map (compH ψ φ).f) = prodLin L' FL'.Z bs :=
        (congrArg (mk L' FL'.Z) (SplitField.map_map' φ.f ψ.f _)).symm.trans hbs
      have hfs := split_map ratR L FL.Z φ L' FL'.Z ψ f _ hsplit
      rw [map_app'] at hfs
      have hα : ev L' (f.map (compH ψ φ).f) (ψ.f r) = L'.zero := by
        rw [← ProdRoot.ev_id L' FL' (ψ.f r) (f.map (compH ψ φ).f), hfs]
        exact ProdRoot.mem_root L' FL' _ (ψ.f r) (PrimQ.mem_appR _ _ _ (List.Mem.head _))
      have hβ : ev L' (((k0 :: ks) ++ [ratR.one]).map (compH ψ φ).f) (ψ.f γ) = L'.zero := by
        rw [show ((k0 :: ks) ++ [ratR.one]).map (compH ψ φ).f = (((k0 :: ks) ++ [ratR.one]).map φ.f).map ψ.f from
          (SplitField.map_map' φ.f ψ.f _).symm, KronUniq.ev_map L L' ψ.f ψ.add ψ.mul ψ.zero, hγ, ψ.zero]
      obtain ⟨k0', ks', hI', γ', hγ', ⟨c, hc⟩, ⟨ar, har⟩, ⟨bγ, hbγ⟩⟩ := PrimQLin.prim_QL L' FL' (compH ψ φ) hG'.2.1
        hG'.1 f nf hf _ hfs k0 ks ⟨aH, cH, hBH⟩ bs hgs (ψ.f r) (ψ.f γ) hα hβ
      have hcl' : ((cs.map (ratR.mul c)) ++ [ratR.one]).length = (done.map ψ.f ++ [ψ.f r]).length := by
        rw [len_app1, len_app1, len_map', len_map', hcl]
      refine simple_step_lin f nf hf m T' L' FL' (compH ψ φ) hG' (done.map ψ.f ++ [ψ.f r]) (todo'.map ψ.f)
        ((KronUniq.len_map ψ.f todo').trans hlen') ?_ k0' ks' hI' γ' hγ' ?_ ((cs.map (ratR.mul c)) ++ [ratR.one])
        hcl' ?_
      · rw [app_assoc']
        exact hfs
      · intro x hx
        cases PrimQ.mem_app_or x [ψ.f r] (done.map ψ.f) hx with
        | inl h1 =>
          obtain ⟨y, hy, hyx⟩ := mem_map_rev ψ.f x done h1
          obtain ⟨a, ha⟩ := hdone y hy
          obtain ⟨a', ha'⟩ := img_sig L φ (k0 :: ks) γ hγ L' ψ (k0' :: ks') γ' hγ' bγ hbγ a
          exact ⟨a', ha'.trans ((congrArg ψ.f ha).trans hyx)⟩
        | inr h2 =>
          cases h2 with
          | head => exact ⟨ar, har⟩
          | tail _ h3 => exact (IrrProd.nil_false x h3).elim
      · have hmc : (cs.map (ratR.mul c)).map (compH ψ φ).f = (cs.map (compH ψ φ).f).map (L'.mul ((compH ψ φ).f c)) :=
          map_comm (ratR.mul c) (compH ψ φ).f (L'.mul ((compH ψ φ).f c)) (fun q => (compH ψ φ).mul c q) cs
        have hψγ : ψ.f γ = lc L' (cs.map (compH ψ φ).f) (done.map ψ.f) := by
          rw [hcs, lc_map L L' ψ]
          exact congrArg (fun l => lc L' l (done.map ψ.f)) (SplitField.map_map' φ.f ψ.f cs)
        have hlc := lc_app L' L'.one (ψ.f r) ((cs.map (compH ψ φ).f).map (L'.mul ((compH ψ φ).f c))) (done.map ψ.f)
          (by rw [len_map', len_map', len_map', hcl])
        rw [map_app', hmc, show [ratR.one].map (compH ψ φ).f = [L'.one] from congrArg (fun z => [z]) (compH ψ φ).one,
          hlc, lc_scal, ← hψγ, hc]
        lib_ring

/-- **splitting fields over ℚ are simple extensions ℚ[w]/(H) with w a ℚ-linear combination of the roots.** -/
theorem simple_split_lin (f : List Q) (n : Nat) (hf : MonicD ratR f (n + 1)) (hsep : Sep ratR f) :
    Exists fun k0 : Q => Exists fun ks : List Q =>
      LibIrrDomain.Irr (polRing ratR ratFT.Z) (mk ratR ratFT.Z ((k0 :: ks) ++ [ratR.one])) ∧
      Exists fun as : List (QT ratR ratFT.Z (k0 :: ks)) => Exists fun cs : List Q =>
        mk (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks))
            (f.map (iota ratR ratFT.Z (k0 :: ks)).f)
          = prodLin (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) as ∧
        theta ratR ratFT.Z (k0 :: ks) = lc (qRing ratR ratFT.Z (k0 :: ks)) (cs.map (iota ratR ratFT.Z (k0 :: ks)).f) as := by
  obtain ⟨T, L, FL, φ, hG, rs, hrs⟩ := SplitField.split_field (n + 1) Q ratR ratFT RatGood.good_Q f hf hsep
  cases rs with
  | nil =>
    exfalso
    have e := ext_of_mk L FL.Z (f.map φ.f) [L.one] hrs (n + 1)
    rw [FactorRoot.coef_mapH ratR L φ f (n + 1), hf.1, φ.one] at e
    exact hG.2.1 e
  | cons r rest =>
    have hr : ev L (f.map φ.f) r = L.zero := by
      rw [← ProdRoot.ev_id L FL r (f.map φ.f), hrs]
      exact ProdRoot.mem_root L FL (r :: rest) r (List.Mem.head _)
    obtain ⟨H, e, hH, hirr, hHr⟩ := QFac.irr_root_Q L φ hG.2.1 hG.1 f (n + 1) hf r hr
    have hGD : mk ratR ratFT.Z ((coef ratR H.1 0 :: MonicD.firstN ratR H.1.tail e) ++ [ratR.one]) = H :=
      (mk_eq ratR ratFT.Z _ _ (ext_symm ratR _ _ (MonicD.monic_split ratR (e + 1) H.1 hH))).trans
        (mk_val ratR ratFT.Z H)
    generalize coef ratR H.1 0 = k0 at hGD
    generalize MonicD.firstN ratR H.1.tail e = ks at hGD
    have hI : LibIrrDomain.Irr (polRing ratR ratFT.Z) (mk ratR ratFT.Z ((k0 :: ks) ++ [ratR.one])) := by
      rw [hGD]
      exact hirr
    have hγ : ev L (((k0 :: ks) ++ [ratR.one]).map φ.f) r = L.zero := by
      have e2 := FactorRoot.EV_mk ratR L φ ratFT.Z r ((k0 :: ks) ++ [ratR.one])
      rw [hGD] at e2
      exact e2.symm.trans hHr
    refine simple_step_lin f (n + 1) hf rest.length T L FL φ hG [r] rest rfl hrs k0 ks hI r hγ ?_ [ratR.one] rfl ?_
    · intro x hx
      cases hx with
      | head => exact ⟨theta ratR ratFT.Z (k0 :: ks), QuotEval.sig_theta ratR ratFT.Z L φ (k0 :: ks) _ hγ⟩
      | tail _ h3 => exact (IrrProd.nil_false x h3).elim
    · show r = L.add (L.mul (φ.f ratR.one) r) L.zero
      rw [φ.one]
      lib_ring

end SimpleSplitLin

#print axioms SimpleSplitLin.lc
#print axioms SimpleSplitLin.lc_app
#print axioms SimpleSplitLin.lc_scal
#print axioms SimpleSplitLin.lc_map
#print axioms SimpleSplitLin.map_comm
#print axioms SimpleSplitLin.len_map'
#print axioms SimpleSplitLin.len_app1
#print axioms SimpleSplitLin.simple_step_lin
#print axioms SimpleSplitLin.simple_split_lin
