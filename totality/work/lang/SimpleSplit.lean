/-
  lang/SimpleSplit — splitting fields over ℚ are simple extensions (LGL P2d-0, T4, Tr22). For f ∈ ℚ[x] monic of
  degree n + 1 and separable there is an irreducible monic H = k ++ [1] over ℚ such that f splits into linear
  factors over the number field ℚ[w]/(H):
      f^ι = ∏_{a ∈ as} (x − a)   in (ℚ[w]/(H))[x].                                               (simple_split)
  Start from a splitting field L of f (SplitField) and an irreducible factor of f with the root r_1 (QFac); keep
  an invariant (done, todo, H, γ): f^φ = ∏_{done ++ todo}(x − r) and done ⊆ σ_γ(ℚ[w]/(H)). For the next root r,
  split H over a larger good field L′ (SplitField again), apply PrimQ to r and γ, and keep the old roots in the
  new image (img_sig: σ_γ(a) is a polynomial in γ, and γ lies in the new image). At the end every root is σ_γ(a)
  for some a, and σ_γ is injective on coefficients (pm_inj: a map out of a field), so f^ι = ∏(x − a).
    app_assoc', app_nil', map_app', mem_map_rev, img_list, pm_mk, pm_prodLin, split_map, pm_inj, img_sig,
    simple_step, simple_split
  Lean 4 core plus lang/PrimQ and lang/QuotMap; proofs by hand (lib_ring), no axioms.
-/
import lang.PrimQ
import lang.QuotMap

namespace SimpleSplit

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

section lists
variable {X Y : Type}

theorem app_assoc' : ∀ a b c : List X, (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc' a b c)

theorem app_nil' : ∀ a : List X, a ++ [] = a
  | [] => rfl
  | x :: a => congrArg (List.cons x) (app_nil' a)

theorem map_app' (g : X → Y) : ∀ a b : List X, (a ++ b).map g = a.map g ++ b.map g
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons (g x)) (map_app' g a b)

theorem mem_map_rev (g : X → Y) (y : Y) : ∀ l : List X, y ∈ l.map g → Exists fun x => x ∈ l ∧ g x = y
  | [], h => (IrrProd.nil_false y h).elim
  | x :: l, h => by
    have h2 : y ∈ g x :: l.map g := h
    cases h2 with
    | head => exact ⟨x, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨x', hx', e⟩ := mem_map_rev g y l h'
      exact ⟨x', List.Mem.tail x hx', e⟩

/-- a list inside the image of g is the image of a list. -/
theorem img_list (g : X → Y) : ∀ l : List Y, (∀ y, y ∈ l → Exists fun x => g x = y) →
    Exists fun l' : List X => l = l'.map g
  | [], _ => ⟨[], rfl⟩
  | y :: l, h => by
    obtain ⟨x, hx⟩ := h y (List.Mem.head _)
    obtain ⟨l', hl'⟩ := img_list g l (fun y' hy' => h y' (List.Mem.tail y hy'))
    refine ⟨x :: l', ?_⟩
    show y :: l = g x :: l'.map g
    rw [hx, hl']

end lists

section
variable {S T : Type} (K : CRing S) (Z : ZTest K) (L : CRing T) (ZL : ZTest L) (φ : RHom K L)

theorem pm_mk (l : List S) : (polMapH K Z L ZL φ).f (mk K Z l) = mk L ZL (l.map φ.f) :=
  mk_eq L ZL _ _ (FactorRoot.map_ext K L φ _ _ (ext_mk K Z l))

theorem pm_prodLin : ∀ rs : List S, (polMapH K Z L ZL φ).f (prodLin K Z rs) = prodLin L ZL (rs.map φ.f)
  | [] => (polMapH K Z L ZL φ).one
  | r :: rs => by
    show (polMapH K Z L ZL φ).f ((polRing K Z).mul (mk K Z [K.neg r, K.one]) (prodLin K Z rs))
      = (polRing L ZL).mul (mk L ZL [L.neg (φ.f r), L.one]) (prodLin L ZL (rs.map φ.f))
    rw [(polMapH K Z L ZL φ).mul, pm_mk, SplitField.lin_map, pm_prodLin rs]

/-- a splitting is carried along a ring map. -/
theorem split_map {U : Type} (L' : CRing U) (ZL' : ZTest L') (ψ : RHom L L') (f : List S) (rs : List T)
    (h : mk L ZL (f.map φ.f) = prodLin L ZL rs) :
    mk L' ZL' (f.map (compH ψ φ).f) = prodLin L' ZL' (rs.map ψ.f) := by
  have e := congrArg (polMapH L ZL L' ZL' ψ).f h
  rw [pm_mk, pm_prodLin] at e
  exact (congrArg (mk L' ZL') (SplitField.map_map' φ.f ψ.f f)).symm.trans e

/-- **a map out of a field is injective on polynomials.** -/
theorem pm_inj (FK : FieldT K) (h10 : L.one = L.zero → False) (p q : PolT K FK.Z)
    (h : (polMapH K FK.Z L ZL φ).f p = (polMapH K FK.Z L ZL φ).f q) : p = q := by
  have e := ext_of_mk L ZL _ _ h
  refine (mk_val K FK.Z p).symm.trans ((mk_eq K FK.Z p.1 q.1 (fun i => ?_)).trans (mk_val K FK.Z q))
  apply QuotHom.inj_of_field K FK L h10 φ
  exact (FactorRoot.coef_mapH K L φ p.1 i).symm.trans ((e i).trans (FactorRoot.coef_mapH K L φ q.1 i))

end

section
variable {T U : Type} (L : CRing T) (φ : RHom ratR L)

/-- **old roots stay in the new image**: σ_γ(a) is a polynomial in γ, and ψ(γ) = σ′(b). -/
theorem img_sig (k : List Q) (γ : T) (hγ : ev L ((k ++ [ratR.one]).map φ.f) γ = L.zero)
    (L' : CRing U) (ψ : RHom L L') (k' : List Q) (γ' : U)
    (hγ' : ev L' ((k' ++ [ratR.one]).map (compH ψ φ).f) γ' = L'.zero)
    (b : QT ratR ratFT.Z k') (hb : (sigH ratR ratFT.Z L' (compH ψ φ) k' γ' hγ').f b = ψ.f γ)
    (a : QT ratR ratFT.Z k) :
    Exists fun a' : QT ratR ratFT.Z k' =>
      (sigH ratR ratFT.Z L' (compH ψ φ) k' γ' hγ').f a' = ψ.f ((sigH ratR ratFT.Z L φ k γ hγ).f a) := by
  refine ⟨ev (qRing ratR ratFT.Z k') (a.1.1.map (iota ratR ratFT.Z k').f) b, ?_⟩
  have e1 := KronUniq.ev_map (qRing ratR ratFT.Z k') L' (sigH ratR ratFT.Z L' (compH ψ φ) k' γ' hγ').f
    (sigH ratR ratFT.Z L' (compH ψ φ) k' γ' hγ').add (sigH ratR ratFT.Z L' (compH ψ φ) k' γ' hγ').mul
    (sigH ratR ratFT.Z L' (compH ψ φ) k' γ' hγ').zero (a.1.1.map (iota ratR ratFT.Z k').f) b
  rw [PrimQ.map_iota_sig L' (compH ψ φ) k' γ' hγ', hb] at e1
  have e2 := KronUniq.ev_map (qRing ratR ratFT.Z k) L (sigH ratR ratFT.Z L φ k γ hγ).f
    (sigH ratR ratFT.Z L φ k γ hγ).add (sigH ratR ratFT.Z L φ k γ hγ).mul
    (sigH ratR ratFT.Z L φ k γ hγ).zero (a.1.1.map (iota ratR ratFT.Z k).f) (theta ratR ratFT.Z k)
  have eθ : (sigH ratR ratFT.Z L φ k γ hγ).f (theta ratR ratFT.Z k) = γ :=
    QuotEval.sig_theta ratR ratFT.Z L φ k γ hγ
  rw [PrimQ.map_iota_sig L φ k γ hγ, eθ, ← QuotHom.q_repr ratR ratFT.Z k a] at e2
  have e3 := KronUniq.ev_map L L' ψ.f ψ.add ψ.mul ψ.zero (a.1.1.map φ.f) γ
  rw [SplitField.map_map', e2] at e3
  rw [← e1]
  exact e3

end

/-- **the induction**: one more root at a time. -/
theorem simple_step (f : List Q) (nf : Nat) (hf : MonicD ratR f nf) : ∀ (m : Nat) (T : Type) (L : CRing T)
    (FL : FieldT L) (φ : RHom ratR L), GoodField.Good L FL →
    ∀ (done todo : List T), todo.length = m → mk L FL.Z (f.map φ.f) = prodLin L FL.Z (done ++ todo) →
    ∀ (k0 : Q) (ks : List Q), LibIrrDomain.Irr (polRing ratR ratFT.Z) (mk ratR ratFT.Z ((k0 :: ks) ++ [ratR.one])) →
    ∀ (γ : T) (hγ : ev L (((k0 :: ks) ++ [ratR.one]).map φ.f) γ = L.zero),
    (∀ r, r ∈ done → Exists fun a => (sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ).f a = r) →
    Exists fun k0' : Q => Exists fun ks' : List Q =>
      LibIrrDomain.Irr (polRing ratR ratFT.Z) (mk ratR ratFT.Z ((k0' :: ks') ++ [ratR.one])) ∧
      Splits ratR (qRing ratR ratFT.Z (k0' :: ks')) (iota ratR ratFT.Z (k0' :: ks'))
        (QuotZT.qTestZ ratR ratFT.Z (k0' :: ks')) f
  | 0, T, L, FL, φ, hG, done, todo, hlen, hsplit, k0, ks, hI, γ, hγ, hdone => by
    cases todo with
    | cons _ _ => exact Nat.noConfusion hlen
    | nil =>
      rw [app_nil'] at hsplit
      obtain ⟨l', hl'⟩ := img_list _ done hdone
      refine ⟨k0, ks, hI, l', ?_⟩
      apply pm_inj (qRing ratR ratFT.Z (k0 :: ks)) L FL.Z (sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ)
        (QuotField.quotField ratR ratFT (k0 :: ks) (SepIrr.irr_res ratR ratFT (k0 :: ks) hI)) hG.2.1
      show (polMapH (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) L FL.Z
          (sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ)).f
          (mk (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) (f.map (iota ratR ratFT.Z (k0 :: ks)).f))
        = (polMapH (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) L FL.Z
          (sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ)).f (prodLin (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) l')
      rw [pm_mk, PrimQ.map_iota_sig L φ (k0 :: ks) γ hγ f, hsplit, hl', pm_prodLin]
  | m + 1, T, L, FL, φ, hG, done, todo, hlen, hsplit, k0, ks, hI, γ, hγ, hdone => by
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
      obtain ⟨k0', ks', hI', γ', hγ', ⟨ar, har⟩, ⟨bγ, hbγ⟩⟩ := PrimQ.prim_Q L' FL' (compH ψ φ) hG'.2.1 hG'.1
        f nf hf _ hfs k0 ks ⟨aH, cH, hBH⟩ bs hgs (ψ.f r) (ψ.f γ) hα hβ
      refine simple_step f nf hf m T' L' FL' (compH ψ φ) hG' (done.map ψ.f ++ [ψ.f r]) (todo'.map ψ.f)
        ((KronUniq.len_map ψ.f todo').trans hlen') ?_ k0' ks' hI' γ' hγ' ?_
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

/-- **splitting fields over ℚ are simple extensions ℚ[w]/(H).** -/
theorem simple_split (f : List Q) (n : Nat) (hf : MonicD ratR f (n + 1)) (hsep : Sep ratR f) :
    Exists fun k0 : Q => Exists fun ks : List Q =>
      LibIrrDomain.Irr (polRing ratR ratFT.Z) (mk ratR ratFT.Z ((k0 :: ks) ++ [ratR.one])) ∧
      Splits ratR (qRing ratR ratFT.Z (k0 :: ks)) (iota ratR ratFT.Z (k0 :: ks))
        (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) f := by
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
    refine simple_step f (n + 1) hf rest.length T L FL φ hG [r] rest rfl hrs k0 ks hI r hγ ?_
    intro x hx
    cases hx with
    | head => exact ⟨theta ratR ratFT.Z (k0 :: ks), QuotEval.sig_theta ratR ratFT.Z L φ (k0 :: ks) _ hγ⟩
    | tail _ h3 => exact (IrrProd.nil_false x h3).elim

end SimpleSplit

#print axioms SimpleSplit.app_assoc'
#print axioms SimpleSplit.app_nil'
#print axioms SimpleSplit.map_app'
#print axioms SimpleSplit.mem_map_rev
#print axioms SimpleSplit.img_list
#print axioms SimpleSplit.pm_mk
#print axioms SimpleSplit.pm_prodLin
#print axioms SimpleSplit.split_map
#print axioms SimpleSplit.pm_inj
#print axioms SimpleSplit.img_sig
#print axioms SimpleSplit.simple_step
#print axioms SimpleSplit.simple_split
