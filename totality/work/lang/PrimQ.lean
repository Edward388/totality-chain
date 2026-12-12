/-
  lang/PrimQ — the primitive element theorem over ℚ, embedded form (LGL P2d-0, T4, Tr21). Let L be a field with
  a zero test (FieldT, 1 ≠ 0, no zero divisors) and φ : ℚ → L a ring map. Let f ∈ ℚ[x] be monic with
  f^φ = ∏_{a ∈ as} (x − a) and α a root of f^φ; let G = h ++ [1] (h = h0 :: hs) be separable with
  G^φ = ∏_{b ∈ bs} (x − b) and β a root of G^φ. Then there are an irreducible monic H = k ++ [1] over ℚ, a root γ
  of H^φ, and α, β lie in the image of the evaluation σ_γ : ℚ[w]/(H) → L (QuotEval.sigH):           (prim_Q)
  γ = α + cβ with c = n·1, n chosen by PrimC.good_c so that α + c(β − b) ≠ a for every a ∈ as and every other
  root b of G^φ; H is an irreducible factor (QFac.irr_root_Q) of the Trager norm N(f(x − cθ)) over ℚ[y]/(G),
  which is monic (NormMonic) and vanishes at γ since f(x − cθ) divides it (PolCoord.norm_dvd_p) and θ ↦ β
  kills f(x − cθ) at γ (norm_root); then β and α = γ − cβ lie in σ_γ(ℚ[w]/(H)) by PrimBeta (prim_step).
    prs, mem_appL, mem_appR, mem_app_or, mem_map_pair, mem_map_intro, mem_prs, prs_mem, nthO, nth_mem, mem_nth,
    aD, bD, char0_L, map_iota_sig, norm_root, prim_step, prim_Q
  Lean 4 core plus lang/QFac, lang/ProdRoot, lang/NormMonic, lang/TragerFac, lang/QuotHom; proofs by hand
  (lib_ring), no axioms.
-/
import lang.QFac
import lang.ProdRoot
import lang.NormMonic
import lang.TragerFac
import lang.QuotHom

namespace PrimQ

open DetChain
open LibPoly (ev)
open LibPolyComp (compP)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm)
open Found.Mot58 (addR mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open ResEuclid (FieldT)
open LibRat (Q ratR)
open RatFieldT (ratFT)
open MonicD (MonicD)
open DerProd (Sep)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open SplitField (prodLin)
open SplitRing (idH)
open FactorRoot (EV EV_mk EV_mul)
open PrimC (nK)

section lists
variable {X : Type}

/-- all pairs (a, b), a ∈ as, b ∈ bs. -/
def prs : List X → List X → List (X × X)
  | [], _ => []
  | a :: as, bs => bs.map (fun b => (a, b)) ++ prs as bs

theorem mem_appL (x : X) (l2 : List X) : ∀ l1 : List X, x ∈ l1 → x ∈ l1 ++ l2
  | [], h => (IrrProd.nil_false x h).elim
  | a :: l1, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail a (mem_appL x l2 l1 h')

theorem mem_appR (x : X) (l2 : List X) : ∀ l1 : List X, x ∈ l2 → x ∈ l1 ++ l2
  | [], h => h
  | a :: l1, h => List.Mem.tail a (mem_appR x l2 l1 h)

theorem mem_app_or (x : X) (l2 : List X) : ∀ l1 : List X, x ∈ l1 ++ l2 → Or (x ∈ l1) (x ∈ l2)
  | [], h => Or.inr h
  | a :: l1, h => by
    have h2 : x ∈ a :: (l1 ++ l2) := h
    cases h2 with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_or x l2 l1 h' with
      | inl h1 => exact Or.inl (List.Mem.tail a h1)
      | inr h3 => exact Or.inr h3

theorem mem_map_pair (a : X) (p : X × X) : ∀ bs : List X, p ∈ bs.map (fun b => (a, b)) → p.1 = a ∧ p.2 ∈ bs
  | [], h => (IrrProd.nil_false p h).elim
  | b :: bs, h => by
    have h2 : p ∈ (a, b) :: bs.map (fun b => (a, b)) := h
    cases h2 with
    | head => exact ⟨rfl, List.Mem.head _⟩
    | tail _ h' =>
      have r := mem_map_pair a p bs h'
      exact ⟨r.1, List.Mem.tail b r.2⟩

theorem mem_map_intro (a b : X) : ∀ bs : List X, b ∈ bs → (a, b) ∈ bs.map (fun b => (a, b))
  | [], h => (IrrProd.nil_false b h).elim
  | c :: bs, h => by
    show (a, b) ∈ (a, c) :: bs.map (fun b => (a, b))
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail (a, c) (mem_map_intro a b bs h')

theorem mem_prs (x y : X) : ∀ as bs : List X, x ∈ as → y ∈ bs → (x, y) ∈ prs as bs
  | [], _, h, _ => (IrrProd.nil_false x h).elim
  | a :: as, bs, h, hy => by
    show (x, y) ∈ bs.map (fun b => (a, b)) ++ prs as bs
    cases h with
    | head => exact mem_appL _ _ _ (mem_map_intro _ _ bs hy)
    | tail _ h' => exact mem_appR _ _ _ (mem_prs x y as bs h' hy)

theorem prs_mem (p : X × X) : ∀ as bs : List X, p ∈ prs as bs → p.1 ∈ as ∧ p.2 ∈ bs
  | [], _, h => (IrrProd.nil_false p h).elim
  | a :: as, bs, h => by
    cases mem_app_or p (prs as bs) (bs.map (fun b => (a, b))) h with
    | inl h1 =>
      have r := mem_map_pair a p bs h1
      refine ⟨?_, r.2⟩
      rw [r.1]
      exact List.Mem.head _
    | inr h2 =>
      have r := prs_mem p as bs h2
      exact ⟨List.Mem.tail a r.1, r.2⟩

/-- the t-th entry, if any. -/
def nthO : List X → Nat → Option X
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: l, n + 1 => nthO l n

theorem nth_mem : ∀ (l : List X) (t : Nat) (x : X), nthO l t = some x → x ∈ l
  | [], _, _, h => by cases h
  | y :: _, 0, x, h => by
    have e : y = x := Option.some.inj h
    rw [e]
    exact List.Mem.head _
  | y :: l, t + 1, x, h => List.Mem.tail y (nth_mem l t x h)

theorem mem_nth : ∀ (l : List X) (x : X), x ∈ l → Exists fun t => t < l.length ∧ nthO l t = some x
  | [], x, h => (IrrProd.nil_false x h).elim
  | _ :: l, x, h => by
    cases h with
    | head => exact ⟨0, Nat.succ_pos _, rfl⟩
    | tail _ h' =>
      obtain ⟨t, ht, e⟩ := mem_nth l x h'
      exact ⟨t + 1, Nat.succ_lt_succ ht, e⟩

end lists

section
variable {T : Type} (L : CRing T) (FL : FieldT L) (φ : RHom ratR L)

/-- α − a for an entry (a, b). -/
def aD (α : T) : Option (T × T) → T
  | some p => L.add α (L.neg p.1)
  | none => L.zero

/-- β − b for an entry (a, b), and 1 past the end. -/
def bD (β : T) : Option (T × T) → T
  | some p => L.add β (L.neg p.2)
  | none => L.one

/-- **L has characteristic 0** (through the injective φ). -/
theorem char0_L (ψ : RHom ratR L) (h10 : L.one = L.zero → False) :
    ∀ n n' : Nat, L.add (nK L n) (L.neg (nK L n')) = L.zero → n = n' := fun n n' h => by
  apply QFac.char0_diff ratR ratFT RatGood.char0_Q n n'
  apply QuotHom.inj_of_field ratR ratFT L h10 ψ
  rw [ψ.add, ψ.neg, QFac.nK_map ratR L ψ n, QFac.nK_map ratR L ψ n', h, ψ.zero]

/-- σ_b ∘ ι = φ on coefficient lists. -/
theorem map_iota_sig (h : List Q) (b : T) (hb : ev L ((h ++ [ratR.one]).map φ.f) b = L.zero) (l : List Q) :
    (l.map (iota ratR ratFT.Z h).f).map (QuotEval.sigH ratR ratFT.Z L φ h b hb).f = l.map φ.f := by
  rw [TragerAbs.map_map']
  exact QuotHom.map_congr' _ _ (fun x => QuotEval.sig_iota ratR ratFT.Z L φ h b hb x) l

/-- **a monic rational polynomial vanishing at α + cβ**: the Trager norm N(f(x − cθ)) over ℚ[y]/(G). -/
theorem norm_root (h0 : Q) (hs : List Q) (aG cG : List Q)
    (hB : Ext ratR (addR ratR (mulR ratR aG ((h0 :: hs) ++ [ratR.one]))
      (mulR ratR cG (HenselPoly.derivP ratR ((h0 :: hs) ++ [ratR.one])))) [ratR.one])
    (f : List Q) (nf : Nat) (hf : MonicD ratR f nf) (c : Q) (β α : T)
    (hβ : ev L (((h0 :: hs) ++ [ratR.one]).map φ.f) β = L.zero) (hα : ev L (f.map φ.f) α = L.zero) :
    Exists fun P : List Q => Exists fun n : Nat =>
      MonicD ratR P n ∧ ev L (P.map φ.f) (L.add α (L.mul (φ.f c) β)) = L.zero := by
  have hg1 : MonicD (qRing ratR ratFT.Z (h0 :: hs))
      (mk (qRing ratR ratFT.Z (h0 :: hs)) (QuotZT.qTestZ ratR ratFT.Z (h0 :: hs))
        (f.map (iota ratR ratFT.Z (h0 :: hs)).f)).1 nf :=
    MonicD.monic_ext _ _ _ nf (ext_symm _ _ _ (ext_mk _ _ _))
      (CompMonic.map_monic ratR _ (iota ratR ratFT.Z (h0 :: hs)) f nf hf)
  have hc1 := CompMonic.comp_monic (qRing ratR ratFT.Z (h0 :: hs))
    [(qRing ratR ratFT.Z (h0 :: hs)).neg ((qRing ratR ratFT.Z (h0 :: hs)).mul ((iota ratR ratFT.Z (h0 :: hs)).f c)
      (theta ratR ratFT.Z (h0 :: hs))), (qRing ratR ratFT.Z (h0 :: hs)).one]
    (TragerFac.lin_monic1 _ _) nf _ hg1
  have ha : MonicD (qRing ratR ratFT.Z (h0 :: hs))
      (TragerAbs.gsh ratR ratFT (h0 :: hs)
        (mk (qRing ratR ratFT.Z (h0 :: hs)) (QuotZT.qTestZ ratR ratFT.Z (h0 :: hs))
          (f.map (iota ratR ratFT.Z (h0 :: hs)).f)) c).1 nf :=
    MonicD.monic_ext _ _ _ nf (ext_symm _ _ _ (ext_mk _ _ _)) hc1
  have hN := NormMonic.norm_monic ratR ratFT RatGood.good_Q.2.1 h0 hs aG cG hB _ nf ha
  obtain ⟨W, hW⟩ := PolCoord.norm_dvd_p ratR ratFT.Z (h0 :: hs) (QuotZT.qTestZ ratR ratFT.Z (h0 :: hs)) hs.length rfl
    (TragerAbs.gsh ratR ratFT (h0 :: hs)
      (mk (qRing ratR ratFT.Z (h0 :: hs)) (QuotZT.qTestZ ratR ratFT.Z (h0 :: hs))
        (f.map (iota ratR ratFT.Z (h0 :: hs)).f)) c)
  refine ⟨_, _, hN, ?_⟩
  have e1 := congrArg (EV (qRing ratR ratFT.Z (h0 :: hs)) L (QuotEval.sigH ratR ratFT.Z L φ (h0 :: hs) β hβ)
    (QuotZT.qTestZ ratR ratFT.Z (h0 :: hs)) (L.add α (L.mul (φ.f c) β))) hW
  rw [EV_mul] at e1
  have eL : EV (qRing ratR ratFT.Z (h0 :: hs)) L (QuotEval.sigH ratR ratFT.Z L φ (h0 :: hs) β hβ)
      (QuotZT.qTestZ ratR ratFT.Z (h0 :: hs)) (L.add α (L.mul (φ.f c) β))
      ((PolCoord.liftH ratR ratFT.Z (h0 :: hs) (QuotZT.qTestZ ratR ratFT.Z (h0 :: hs))).f
        (NormAbs.normA (PolCoord.polCS ratR ratFT.Z (h0 :: hs) (QuotZT.qTestZ ratR ratFT.Z (h0 :: hs)))
          (TragerAbs.gsh ratR ratFT (h0 :: hs)
            (mk (qRing ratR ratFT.Z (h0 :: hs)) (QuotZT.qTestZ ratR ratFT.Z (h0 :: hs))
              (f.map (iota ratR ratFT.Z (h0 :: hs)).f)) c)))
      = ev L ((NormAbs.normA (PolCoord.polCS ratR ratFT.Z (h0 :: hs) (QuotZT.qTestZ ratR ratFT.Z (h0 :: hs)))
          (TragerAbs.gsh ratR ratFT (h0 :: hs)
            (mk (qRing ratR ratFT.Z (h0 :: hs)) (QuotZT.qTestZ ratR ratFT.Z (h0 :: hs))
              (f.map (iota ratR ratFT.Z (h0 :: hs)).f)) c)).1.map φ.f) (L.add α (L.mul (φ.f c) β)) := by
    show EV _ L _ _ _ (mk _ _ _) = _
    rw [EV_mk, map_iota_sig L φ (h0 :: hs) β hβ]
  have eq : ev L ([(qRing ratR ratFT.Z (h0 :: hs)).neg ((qRing ratR ratFT.Z (h0 :: hs)).mul
      ((iota ratR ratFT.Z (h0 :: hs)).f c) (theta ratR ratFT.Z (h0 :: hs))), (qRing ratR ratFT.Z (h0 :: hs)).one].map
      (QuotEval.sigH ratR ratFT.Z L φ (h0 :: hs) β hβ).f) (L.add α (L.mul (φ.f c) β)) = α := by
    show L.add ((QuotEval.sigH ratR ratFT.Z L φ (h0 :: hs) β hβ).f ((qRing ratR ratFT.Z (h0 :: hs)).neg
        ((qRing ratR ratFT.Z (h0 :: hs)).mul ((iota ratR ratFT.Z (h0 :: hs)).f c) (theta ratR ratFT.Z (h0 :: hs)))))
      (L.mul (L.add α (L.mul (φ.f c) β)) (L.add ((QuotEval.sigH ratR ratFT.Z L φ (h0 :: hs) β hβ).f
        (qRing ratR ratFT.Z (h0 :: hs)).one) (L.mul (L.add α (L.mul (φ.f c) β)) L.zero))) = α
    rw [(QuotEval.sigH ratR ratFT.Z L φ (h0 :: hs) β hβ).neg, ShiftPoly.sig_shift ratR ratFT.Z L φ (h0 :: hs) β hβ c,
      (QuotEval.sigH ratR ratFT.Z L φ (h0 :: hs) β hβ).one]
    lib_ring
  have ea : EV (qRing ratR ratFT.Z (h0 :: hs)) L (QuotEval.sigH ratR ratFT.Z L φ (h0 :: hs) β hβ)
      (QuotZT.qTestZ ratR ratFT.Z (h0 :: hs)) (L.add α (L.mul (φ.f c) β))
      (TragerAbs.gsh ratR ratFT (h0 :: hs)
        (mk (qRing ratR ratFT.Z (h0 :: hs)) (QuotZT.qTestZ ratR ratFT.Z (h0 :: hs))
          (f.map (iota ratR ratFT.Z (h0 :: hs)).f)) c) = L.zero := by
    show EV _ L _ _ _ (mk _ _ _) = _
    rw [EV_mk, CompMap.ev_map_comp _ L _, eq,
      MonicDiv.ev_ext L α _ _ (FactorRoot.map_ext _ L _ _ _ (ext_mk (qRing ratR ratFT.Z (h0 :: hs))
        (QuotZT.qTestZ ratR ratFT.Z (h0 :: hs)) (f.map (iota ratR ratFT.Z (h0 :: hs)).f))), map_iota_sig L φ (h0 :: hs) β hβ]
    exact hα
  rw [eL, ea] at e1
  exact e1.trans (by lib_ring)

/-- **the field step**: given γ with α = γ − cβ and the choice of c, α and β lie in σ_γ(ℚ[w]/(H)). -/
theorem prim_step (h10 : L.one = L.zero → False) (k0 : Q) (ks : List Q)
    (hI : LibIrrDomain.Irr (polRing ratR ratFT.Z) (mk ratR ratFT.Z ((k0 :: ks) ++ [ratR.one])))
    (γ : T) (hγ : ev L (((k0 :: ks) ++ [ratR.one]).map φ.f) γ = L.zero)
    (f g : List Q) (ng : Nat) (hg : MonicD ratR g ng) (c : Q) (α β : T) (rs : List T)
    (hsplit : mk L FL.Z (g.map φ.f) = (polRing L FL.Z).mul (mk L FL.Z [L.neg β, L.one]) (prodLin L FL.Z rs))
    (hg0 : ev L (g.map φ.f) β = L.zero)
    (hαγ : L.add γ (L.neg (L.mul (φ.f c) β)) = α) (hα : ev L (f.map φ.f) α = L.zero)
    (hnz : ∀ b, b ∈ rs → FL.Z.isZ (ev L (f.map φ.f) (L.add γ (L.neg (L.mul (φ.f c) b)))) = false) :
    (Exists fun a : QT ratR ratFT.Z (k0 :: ks) => (QuotEval.sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ).f a = α) ∧
    (Exists fun b : QT ratR ratFT.Z (k0 :: ks) => (QuotEval.sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ).f b = β) := by
  have eθ : (QuotEval.sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ).f (theta ratR ratFT.Z (k0 :: ks)) = γ :=
    QuotEval.sig_theta ratR ratFT.Z L φ (k0 :: ks) γ hγ
  have eι : (QuotEval.sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ).f ((iota ratR ratFT.Z (k0 :: ks)).f c) = φ.f c :=
    QuotEval.sig_iota ratR ratFT.Z L φ (k0 :: ks) γ hγ c
  have h1' : (qRing ratR ratFT.Z (k0 :: ks)).one = (qRing ratR ratFT.Z (k0 :: ks)).zero → False := fun e =>
    h10 ((QuotEval.sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ).one.symm.trans
      ((congrArg (QuotEval.sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ).f e).trans
        (QuotEval.sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ).zero))
  obtain ⟨e', hbe, hae⟩ := PrimBeta.prim_beta (qRing ratR ratFT.Z (k0 :: ks)) L
    (QuotEval.sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ)
    (QuotField.quotField ratR ratFT (k0 :: ks) (SepIrr.irr_res ratR ratFT (k0 :: ks) hI)) FL h10
    (f.map (iota ratR ratFT.Z (k0 :: ks)).f) (g.map (iota ratR ratFT.Z (k0 :: ks)).f)
    (theta ratR ratFT.Z (k0 :: ks)) ((iota ratR ratFT.Z (k0 :: ks)).f c)
    (SplitField.monic_nz _ h1' _ _ ng (CompMonic.map_monic ratR _ (iota ratR ratFT.Z (k0 :: ks)) g ng hg))
    β rs
    (by rw [map_iota_sig L φ (k0 :: ks) γ hγ g, hsplit, ProdRoot.prodLin_eq L FL rs]; rfl)
    (by rw [map_iota_sig L φ (k0 :: ks) γ hγ g]; exact hg0)
    (by rw [map_iota_sig L φ (k0 :: ks) γ hγ f, eθ, eι, hαγ]; exact hα)
    (fun b hb => by rw [map_iota_sig L φ (k0 :: ks) γ hγ f, eθ, eι]; exact hnz b hb)
  refine ⟨⟨(qRing ratR ratFT.Z (k0 :: ks)).add (theta ratR ratFT.Z (k0 :: ks))
      ((qRing ratR ratFT.Z (k0 :: ks)).neg ((qRing ratR ratFT.Z (k0 :: ks)).mul
        ((iota ratR ratFT.Z (k0 :: ks)).f c) e')), ?_⟩, ⟨e', hbe.symm⟩⟩
  rw [← hae, eθ, eι]
  exact hαγ

/-- **the primitive element theorem over ℚ (embedded form).** -/
theorem prim_Q (h10 : L.one = L.zero → False) (hL : NoZD L)
    (f : List Q) (nf : Nat) (hf : MonicD ratR f nf) (as : List T) (hfs : mk L FL.Z (f.map φ.f) = prodLin L FL.Z as)
    (h0 : Q) (hs : List Q) (hsep : Sep ratR ((h0 :: hs) ++ [ratR.one])) (bs : List T)
    (hgs : mk L FL.Z (((h0 :: hs) ++ [ratR.one]).map φ.f) = prodLin L FL.Z bs)
    (α β : T) (hα : ev L (f.map φ.f) α = L.zero) (hβ : ev L (((h0 :: hs) ++ [ratR.one]).map φ.f) β = L.zero) :
    Exists fun k0 : Q => Exists fun ks : List Q =>
      LibIrrDomain.Irr (polRing ratR ratFT.Z) (mk ratR ratFT.Z ((k0 :: ks) ++ [ratR.one])) ∧
      Exists fun γ : T => Exists fun hγ : ev L (((k0 :: ks) ++ [ratR.one]).map φ.f) γ = L.zero =>
        (Exists fun a : QT ratR ratFT.Z (k0 :: ks) => (QuotEval.sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ).f a = α) ∧
        (Exists fun b : QT ratR ratFT.Z (k0 :: ks) => (QuotEval.sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ).f b = β) := by
  obtain ⟨aG, cG, hB⟩ := hsep
  have hβ' : EV L L (idH L) FL.Z β (prodLin L FL.Z bs) = L.zero := by
    rw [← hgs, ProdRoot.ev_id L FL β]
    exact hβ
  obtain ⟨rs, hrs⟩ := ProdRoot.extract L FL h10 hL β bs hβ'
  have hsplit := hgs.trans hrs
  have hdist := ProdRoot.distinct L FL h10 hL ratR φ _ ⟨aG, cG, hB⟩ β rs hsplit
  have hb : ∀ t, FL.Z.isZ (bD L β (nthO (prs as rs) t)) = false := fun t => by
    cases e : nthO (prs as rs) t with
    | none =>
      show FL.Z.isZ L.one = false
      cases hz : FL.Z.isZ L.one with
      | false => rfl
      | true => exact (h10 (FL.Z.sound _ hz)).elim
    | some p => exact hdist p.2 (prs_mem p as rs (nth_mem _ t p e)).2
  obtain ⟨n, _, hn⟩ := PrimC.good_c L FL (char0_L L φ h10) (prs as rs).length
    (fun t => aD L α (nthO (prs as rs) t)) (fun t => bD L β (nthO (prs as rs) t)) hb
  have hφc : φ.f (nK ratR n) = nK L n := QFac.nK_map ratR L φ n
  obtain ⟨P, nP, hP, hPγ⟩ := norm_root L φ h0 hs aG cG hB f nf hf (nK ratR n) β α hβ hα
  obtain ⟨H, e, hH, hirr, hHγ⟩ := QFac.irr_root_Q L φ h10 hL P nP hP _ hPγ
  have hGD : mk ratR ratFT.Z ((coef ratR H.1 0 :: MonicD.firstN ratR H.1.tail e) ++ [ratR.one]) = H :=
    (mk_eq ratR ratFT.Z _ _ (ext_symm ratR _ _ (MonicD.monic_split ratR (e + 1) H.1 hH))).trans (mk_val ratR ratFT.Z H)
  generalize coef ratR H.1 0 = k0 at hGD
  generalize MonicD.firstN ratR H.1.tail e = ks at hGD
  have hI : LibIrrDomain.Irr (polRing ratR ratFT.Z) (mk ratR ratFT.Z ((k0 :: ks) ++ [ratR.one])) := by
    rw [hGD]
    exact hirr
  have hγ : ev L (((k0 :: ks) ++ [ratR.one]).map φ.f) (L.add α (L.mul (φ.f (nK ratR n)) β)) = L.zero := by
    have e2 := FactorRoot.EV_mk ratR L φ ratFT.Z (L.add α (L.mul (φ.f (nK ratR n)) β)) ((k0 :: ks) ++ [ratR.one])
    rw [hGD] at e2
    exact e2.symm.trans hHγ
  have hGm : MonicD ratR ((h0 :: hs) ++ [ratR.one]) (hs.length + 1) :=
    ⟨NormCoprime.coef_app_len ratR ratR.one (h0 :: hs), NormCoprime.coef_app_gt ratR ratR.one (h0 :: hs)⟩
  have hnz : ∀ b, b ∈ rs → FL.Z.isZ (ev L (f.map φ.f)
      (L.add (L.add α (L.mul (φ.f (nK ratR n)) β)) (L.neg (L.mul (φ.f (nK ratR n)) b)))) = false := fun b hb' => by
    rw [← ProdRoot.ev_id L FL _ (f.map φ.f), hfs]
    apply ProdRoot.nonroot L FL h10 hL as
    intro t ht
    obtain ⟨i, hi, hti⟩ := mem_nth (prs as rs) (t, b) (mem_prs t b as rs ht hb')
    have h1 : FL.Z.isZ (L.add (aD L α (nthO (prs as rs) i)) (L.mul (nK L n) (bD L β (nthO (prs as rs) i)))) = false :=
      hn i hi
    rw [hti] at h1
    have e2 : L.add (L.add (L.add α (L.mul (φ.f (nK ratR n)) β)) (L.neg (L.mul (φ.f (nK ratR n)) b))) (L.neg t)
        = L.add (L.add α (L.neg t)) (L.mul (nK L n) (L.add β (L.neg b))) := by
      rw [hφc]
      lib_ring
    rw [e2]
    exact h1
  exact ⟨k0, ks, hI, _, hγ, prim_step L FL φ h10 k0 ks hI _ hγ f ((h0 :: hs) ++ [ratR.one]) (hs.length + 1) hGm
    (nK ratR n) α β rs hsplit hβ (by lib_ring) hα hnz⟩

end

end PrimQ

#print axioms PrimQ.prs
#print axioms PrimQ.mem_appL
#print axioms PrimQ.mem_appR
#print axioms PrimQ.mem_app_or
#print axioms PrimQ.mem_map_pair
#print axioms PrimQ.mem_map_intro
#print axioms PrimQ.mem_prs
#print axioms PrimQ.prs_mem
#print axioms PrimQ.nthO
#print axioms PrimQ.nth_mem
#print axioms PrimQ.mem_nth
#print axioms PrimQ.aD
#print axioms PrimQ.bD
#print axioms PrimQ.char0_L
#print axioms PrimQ.map_iota_sig
#print axioms PrimQ.norm_root
#print axioms PrimQ.prim_step
#print axioms PrimQ.prim_Q
