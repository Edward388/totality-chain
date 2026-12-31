/-
  T106 (b), slice N4d(ii). found/NFReduce — in the classical point, the
  f-map at level α reduces to a bound per support: if for every support S
  the t-sets supported by S inject into μ (up to pointwise equivalence),
  then all t-sets of level α inject into μ, by a map respecting their
  equality — exactly the f-map required by found/NFLift.  The support of a
  t-set is chosen extensionally (equivalent t-sets get the same support),
  and canonically up to its code in μ (found/NFCode).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFLift
import found.NFCode

namespace Found

namespace NFR

open CP WO Card NFP NFPO NFB NFS NFL NFA NFT NFU NFC NFD

variable (K : Classical') {P : ParamsO} {e : Nat → P.μ} (he : Inj e) {α : P.Λ}
  (L : ∀ β, P.ltΛ β α → Lower P β) (Ty : ∀ γ (h : P.ltΛ γ α), Typed (L γ h))

theorem supp_congr (X : Pre K L Ty) (S S' : Addr (P := P) α → Prop) (h : ∀ s, S s ↔ S' s)
    (hs : SuppT K L Ty X S) : SuppT K L Ty X S' :=
  ⟨small_of_inj P (fun s => (⟨s.val, (h s.val).2 s.property⟩ : {s // S s}))
    (fun s t eq => Subtype.ext (by have e' := congrArg Subtype.val eq; exact e')) hs.1,
   fun ρ hρ fix => hs.2 ρ hρ (fun s hs' => fix s ((h s).1 hs'))⟩

theorem supp_peq (X Y : Pre K L Ty) (e : PEq K L Ty X Y) (S : Addr (P := P) α → Prop)
    (hs : SuppT K L Ty X S) : SuppT K L Ty Y S :=
  ⟨hs.1, fun ρ hρ fix => peq_trans K L Ty (NFT.act_resp K L Ty ρ hρ _ _ (peq_symm K L Ty e))
    (peq_trans K L Ty (hs.2 ρ hρ fix) e)⟩

/-- the per-support bound -/
def Bound : Prop := ∀ B : SSet P (Addr (P := P) α), ∃ g : {X : Pre K L Ty // SuppT K L Ty X B.S} → P.μ,
  (∀ X Y, PEq K L Ty X.val Y.val → g X = g Y) ∧ (∀ X Y, g X = g Y → PEq K L Ty X.val Y.val)

variable (hB : Bound K L Ty)

def gsel (B : SSet P (Addr (P := P) α)) : {X : Pre K L Ty // SuppT K L Ty X B.S} → P.μ :=
  K.ch _ (hB B)

theorem gsel_spec (B : SSet P (Addr (P := P) α)) :
    (∀ X Y, PEq K L Ty X.val Y.val → gsel K L Ty hB B X = gsel K L Ty hB B Y) ∧
    (∀ X Y, gsel K L Ty hB B X = gsel K L Ty hB B Y → PEq K L Ty X.val Y.val) :=
  K.ch_spec _ (hB B)

theorem supp_ex (X : TSet K L Ty) : ∃ B : SSet P (Addr (P := P) α), SuppT K L Ty X.val B.S :=
  match X.property with
  | ⟨S, hS⟩ => ⟨⟨S, hS.1⟩, hS⟩

/-- the chosen support -/
def supp (X : TSet K L Ty) : SSet P (Addr (P := P) α) := K.ch _ (supp_ex K L Ty X)

/-- the canonical support with the same code -/
def rep (X : TSet K L Ty) : SSet P (Addr (P := P) α) :=
  K.ch (fun B => suppCode K P he B = suppCode K P he (supp K L Ty X)) ⟨_, rfl⟩

theorem rep_supp (X : TSet K L Ty) : SuppT K L Ty X.val (rep K he L Ty X).S :=
  supp_congr K L Ty X.val _ _
    (fun s => (suppCode_inj K P he α _ _
      (K.ch_spec (fun B => suppCode K P he B = suppCode K P he (supp K L Ty X)) ⟨_, rfl⟩).symm s))
    (K.ch_spec _ (supp_ex K L Ty X))

/-- the f-map -/
def fmap (X : TSet K L Ty) : P.μ :=
  pair K P he (suppCode K P he (supp K L Ty X), gsel K L Ty hB (rep K he L Ty X) ⟨X.val, rep_supp K he L Ty X⟩)

theorem rep_eq (X Y : TSet K L Ty) (h : suppCode K P he (supp K L Ty X) = suppCode K P he (supp K L Ty Y)) :
    rep K he L Ty X = rep K he L Ty Y :=
  K.ch_ext _ _ _ _ (fun B => by rw [h])

theorem gsel_transport (B B' : SSet P (Addr (P := P) α)) (eB : B = B') (X Y : Pre K L Ty)
    (hx : SuppT K L Ty X B.S) (hy : SuppT K L Ty Y B'.S) :
    gsel K L Ty hB B ⟨X, hx⟩ = gsel K L Ty hB B' ⟨Y, hy⟩ → PEq K L Ty X Y := by
  subst eB
  exact (gsel_spec K L Ty hB B).2 ⟨X, hx⟩ ⟨Y, hy⟩

/-- the f-map is injective up to equality of t-sets -/
theorem fmap_inj (X Y : TSet K L Ty) (h : fmap K he L Ty hB X = fmap K he L Ty hB Y) : PEq K L Ty X.val Y.val := by
  have hp := pair_inj K P he _ _ h
  have h1' := congrArg Prod.fst hp
  have h2' := congrArg Prod.snd hp
  exact gsel_transport K L Ty hB _ _ (rep_eq K he L Ty X Y h1') X.val Y.val _ _ h2'

theorem supp_resp (X Y : TSet K L Ty) (e : PEq K L Ty X.val Y.val) : supp K L Ty X = supp K L Ty Y :=
  K.ch_ext _ _ _ _ (fun B => ⟨supp_peq K L Ty _ _ e B.S, supp_peq K L Ty _ _ (peq_symm K L Ty e) B.S⟩)

theorem gsel_transport' (B B' : SSet P (Addr (P := P) α)) (eB : B = B') (X Y : Pre K L Ty)
    (hx : SuppT K L Ty X B.S) (hy : SuppT K L Ty Y B'.S) (e : PEq K L Ty X Y) :
    gsel K L Ty hB B ⟨X, hx⟩ = gsel K L Ty hB B' ⟨Y, hy⟩ := by
  subst eB
  exact (gsel_spec K L Ty hB B).1 ⟨X, hx⟩ ⟨Y, hy⟩ e

/-- the f-map respects equality of t-sets -/
theorem fmap_resp (X Y : TSet K L Ty) (e : PEq K L Ty X.val Y.val) : fmap K he L Ty hB X = fmap K he L Ty hB Y := by
  have hs := supp_resp K L Ty X Y e
  have hc : suppCode K P he (supp K L Ty X) = suppCode K P he (supp K L Ty Y) := by rw [hs]
  show pair K P he (_, _) = pair K P he (_, _)
  rw [hc, gsel_transport' K L Ty hB _ _ (rep_eq K he L Ty X Y hc) X.val Y.val _ _ e]

/-- the next level of the construction, from the per-support bound -/
def liftB : Lower P α := NFLi.lift K L Ty (fmap K he L Ty hB) (fmap_resp K he L Ty hB)

end NFR

end Found

#print axioms Found.NFR.supp_congr
#print axioms Found.NFR.supp_peq
#print axioms Found.NFR.rep_supp
#print axioms Found.NFR.fmap_inj
#print axioms Found.NFR.fmap_resp
#print axioms Found.NFR.liftB
#print axioms Found.NFR.gsel_spec
#print axioms Found.NFR.supp_ex
#print axioms Found.NFR.rep_eq
#print axioms Found.NFR.gsel_transport
#print axioms Found.NFR.supp_resp
#print axioms Found.NFR.gsel_transport'
