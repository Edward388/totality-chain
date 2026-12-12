/-
  lang/ProdRoot — roots of ∏ (x − r) over a field without zero divisors (LGL P2d-0, T4, Tr21c: toward the primitive
  element). Over a field L (1 ≠ 0, no zero divisors), with EV the evaluation of polRing elements:
      ∏_{r ∈ rs} (x − r) vanishes at β  ⇔  β ∈ rs;                                              (root_mem, mem_root)
      then ∏_{rs} (x − r) = (x − β) ∏_{rs′} (x − r);                                             (extract)
      v ∉ ts  ⇒  ∏_{ts} (x − t) does not vanish at v;                                            (nonroot)
      G separable, G^φ = (x − β) ∏_{bs} (x − b)  ⇒  β ≠ b for b ∈ bs.                            (distinct)
  prodLin agrees with PrimBeta's lprod of lin (prodLin_eq).
    map_idH, ev_id, prodLin_eq, lin_ev, root_mem, mem_root, extract, nonroot, distinct
  Lean 4 core plus lang/SplitField, lang/SqFreeRoot and lang/PrimBeta; proofs by hand (lib_ring), no axioms.
-/
import lang.SplitField
import lang.SqFreeRoot
import lang.PrimBeta

namespace ProdRoot

open DetChain
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_val)
open HenselDeg (mk_mul ext_of_mk)
open ResEuclid (FieldT)
open SplitRing (idH)
open SplitField (prodLin)
open DvdStrip (lprod)
open GcdLinT (lin)
open DerProd (Sep)
open FactorRoot (EV EV_mk EV_mul EV_C)

variable {T : Type} (L : CRing T) (FL : FieldT L)

theorem map_idH : ∀ l : List T, l.map (idH L).f = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (map_idH l)

theorem ev_id (s : T) (l : List T) : EV L L (idH L) FL.Z s (mk L FL.Z l) = ev L l s := by
  rw [EV_mk, map_idH]

theorem prodLin_eq : ∀ rs : List T, prodLin L FL.Z rs = lprod (polRing L FL.Z) (rs.map (lin L FL))
  | [] => rfl
  | r :: rs => by
    show (polRing L FL.Z).mul (mk L FL.Z [L.neg r, L.one]) (prodLin L FL.Z rs)
      = (polRing L FL.Z).mul (lin L FL r) (lprod (polRing L FL.Z) (rs.map (lin L FL)))
    exact congrArg (fun t => (polRing L FL.Z).mul (lin L FL r) t) (prodLin_eq rs)

theorem lin_ev (β r : T) : EV L L (idH L) FL.Z β (mk L FL.Z [L.neg r, L.one]) = L.add β (L.neg r) := by
  rw [ev_id]
  show L.add (L.neg r) (L.mul β (L.add L.one (L.mul β L.zero))) = _
  lib_ring

/-- **a root of ∏ (x − r) is one of the r.** -/
theorem root_mem (h10 : L.one = L.zero → False) (hL : NoZD L) (β : T) : ∀ rs : List T,
    EV L L (idH L) FL.Z β (prodLin L FL.Z rs) = L.zero → Exists fun r : T => r ∈ rs ∧ β = r
  | [], h => by
    have e : EV L L (idH L) FL.Z β (mk L FL.Z [L.one]) = L.zero := h
    rw [EV_C] at e
    exact (h10 e).elim
  | r :: rs, h => by
    have e : EV L L (idH L) FL.Z β ((polRing L FL.Z).mul (mk L FL.Z [L.neg r, L.one]) (prodLin L FL.Z rs)) = L.zero := h
    rw [EV_mul, lin_ev] at e
    cases hL _ _ e with
    | inl h1 =>
      refine ⟨r, List.Mem.head rs, ?_⟩
      have e2 : β = L.add (L.add β (L.neg r)) r := by lib_ring
      rw [e2, h1]
      lib_ring
    | inr h2 =>
      obtain ⟨r', hr', e3⟩ := root_mem h10 hL β rs h2
      exact ⟨r', List.Mem.tail r hr', e3⟩

/-- **each r is a root of ∏ (x − r).** -/
theorem mem_root : ∀ (rs : List T) (r : T), r ∈ rs → EV L L (idH L) FL.Z r (prodLin L FL.Z rs) = L.zero
  | [], _, h => by cases h
  | a :: rs, r, h => by
    show EV L L (idH L) FL.Z r ((polRing L FL.Z).mul (mk L FL.Z [L.neg a, L.one]) (prodLin L FL.Z rs)) = L.zero
    rw [EV_mul, lin_ev]
    cases h with
    | head =>
      lib_ring
    | tail _ h2 =>
      rw [mem_root rs r h2]
      lib_ring

/-- **pull out the linear factor at a root.** -/
theorem extract (h10 : L.one = L.zero → False) (hL : NoZD L) (β : T) : ∀ rs : List T,
    EV L L (idH L) FL.Z β (prodLin L FL.Z rs) = L.zero →
    Exists fun rs' : List T => prodLin L FL.Z rs = (polRing L FL.Z).mul (mk L FL.Z [L.neg β, L.one]) (prodLin L FL.Z rs')
  | [], h => by
    have e : EV L L (idH L) FL.Z β (mk L FL.Z [L.one]) = L.zero := h
    rw [EV_C] at e
    exact (h10 e).elim
  | r :: rs, h => by
    have e : EV L L (idH L) FL.Z β ((polRing L FL.Z).mul (mk L FL.Z [L.neg r, L.one]) (prodLin L FL.Z rs)) = L.zero := h
    rw [EV_mul, lin_ev] at e
    cases hL _ _ e with
    | inl h1 =>
      have e2 : r = β := by
        have e3 : r = L.add (L.neg (L.add β (L.neg r))) β := by lib_ring
        rw [e3, h1]
        lib_ring
      refine ⟨rs, ?_⟩
      show (polRing L FL.Z).mul (mk L FL.Z [L.neg r, L.one]) (prodLin L FL.Z rs) = _
      rw [e2]
    | inr h2 =>
      obtain ⟨rs', hrs'⟩ := extract h10 hL β rs h2
      refine ⟨r :: rs', ?_⟩
      show (polRing L FL.Z).mul (mk L FL.Z [L.neg r, L.one]) (prodLin L FL.Z rs)
        = (polRing L FL.Z).mul (mk L FL.Z [L.neg β, L.one])
          ((polRing L FL.Z).mul (mk L FL.Z [L.neg r, L.one]) (prodLin L FL.Z rs'))
      rw [hrs']
      lib_ring

/-- **v outside ts is not a root of ∏ (x − t).** -/
theorem nonroot (h10 : L.one = L.zero → False) (hL : NoZD L) (ts : List T) (v : T)
    (hv : ∀ t, t ∈ ts → FL.Z.isZ (L.add v (L.neg t)) = false) :
    FL.Z.isZ (EV L L (idH L) FL.Z v (prodLin L FL.Z ts)) = false := by
  cases hz : FL.Z.isZ (EV L L (idH L) FL.Z v (prodLin L FL.Z ts)) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨t, ht, e⟩ := root_mem L FL h10 hL v ts (FL.Z.sound _ hz)
    have h1 := hv t ht
    rw [e] at h1
    have e2 : L.add t (L.neg t) = L.zero := by lib_ring
    rw [e2, FL.Z.zero] at h1
    exact Bool.noConfusion h1

/-- **a separable polynomial has distinct roots.** -/
theorem distinct (h10 : L.one = L.zero → False) (hL : NoZD L) {S : Type} (K : CRing S) (φ : RHom K L)
    (G : List S) (hs : Sep K G) (β : T) (bs : List T)
    (hsplit : mk L FL.Z (G.map φ.f) = (polRing L FL.Z).mul (mk L FL.Z [L.neg β, L.one]) (prodLin L FL.Z bs)) :
    ∀ b, b ∈ bs → FL.Z.isZ (L.add β (L.neg b)) = false := fun b hb => by
  cases hz : FL.Z.isZ (L.add β (L.neg b)) with
  | false => rfl
  | true =>
    exfalso
    have eb : β = b := by
      have e2 : β = L.add (L.add β (L.neg b)) b := by lib_ring
      rw [e2, FL.Z.sound _ hz]
      lib_ring
    have hr := mem_root L FL bs b hb
    rw [← eb] at hr
    obtain ⟨bs', hbs'⟩ := extract L FL h10 hL β bs hr
    obtain ⟨a, c, hB⟩ := DerProd.sep_map K L φ G hs
    have hp : Ext L (G.map φ.f) (mulR L (mulR L [L.neg β, L.one] [L.neg β, L.one]) (prodLin L FL.Z bs').1) := by
      apply ext_of_mk L FL.Z
      rw [hsplit, hbs', mk_mul, mk_mul, mk_val]
      lib_ring
    exact SqFreeRoot.sq_root_false L L (idH L) h10 (G.map φ.f) a c hB [L.neg β, L.one] _ hp β (by
      show L.add (L.neg β) (L.mul β (L.add L.one (L.mul β L.zero))) = L.zero
      lib_ring)

end ProdRoot

#print axioms ProdRoot.map_idH
#print axioms ProdRoot.ev_id
#print axioms ProdRoot.prodLin_eq
#print axioms ProdRoot.lin_ev
#print axioms ProdRoot.root_mem
#print axioms ProdRoot.mem_root
#print axioms ProdRoot.extract
#print axioms ProdRoot.nonroot
#print axioms ProdRoot.distinct
