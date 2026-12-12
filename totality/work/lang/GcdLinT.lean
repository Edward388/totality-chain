/-
  lang/GcdLinT — the gcd is linear, on the side of a splitting field (TowerExists step T4, primitive element).
  Over a field T (lang/ResEuclid.FieldT, 1 ≠ 0) let D divide G and H in T[x] and let G = (x − β) Π_j (x − β_j)
  with H(β_j) ≠ 0 for every j. Then D is coprime to every x − β_j (lang/LinCoprime.lin_coprime, because
  H(β_j) = D(β_j) V(β_j)), so D divides x − β (lang/DvdStrip.strip), and the trimmed D has at most two
  coefficients (lang/LinDiv.lin_div).
    lin, AllNZ, ev_mk, ev_dvd, cop, dvd_lin, gcd_lin
  Lean 4 core plus lang/DvdStrip and lang/LinDiv; proofs by hand (lib_ring), no axioms.
-/
import lang.DvdStrip
import lang.LinDiv
import lang.RootScale

namespace GcdLinT

open DetChain (CRing mul_zero)
open LibPoly (ev)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (mulR)
open Found.Mot60 (ZTest PolT mk polRing ext_mk)
open ResEuclid (FieldT)
open RootScale (ev_ext ev_mulR)
open DvdStrip (lprod AllCop strip)

variable {T : Type} (L : CRing T) (F : FieldT L)

/-- the linear polynomial x − b. -/
def lin (b : T) : PolT L F.Z := mk L F.Z [L.neg b, L.one]

/-- H does not vanish at any element of the list. -/
def AllNZ (H : List T) : List T → Prop
  | [] => True
  | b :: bs => F.Z.isZ (ev L H b) = false ∧ AllNZ H bs

/-- evaluation does not see trimming. -/
theorem ev_mk (l : List T) (x : T) : ev L (mk L F.Z l).1 x = ev L l x := ev_ext L x _ _ (ext_mk L F.Z l)

/-- if H = D V in T[x], then H(x) = D(x) V(x). -/
theorem ev_dvd (D H : List T) (V : PolT L F.Z) (h : mk L F.Z H = (polRing L F.Z).mul (mk L F.Z D) V) (x : T) :
    ev L H x = L.mul (ev L D x) (ev L V.1 x) := by
  have e : ev L (mk L F.Z H).1 x = ev L (mk L F.Z (mulR L (mk L F.Z D).1 V.1)).1 x := congrArg (fun P => ev L P.1 x) h
  rw [ev_mk, ev_mk, ev_mulR, ev_mk] at e
  exact e

/-- **D is coprime to every x − β_j**. -/
theorem cop (D H : List T) (V : PolT L F.Z) (h : mk L F.Z H = (polRing L F.Z).mul (mk L F.Z D) V) :
    ∀ bs : List T, AllNZ L F H bs → AllCop (polRing L F.Z) (mk L F.Z D) (bs.map (lin L F))
  | [], _ => True.intro
  | b :: bs, ⟨hb, hr⟩ => by
    refine And.intro ?_ (cop D H V h bs hr)
    cases hz : F.Z.isZ (ev L D b) with
    | false => exact LinCoprime.lin_coprime L F b D hz
    | true =>
      have h0 : ev L D b = L.zero := F.Z.sound _ hz
      have hH : ev L H b = L.zero := by rw [ev_dvd L F D H V h b, h0]; exact DetChain.zero_mul' L _
      rw [hH, F.Z.zero] at hb
      exact nomatch hb

/-- **D divides x − β**. -/
theorem dvd_lin (D G H : List T) (U V : PolT L F.Z) (β : T) (bs : List T)
    (hdg : mk L F.Z G = (polRing L F.Z).mul (mk L F.Z D) U) (hdh : mk L F.Z H = (polRing L F.Z).mul (mk L F.Z D) V)
    (hsplit : mk L F.Z G = (polRing L F.Z).mul (lin L F β) (lprod (polRing L F.Z) (bs.map (lin L F))))
    (hnz : AllNZ L F H bs) : Exists fun t => lin L F β = (polRing L F.Z).mul (mk L F.Z D) t :=
  strip (polRing L F.Z) (mk L F.Z D) (lin L F β) (bs.map (lin L F)) (cop L F D H V hdh bs hnz)
    ⟨U, hsplit.symm.trans hdg⟩

/-- **the trimmed D has at most two coefficients**. -/
theorem gcd_lin (h10 : L.one = L.zero → False) (D G H : List T) (U V : PolT L F.Z) (β : T) (bs : List T)
    (hdg : mk L F.Z G = (polRing L F.Z).mul (mk L F.Z D) U) (hdh : mk L F.Z H = (polRing L F.Z).mul (mk L F.Z D) V)
    (hsplit : mk L F.Z G = (polRing L F.Z).mul (lin L F β) (lprod (polRing L F.Z) (bs.map (lin L F))))
    (hnz : AllNZ L F H bs) : (mk L F.Z D).1.length ≤ 2 :=
  match dvd_lin L F D G H U V β bs hdg hdh hsplit hnz with
  | ⟨t, ht⟩ =>
    have hv : (mk L F.Z [L.neg β, L.one]).1 = (mk L F.Z (mulR L (mk L F.Z D).1 t.1)).1 := congrArg Subtype.val ht
    have hE : Ext L (mulR L (mk L F.Z D).1 t.1) [L.neg β, L.one] :=
      ext_trans L _ _ _ (ext_symm L _ _ (ext_mk L F.Z _)) (by rw [← hv]; exact ext_mk L F.Z [L.neg β, L.one])
    have hDn : (mk L F.Z D).1 = [] → False := fun e => by
      have h1 := hE 1
      rw [e] at h1
      exact h10 h1.symm
    have htn : t.1 = [] → False := fun e => by
      have h1 := hE 1
      rw [e] at h1
      exact h10 (h1.symm.trans (Found.Mot59.mul_nil_r L (mk L F.Z D).1 1))
    LinDiv.lin_div L F h10 (mk L F.Z D).1 t.1 β (mk L F.Z D).2 hDn t.2 htn hE

end GcdLinT

#print axioms GcdLinT.ev_mk
#print axioms GcdLinT.ev_dvd
#print axioms GcdLinT.cop
#print axioms GcdLinT.dvd_lin
#print axioms GcdLinT.gcd_lin
