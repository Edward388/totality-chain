/-
  lang/EmbRoot — a monic divisor of a product of linear factors has a root among them (LGL P2d-0, T4, Tr23d-3c: the
  embedding step of the unramified tower). Over a field L (1 ≠ 0) with zero test, for p monic of degree e + 1,
      ∏_{c ∈ Ls} (x − c) = Q · p   ⇒   p(c) = 0 for some c ∈ Ls.                                (root_of_dvd)
  Either some c ∈ Ls is a root (decided by the zero test), or p is coprime to every x − c
  (lang/LinCoprime.lin_coprime), so p divides 1 (lang/DvdStrip.strip), which a monic polynomial of degree ≥ 1
  does not (lang/NormCoprime.monic_not_unit).
    lprod_lin, find_root, all_cop, root_of_dvd
  Lean 4 core plus lang/SplitXq, lang/NormCoprime and lang/DvdStrip; proofs by hand (lib_ring), no axioms.
-/
import lang.SplitXq
import lang.NormCoprime
import lang.DvdStrip

namespace EmbRoot

open DetChain
open LibPoly (ev)
open Found.Mot57 (ext_symm)
open Found.Mot60 (ZTest PolT mk polRing ext_mk)
open ResEuclid (FieldT)
open MonicD (MonicD monic_ext)
open SplitField (prodLin)
open DvdStrip (lprod AllCop)

section
variable {T : Type} (L : CRing T) (FL : FieldT L)

theorem lprod_lin : ∀ Ls : List T,
    lprod (polRing L FL.Z) (Ls.map (fun c => mk L FL.Z [L.neg c, L.one])) = prodLin L FL.Z Ls
  | [] => rfl
  | c :: Ls => congrArg ((polRing L FL.Z).mul (mk L FL.Z [L.neg c, L.one])) (lprod_lin Ls)

/-- decide whether p has a root in a list. -/
theorem find_root (p : List T) : ∀ Ls : List T,
    (Exists fun c => c ∈ Ls ∧ ev L p c = L.zero) ∨ (∀ c, c ∈ Ls → FL.Z.isZ (ev L p c) = false)
  | [] => Or.inr (fun c h => (IrrProd.nil_false c h).elim)
  | c :: Ls => by
    cases hz : FL.Z.isZ (ev L p c) with
    | true => exact Or.inl (Exists.intro c (And.intro (List.Mem.head _) (FL.Z.sound _ hz)))
    | false =>
      cases find_root p Ls with
      | inl h =>
        obtain ⟨c', hc', e⟩ := h
        exact Or.inl (Exists.intro c' (And.intro (List.Mem.tail _ hc') e))
      | inr h => exact Or.inr (fun d hd => by
          have hd' : List.Mem d (c :: Ls) := hd
          cases hd' with
          | head => exact hz
          | tail _ hd2 => exact h d hd2)

theorem all_cop (p : List T) : ∀ Ls : List T, (∀ c, c ∈ Ls → FL.Z.isZ (ev L p c) = false) →
    AllCop (polRing L FL.Z) (mk L FL.Z p) (Ls.map (fun c => mk L FL.Z [L.neg c, L.one]))
  | [], _ => trivial
  | c :: Ls, h => And.intro (LinCoprime.lin_coprime L FL c p (h c (List.Mem.head _)))
      (all_cop p Ls (fun d hd => h d (List.Mem.tail _ hd)))

/-- **a monic divisor of ∏ (x − c) of degree ≥ 1 has a root among the c**. -/
theorem root_of_dvd (h10 : L.one = L.zero → False) (p : List T) (e : Nat) (hp : MonicD L p (e + 1)) (Ls : List T)
    (Q : PolT L FL.Z) (hdiv : prodLin L FL.Z Ls = (polRing L FL.Z).mul Q (mk L FL.Z p)) :
    Exists fun c => c ∈ Ls ∧ ev L p c = L.zero := by
  cases find_root L FL p Ls with
  | inl h => exact h
  | inr hn =>
    exfalso
    have hs := DvdStrip.strip (polRing L FL.Z) (mk L FL.Z p) (polRing L FL.Z).one _ (all_cop L FL p Ls hn)
      (Exists.intro Q (by
        rw [lprod_lin L FL Ls, hdiv]
        lib_ring))
    obtain ⟨t, ht⟩ := hs
    exact NormCoprime.monic_not_unit L FL.Z h10 (mk L FL.Z p) t e
      (monic_ext L p _ (e + 1) (ext_symm L _ _ (ext_mk L FL.Z p)) hp) ht.symm

end

end EmbRoot

#print axioms EmbRoot.lprod_lin
#print axioms EmbRoot.find_root
#print axioms EmbRoot.all_cop
#print axioms EmbRoot.root_of_dvd
