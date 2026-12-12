/-
  lang/GcdBeta — the primitive element step T4 of TowerExists: β lies in the smaller field. Let K, T be fields
  (lang/ResEuclid.FieldT, 1 ≠ 0 in T), φ : K → T a ring map, g, h ∈ K[x] with g ≠ 0, |h| ≤ n, and β ∈ T a common
  root of φ(g), φ(h) such that φ(g) = (x − β) Π_j (x − β_j) and φ(h)(β_j) ≠ 0 for all j. Then the Bezout gcd
  d = (lang/ResEuclid.xg n g h).2.2 is e0 + e1 x with e1 ≠ 0, and β = φ(−e0/e1).
  (In the primitive element γ = α + cβ: g = minimal polynomial of β, h(x) = f(γ − cx), K = K(γ); the condition
  on the β_j is the choice of c in lang/PrimC.)
    two_elt, d_ne, beta_in
  Lean 4 core plus lang/GcdMap and lang/GcdRoot; proofs by hand (lib_ring), no axioms.
-/
import lang.GcdMap
import lang.GcdRoot

namespace GcdBeta

open DetChain (CRing mul_zero zero_mul')
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT mk polRing mk_val)
open ResEuclid (FieldT xg xg_dvd xg_bezout)
open DvdStrip (lprod)
open GcdLinT (lin AllNZ)
open PolyTop (TopAt)

theorem two_elt {α : Type} : ∀ l : List α, l.length = 2 → Exists fun a => Exists fun b => l = [a, b]
  | [], h => Nat.noConfusion h
  | [_], h => Nat.noConfusion (Nat.succ.inj h)
  | [a, b], _ => ⟨a, b, rfl⟩
  | _ :: _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))

variable {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) (F : FieldT K) (FL : FieldT L)

/-- the gcd of a nonzero g is nonzero. -/
theorem d_ne (g : List S) (d u : PolT K F.Z) (h : mk K F.Z g = (polRing K F.Z).mul d u)
    (hgz : mk K F.Z g = (polRing K F.Z).zero → False) : d.1 = [] → False := fun e => hgz (by
  have hd : d = (polRing K F.Z).zero := (mk_val K F.Z d).symm.trans (by rw [e]; rfl)
  rw [h, hd]
  exact zero_mul' (polRing K F.Z) u)

/-- **β lies in K**: the gcd is e0 + e1 x, e1 ≠ 0, and β = φ(−e0/e1). -/
theorem beta_in (h10 : L.one = L.zero → False) (n : Nat) (g h : List S) (hn : h.length ≤ n)
    (hgz : mk K F.Z g = (polRing K F.Z).zero → False) (β : T) (bs : List T)
    (hsplit : mk L FL.Z (g.map φ.f) = (polRing L FL.Z).mul (lin L FL β) (lprod (polRing L FL.Z) (bs.map (lin L FL))))
    (hnz : AllNZ L FL (h.map φ.f) bs)
    (hg0 : ev L (g.map φ.f) β = L.zero) (hh0 : ev L (h.map φ.f) β = L.zero) :
    Exists fun e0 : S => Exists fun e1 : S => F.Z.isZ e1 = false ∧ β = φ.f (K.neg (K.mul (F.inv e1) e0)) :=
  match xg_dvd K F n g h hn with
  | ⟨u, v, hu, hv⟩ =>
    have hdn : (xg K F n g h).2.2.1 = [] → False := d_ne K F g _ u hu hgz
    have hlen : (mk L FL.Z ((xg K F n g h).2.2.1.map φ.f)).1.length ≤ 2 :=
      GcdLinT.gcd_lin L FL h10 _ _ _ _ _ β bs (GcdMap.map_dvd K L φ F FL g _ u hu)
        (GcdMap.map_dvd K L φ F FL h _ v hv) hsplit hnz
    have hl2 : (xg K F n g h).2.2.1.length ≤ 2 := GcdMap.len_map K L φ F FL h10 _ hdn ▸ hlen
    have hEV : FactorRoot.EV K L φ F.Z β (xg K F n g h).2.2 = L.zero :=
      GcdRoot.common_root K L φ F.Z β _ _ _ g h (xg_bezout K F n g h) hg0 hh0
    match LinDiv.top_trim K F (xg K F n g h).2.2.1 (xg K F n g h).2.2.2 hdn with
    | ⟨0, c, hlen1, ht, hc⟩ =>
      match LinCoprime.one_elt _ hlen1 with
      | ⟨x, hx⟩ => by
        have hxc : x = c := by
          have h1 := ht.1
          rw [hx] at h1
          exact h1
        have h' : ev L ((xg K F n g h).2.2.1.map φ.f) β = L.zero := hEV
        rw [hx] at h'
        refine (GcdMap.phi_nz K L φ F h10 c hc ?_).elim
        rw [← hxc]
        calc φ.f x = L.add (φ.f x) (L.mul β L.zero) := by lib_ring
          _ = L.zero := h'
    | ⟨1, c, hlen1, ht, hc⟩ =>
      match two_elt _ hlen1 with
      | ⟨e0, e1, he⟩ => by
        have he1 : e1 = c := by
          have h1 := ht.1
          rw [he] at h1
          exact h1
        have hd : (xg K F n g h).2.2 = mk K F.Z [e0, e1] := by
          rw [← he]; exact (mk_val K F.Z _).symm
        have hc1 : F.Z.isZ e1 = false := by rw [he1]; exact hc
        exact ⟨e0, e1, hc1, GcdRoot.gcd_root K L φ F β n g h e0 e1 hc1 hd hg0 hh0⟩
    | ⟨k + 2, _, hlen1, _, _⟩ => by
      have h3 : k + 2 + 1 ≤ 2 := by rw [← hlen1]; exact hl2
      exact absurd (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))) h3)
        (Nat.not_succ_le_self 2)

end GcdBeta

#print axioms GcdBeta.two_elt
#print axioms GcdBeta.d_ne
#print axioms GcdBeta.beta_in
