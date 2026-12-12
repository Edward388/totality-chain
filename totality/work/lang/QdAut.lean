/-
  lang/QdAut — Gal(ℚ(√d)/ℚ) = {id, conj} for a non-square integer d (P1g2).
  In the domain R = ℤ[y]/(y² − d) (NFQuot), an automorphism σ = s/D satisfies s² − d D² = 0 (hcD, rootD), and
  y² = d, so (s − D y)(s + D y) = 0 and s = ± D y.
    nz_cons, nzf, nzc              ℤ[y] forms of c :: q, y² − d, −y
    c2, c1, c0, hcD                 the numerator of (s/D)² − d is s² − d D²
    RD, nozdD, hy, rootD, fac   the class map, the domain, y² = d, s² − d D² = 0, (s − Dy)(s + Dy) = 0
    idD, conjD                      the automorphisms y ↦ y, y ↦ −y
    same_id, same_conj, all_aut     every automorphism is id or conj
    embQD, lt2, nodupD, galD        the GalExt ℚ(√d)/ℚ
  Lean 4 core plus lang/QdNF, lang/NFCl, lang/NFQ; proofs by hand (lib_ring), no axioms.
-/
import lang.QdNF
import lang.NFCl
import lang.NFQ

namespace QdAut

open NumField ZPDeg ZPDeg2 ZPRed GalFin ZPRing PDiv CycAut QuotRing NFQuot QdNF

/-- y² − d is monic (a constant, so that rewriting motives stay type-correct). -/
theorem mD (d : Int) : Monic (fD d) := rfl

section
variable (d : Int) (hd : ∀ r : Int, r * r = d → False)

theorem nz_cons (c : Int) (q : ZP) : nz (c :: q) = polyR.add (cst c) (polyR.mul Y (nz q)) := by
  (rw [nz_peq _ _ (cons_peq c q), nz_add, nz_cons0]) <;> rfl

theorem nzf : nz (fD d) = polyR.add (cst (-d)) (polyR.mul Y Y) := by
  show nz (-d :: 0 :: [1]) = _
  rw [nz_cons, nz_cons0]
  show polyR.add (cst (-d)) (polyR.mul Y (polyR.mul Y polyR.one)) = _
  lib_ring

theorem nzc : nz [0, -1] = polyR.neg Y := eqT _ _ fun i => by
  show cf (nz [0, -1]).1 i = cf (ZPRing.neg (nz [0, 1])).1 i
  rw [cfN, cf_nz, cf_nz]
  match i with
  | 0 => rfl
  | 1 => rfl
  | i + 2 =>
    show cf [] i = -cf [] i
    rw [cf_nil]
    rfl

theorem c2 (dn : Nat) : cst (-d * Int.ofNat dn ^ (1 + 1))
    = polyR.mul (cst (-d)) (polyR.mul (cst (Int.ofNat dn)) (cst (Int.ofNat dn))) := by
  (rw [← cst_mul, ← cst_mul]) <;>
  exact congrArg cst (show -d * (1 * Int.ofNat dn * Int.ofNat dn) = -d * (Int.ofNat dn * Int.ofNat dn) by lib_int)

theorem c1 (dn : Nat) : cst (0 * Int.ofNat dn ^ 1) = polyR.zero := eqT _ _ fun i => by
  show cf (nz [0 * Int.ofNat dn ^ 1]).1 i = cf ZPRing.zero.1 i
  rw [cf_nz, cf0]
  match i with
  | 0 =>
    show 0 * Int.ofNat dn ^ 1 = 0
    lib_int
  | i + 1 =>
    show cf [] i = 0
    exact cf_nil i

theorem c0 (dn : Nat) : cst (1 * Int.ofNat dn ^ 0) = polyR.one := eqT _ _ fun i => by
  show cf (nz [1 * Int.ofNat dn ^ 0]).1 i = cf (nz [1]).1 i
  rw [cf_nz, cf_nz]
  cases i <;> rfl

/-- the numerator of (s/D)² − d is s² − d D². -/
theorem hcD (s : ZP) (dn : Nat) : nz (hcomp (fD d) s (Int.ofNat dn))
    = polyR.add (polyR.mul (cst (-d)) (polyR.mul (cst (Int.ofNat dn)) (cst (Int.ofNat dn)))) (polyR.mul (nz s) (nz s)) := by
  show nz (addZ (scZ (-d * Int.ofNat dn ^ (1 + 1)) (powZ s 0)) (addZ (scZ (0 * Int.ofNat dn ^ 1) (powZ s 1))
    (addZ (scZ (1 * Int.ofNat dn ^ 0) (powZ s (1 + 1))) []))) = _
  rw [nz_add, nz_add, nz_add, nz_sc, nz_sc, nz_sc, nz_pow, nz_pow, nz_pow, c2, c1, c0]
  show polyR.add (polyR.mul (polyR.mul (cst (-d)) (polyR.mul (cst (Int.ofNat dn)) (cst (Int.ofNat dn)))) polyR.one)
      (polyR.add (polyR.mul polyR.zero (polyR.mul polyR.one (nz s)))
        (polyR.add (polyR.mul polyR.one (polyR.mul (polyR.mul polyR.one (nz s)) (nz s))) polyR.zero)) = _
  lib_ring

/-- ℤ[y]/(y² − d). -/
abbrev RD : DetChain.CRing (NFCl.E (fD d) (mD d)) := NFCl.RR (fD d) (mD d)

include hd in
theorem nozdD : DetChain.NoZD (RD d) :=
  NFQuot.nozd (fD d) (mD d) (nfD d hd).irr 1 (fun i => cf_nil i) rfl

/-- y² = d in R (as y² + (−d) = 0). -/
theorem hy : (RD d).add (NFCl.cl (fD d) (mD d) (cst (-d))) ((RD d).mul (NFCl.cl (fD d) (mD d) Y) (NFCl.cl (fD d) (mD d) Y)) = (RD d).zero := by
  rw [← NFCl.mmul, ← NFCl.madd, ← nzf]
  exact NFCl.mkF (fD d) (mD d)

/-- s² − d D² = 0 in R for an automorphism. -/
theorem rootD (σ : Aut (nfD d hd)) :
    (RD d).add ((RD d).mul (NFCl.cl (fD d) (mD d) (cst (-d))) ((RD d).mul (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d))) (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d)))))
      ((RD d).mul (NFCl.cl (fD d) (mD d) (nz σ.s)) (NFCl.cl (fD d) (mD d) (nz σ.s))) = (RD d).zero := by
  have h1 : NFCl.cl (fD d) (mD d) (nz (hcomp (fD d) σ.s (Int.ofNat σ.d))) = (RD d).zero :=
    mk_of_zin (fD d) (mD d) _ (zin_peq (fD d) (mD d) _ _ (fun i => (cf_nz _ i).symm) σ.root)
  rw [hcD, NFCl.madd, NFCl.mmul, NFCl.mmul, NFCl.mmul] at h1
  exact h1

/-- (s − D y)(s + D y) = 0. -/
theorem fac (σ : Aut (nfD d hd)) :
    (RD d).mul ((RD d).add (NFCl.cl (fD d) (mD d) (nz σ.s)) ((RD d).neg ((RD d).mul (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d))) (NFCl.cl (fD d) (mD d) Y))))
      ((RD d).add (NFCl.cl (fD d) (mD d) (nz σ.s)) ((RD d).mul (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d))) (NFCl.cl (fD d) (mD d) Y))) = (RD d).zero :=
  have r := rootD d hd σ
  have h := hy d
  calc (RD d).mul ((RD d).add (NFCl.cl (fD d) (mD d) (nz σ.s)) ((RD d).neg ((RD d).mul (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d))) (NFCl.cl (fD d) (mD d) Y))))
        ((RD d).add (NFCl.cl (fD d) (mD d) (nz σ.s)) ((RD d).mul (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d))) (NFCl.cl (fD d) (mD d) Y)))
      = (RD d).add ((RD d).add ((RD d).mul (NFCl.cl (fD d) (mD d) (cst (-d))) ((RD d).mul (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d))) (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d))))) ((RD d).mul (NFCl.cl (fD d) (mD d) (nz σ.s)) (NFCl.cl (fD d) (mD d) (nz σ.s)))) ((RD d).neg ((RD d).mul ((RD d).mul (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d))) (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d)))) ((RD d).add (NFCl.cl (fD d) (mD d) (cst (-d))) ((RD d).mul (NFCl.cl (fD d) (mD d) Y) (NFCl.cl (fD d) (mD d) Y))))) := by lib_ring
    _ = (RD d).zero := by
      rw [r, h]
      lib_ring

/-- y ↦ y. -/
def idD : Aut (nfD d hd) where
  s := [0, 1]
  d := 1
  pos := Nat.le_refl 1
  root := zin_peq (fD d) (mD d) _ _ (fun i => cf_nz _ i)
    (zin_of_mk (fD d) (mD d) _ (by
      show NFCl.cl (fD d) (mD d) (nz (hcomp (fD d) [0, 1] (Int.ofNat 1))) = (RD d).zero
      rw [hcD, (show polyR.add (polyR.mul (cst (-d)) (polyR.mul (cst (Int.ofNat 1)) (cst (Int.ofNat 1))))
          (polyR.mul (nz [0, 1]) (nz [0, 1])) = nz (fD d) by
            rw [nzf]
            show polyR.add (polyR.mul (cst (-d)) (polyR.mul polyR.one polyR.one)) (polyR.mul Y Y) = _
            lib_ring)]
      exact NFCl.mkF (fD d) (mD d)))

/-- y ↦ −y. -/
def conjD : Aut (nfD d hd) where
  s := [0, -1]
  d := 1
  pos := Nat.le_refl 1
  root := zin_peq (fD d) (mD d) _ _ (fun i => cf_nz _ i)
    (zin_of_mk (fD d) (mD d) _ (by
      show NFCl.cl (fD d) (mD d) (nz (hcomp (fD d) [0, -1] (Int.ofNat 1))) = (RD d).zero
      rw [hcD, (show polyR.add (polyR.mul (cst (-d)) (polyR.mul (cst (Int.ofNat 1)) (cst (Int.ofNat 1))))
          (polyR.mul (nz [0, -1]) (nz [0, -1])) = nz (fD d) by
            rw [nzf, nzc]
            show polyR.add (polyR.mul (cst (-d)) (polyR.mul polyR.one polyR.one))
              (polyR.mul (polyR.neg Y) (polyR.neg Y)) = _
            lib_ring)]
      exact NFCl.mkF (fD d) (mD d)))

theorem zin_of_eq (p q : T) (e : NFCl.cl (fD d) (mD d) p = NFCl.cl (fD d) (mD d) q) : ZeroIn (fD d) (polyR.add p (polyR.neg q)).1 :=
  zin_of_mk (fD d) (mD d) _ (by
    show NFCl.cl (fD d) (mD d) (polyR.add p (polyR.neg q)) = (RD d).zero
    rw [NFCl.madd, NFCl.mneg, e]
    lib_ring)

theorem one_ofNat : Int.ofNat 1 = 1 := rfl

/-- σ with s = D y is the identity. -/
theorem same_gen (σ τ : Aut (nfD d hd)) (t : ZP) (ht : τ.s = t) (htd : τ.d = 1)
    (e : NFCl.cl (fD d) (mD d) (nz σ.s) = NFCl.cl (fD d) (mD d) (nz (scZ (Int.ofNat σ.d) t))) : SameAut σ τ := by
  show ZeroIn (fD d) (addZ (scZ (Int.ofNat τ.d) σ.s) (negZ (scZ (Int.ofNat σ.d) τ.s)))
  rw [ht, htd]
  exact zin_peq (fD d) (mD d) _ _ (fun i =>
    (cfA (nz σ.s) (polyR.neg (nz (scZ (Int.ofNat σ.d) t))) i).trans
      ((congrArg (fun z => cf (nz σ.s).1 i + z) (cfN (nz (scZ (Int.ofNat σ.d) t)) i)).trans
        (by rw [cf_nz, cf_nz, cf_addZ, cf_negZ, cf_scZ, cf_scZ, one_ofNat]; lib_int)))
    (zin_of_eq d _ _ e)

/-- **every automorphism of ℚ(√d) is id or conj**. -/
theorem all_aut (σ : Aut (nfD d hd)) : SameAut σ (idD d hd) ∨ SameAut σ (conjD d hd) :=
  match nozdD d hd _ _ (fac d hd σ) with
  | Or.inl h => Or.inl (same_gen d hd σ (idD d hd) [0, 1] rfl rfl (by
      rw [nz_sc, NFCl.mmul]
      calc NFCl.cl (fD d) (mD d) (nz σ.s)
          = (RD d).add ((RD d).add (NFCl.cl (fD d) (mD d) (nz σ.s)) ((RD d).neg ((RD d).mul (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d))) (NFCl.cl (fD d) (mD d) Y))))
              ((RD d).mul (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d))) (NFCl.cl (fD d) (mD d) Y)) := by lib_ring
        _ = (RD d).mul (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d))) (NFCl.cl (fD d) (mD d) Y) := by
          rw [h]
          lib_ring))
  | Or.inr h => Or.inr (same_gen d hd σ (conjD d hd) [0, -1] rfl rfl (by
      rw [nz_sc, NFCl.mmul, nzc, NFCl.mneg]
      calc NFCl.cl (fD d) (mD d) (nz σ.s)
          = (RD d).add ((RD d).add (NFCl.cl (fD d) (mD d) (nz σ.s)) ((RD d).mul (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d))) (NFCl.cl (fD d) (mD d) Y)))
              ((RD d).neg ((RD d).mul (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d))) (NFCl.cl (fD d) (mD d) Y))) := by lib_ring
        _ = (RD d).mul (NFCl.cl (fD d) (mD d) (cst (Int.ofNat σ.d))) ((RD d).neg (NFCl.cl (fD d) (mD d) Y)) := by
          rw [h]
          lib_ring))

/-- ℚ → ℚ(√d). -/
def embQD : Emb NFQ.nfQ (nfD d hd) :=
  ⟨[], 1, Nat.le_refl 1, zin_peq (fD d) (mD d) [] _ (fun i => match i with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl) (fun _ => rfl)⟩

theorem lt2 (i : Nat) : i + 2 < 2 → False := fun h =>
  Nat.not_succ_le_zero i (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))

/-- 2y ≠ 0 in R. -/
theorem two_y (h1 : NFCl.cl (fD d) (mD d) (polyR.add Y Y) = (RD d).zero) : False :=
  have h2 : polyR.add Y Y = polyR.zero :=
    (NFCl.small_val (fD d) (mD d) 1 rfl _ (fun i => by
        show cf (ZPRing.add (nz [0, 1]) (nz [0, 1])).1 (i + (1 + 1)) = 0
        rw [cfA, cf_nz]
        show cf [] i + cf [] i = 0
        rw [cf_nil]
        rfl)).symm.trans ((congrArg Subtype.val h1).trans (NFCl.zero_val (fD d) (mD d) 1 rfl))
  have h3 : cf (nz [0, 1]).1 1 + cf (nz [0, 1]).1 1 = 0 :=
    (cfA Y Y 1).symm.trans ((congrArg (fun t : T => cf t.1 1) h2).trans (cf0 1))
  Nat.noConfusion (Int.ofNat.inj (show Int.ofNat 2 = Int.ofNat 0 from h3))

/-- id ≠ conj. -/
theorem id_ne_conj (h : SameAut (idD d hd) (conjD d hd)) : False :=
  have h0 : NFCl.cl (fD d) (mD d) (nz (addZ (scZ (Int.ofNat 1) [0, 1]) (negZ (scZ (Int.ofNat 1) [0, -1])))) = (RD d).zero :=
    mk_of_zin (fD d) (mD d) _ (zin_peq (fD d) (mD d) _ _ (fun i => (cf_nz _ i).symm) h)
  have e1 : nz (addZ (scZ (Int.ofNat 1) [0, 1]) (negZ (scZ (Int.ofNat 1) [0, -1]))) = polyR.add Y Y :=
    eqT _ _ fun i => by
      show cf (nz (addZ (scZ (Int.ofNat 1) [0, 1]) (negZ (scZ (Int.ofNat 1) [0, -1])))).1 i
        = cf (ZPRing.add (nz [0, 1]) (nz [0, 1])).1 i
      rw [cfA, cf_nz (addZ (scZ (Int.ofNat 1) [0, 1]) (negZ (scZ (Int.ofNat 1) [0, -1]))) i, cf_nz [0, 1] i]
      match i with
      | 0 => rfl
      | 1 => rfl
      | i + 2 =>
        show cf [] i = cf [] i + cf [] i
        rw [cf_nil]
        rfl
  two_y d (by rw [← e1]; exact h0)

/-- conj ≠ id. -/
theorem conj_ne_id (h : SameAut (conjD d hd) (idD d hd)) : False :=
  have h0 : NFCl.cl (fD d) (mD d) (nz (addZ (scZ (Int.ofNat 1) [0, -1]) (negZ (scZ (Int.ofNat 1) [0, 1])))) = (RD d).zero :=
    mk_of_zin (fD d) (mD d) _ (zin_peq (fD d) (mD d) _ _ (fun i => (cf_nz _ i).symm) h)
  have e1 : nz (addZ (scZ (Int.ofNat 1) [0, -1]) (negZ (scZ (Int.ofNat 1) [0, 1]))) = polyR.neg (polyR.add Y Y) :=
    eqT _ _ fun i => by
      show cf (nz (addZ (scZ (Int.ofNat 1) [0, -1]) (negZ (scZ (Int.ofNat 1) [0, 1])))).1 i
        = cf (ZPRing.neg (ZPRing.add (nz [0, 1]) (nz [0, 1]))).1 i
      rw [cfN, cfA, cf_nz (addZ (scZ (Int.ofNat 1) [0, -1]) (negZ (scZ (Int.ofNat 1) [0, 1]))) i, cf_nz [0, 1] i]
      match i with
      | 0 => rfl
      | 1 => rfl
      | i + 2 =>
        show cf [] i = -(cf [] i + cf [] i)
        rw [cf_nil]
        rfl
  have h1 : (RD d).neg (NFCl.cl (fD d) (mD d) (polyR.add Y Y)) = (RD d).zero := by
    rw [← NFCl.mneg, ← e1]
    exact h0
  two_y d (calc NFCl.cl (fD d) (mD d) (polyR.add Y Y) = (RD d).neg ((RD d).neg (NFCl.cl (fD d) (mD d) (polyR.add Y Y))) := by lib_ring
    _ = (RD d).zero := by
      rw [h1]
      lib_ring)

theorem nodupD : ∀ i k : Nat, ∀ hi : i < [idD d hd, conjD d hd].length, ∀ hk : k < [idD d hd, conjD d hd].length,
    SameAut ([idD d hd, conjD d hd].get ⟨i, hi⟩) ([idD d hd, conjD d hd].get ⟨k, hk⟩) → i = k
  | 0, 0, _, _, _ => rfl
  | 1, 1, _, _, _ => rfl
  | 0, 1, _, _, h => (id_ne_conj d hd h).elim
  | 1, 0, _, _, h => (conj_ne_id d hd h).elim
  | i + 2, _, hi, _, _ => absurd hi (lt2 i)
  | 0, k + 2, _, hk, _ => absurd hk (lt2 k)
  | 1, k + 2, _, hk, _ => absurd hk (lt2 k)

/-- **Gal(ℚ(√d)/ℚ) = {id, conj}**. -/
def galD : GalExt NFQ.nfQ (nfD d hd) (embQD d hd) where
  G := [idD d hd, conjD d hd]
  fix := fun _ _ _ => rfl
  all := fun σ _ => match all_aut d hd σ with
    | Or.inl h => ⟨idD d hd, List.Mem.head _, h⟩
    | Or.inr h => ⟨conjD d hd, List.Mem.tail _ (List.Mem.head _), h⟩
  card := rfl
  nodup := nodupD d hd

end

end QdAut

#print axioms QdAut.mD
#print axioms QdAut.one_ofNat
#print axioms QdAut.nz_cons
#print axioms QdAut.nzf
#print axioms QdAut.nzc
#print axioms QdAut.c2
#print axioms QdAut.c1
#print axioms QdAut.c0
#print axioms QdAut.hcD
#print axioms QdAut.RD
#print axioms QdAut.nozdD
#print axioms QdAut.hy
#print axioms QdAut.rootD
#print axioms QdAut.fac
#print axioms QdAut.idD
#print axioms QdAut.conjD
#print axioms QdAut.zin_of_eq
#print axioms QdAut.same_gen
#print axioms QdAut.all_aut
#print axioms QdAut.embQD
#print axioms QdAut.lt2
#print axioms QdAut.two_y
#print axioms QdAut.id_ne_conj
#print axioms QdAut.conj_ne_id
#print axioms QdAut.nodupD
#print axioms QdAut.galD
