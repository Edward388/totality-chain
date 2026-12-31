/-
  lib/FFInst.lean — T46 shared library, cycle 65: 𝔽_p and 𝔽_{p²} as general finite-field data (so FFSum/FFPoly apply directly).

  p = 2m + 3 prime:
    mem_allZN, dist_allZN               full list of 𝔽_p (duplicate-free, all elements)
    coeff_top_Fp                        Σ_{x∈𝔽_p} f(x) = −[x^(p−1)] f        (|f| = p)
    mem_allQ                            every pair is in the full list of 𝔽_{p²} = 𝔽_p[√n]
    coeff_top_Fp2                       n non-square ⇒ Σ_{x∈𝔽_{p²}} f(x) = −[x^(p²−1)] f   (|f| = p²)
  ("coefficient of x^(q−1)" of LANGLANDS_LOG over 𝔽_{p²}.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FFPoly
import lib.Fp2Fermat

namespace LibFFInst
open DetChain LibRing LibSum LibSemi LibPoly LibLegSum LibDist LibFFSum LibFFPoly LibMod LibZp LibEulerCrit

section Lists
variable {A B : Type}

theorem mem_app_l {x : A} : ∀ {l : List A} (m : List A), x ∈ l → x ∈ l ++ m
  | [], _, h => nomatch h
  | a :: l, m, h => by
    cases h with
    | head => exact .head _
    | tail _ h' => exact .tail a (mem_app_l m h')

theorem mem_app_r {x : A} : ∀ (l : List A) {m : List A}, x ∈ m → x ∈ l ++ m
  | [], _, h => h
  | a :: l, _, h => .tail a (mem_app_r l h)

theorem mem_map_of (f : A → B) {x : A} : ∀ {l : List A}, x ∈ l → f x ∈ l.map f
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact .head _
    | tail _ h' => exact .tail (f a) (mem_map_of f h')

theorem mem_rng_of : ∀ (n v : Nat), v < n → v ∈ rng n
  | 0, v, hv => absurd hv (Nat.not_lt_zero v)
  | n + 1, v, hv => by
    show v ∈ rng n ++ [n]
    cases Nat.lt_or_ge v n with
    | inl hlt => exact mem_app_l _ (mem_rng_of n v hlt)
    | inr hge => rw [Nat.le_antisymm (Nat.le_of_lt_succ hv) hge]; exact mem_app_r _ (.head _)

theorem mem_join_map {a b : A} (l : List A) (hb : b ∈ l) : ∀ (ls : List A), a ∈ ls →
    (a, b) ∈ LibBurnside.join (ls.map (fun x => l.map (fun y => (x, y))))
  | [], ha => nomatch ha
  | c :: ls, ha => by
    show (a, b) ∈ (l.map (fun y => (c, y))) ++ LibBurnside.join (ls.map (fun x => l.map (fun y => (x, y))))
    cases ha with
    | head => exact mem_app_l _ (mem_map_of (fun y => (a, y)) hb)
    | tail _ ha' => exact mem_app_r _ (mem_join_map l hb ls ha')

theorem mem_prodL {a b : A} (l : List A) (ha : a ∈ l) (hb : b ∈ l) : (a, b) ∈ LibJac.prodL l :=
  mem_join_map l hb l ha

end Lists

variable (m : Nat) (hp : Prime1 (k m))

theorem mem_allZN (x : ZN (k m)) : x ∈ allZN m := by
  unfold allZN
  have := mem_map_of (mk (k m)) (mem_rng_of (k m + 1) x.val x.property)
  rw [mk_val] at this
  exact this

theorem dist_allZN : Dist (allZN m) := onehot_dist (allZN m) (onehot_allZN m natS)

theorem castN_p_zero : castN (znR (k m)) (k m + 1) = (znR (k m)).zero :=
  eq_zero_of_val (k m) ((LibFermat.castN_val (k m) (k m + 1)).trans (md_zero_of_dvd (pos (k m)) (LibGcd.dvd_refl' _)))

include hp in
/-- **𝔽_p:** |f| = p ⇒ Σ_x f(x) = −[x^(p−1)] f. -/
theorem coeff_top_Fp (f : List (ZN (k m))) (hf : f.length = (2 * m + 1) + 2) :
    sum (toSemi (znR (k m))) (fun x => ev (znR (k m)) f x) (allZN m) = (znR (k m)).neg (coeff (znR (k m)) f (2 * m + 1 + 1)) :=
  coeff_top (znR (k m)) (zp_noZD (k m) hp) (LibCubicCrit.one_ne_zero' m) (allZN m) (dist_allZN m) (mem_allZN m) (2 * m + 1)
    (by rw [LibJac.len_allZN m]; show 2 * (m + 1) + 1 = 2 * m + 1 + 2; lib_nat)
    (fun x hx => LibFermat.fermat_unit (k m) hp x hx) (castN_p_zero m) f hf

theorem mem_allQ (x : ZN (k m) × ZN (k m)) : x ∈ LibFp2.allQ m := mem_prodL _ (mem_allZN m x.1) (mem_allZN m x.2)

variable (n : ZN (k m)) (hn : ∀ b, (znR (k m)).mul b b ≠ n)

include hp hn in
/-- **𝔽_{p²}:** |f| = p² ⇒ Σ_{x∈𝔽_{p²}} f(x) = −[x^(p²−1)] f. -/
theorem coeff_top_Fp2 (f : List (ZN (k m) × ZN (k m))) (hf : f.length = (4 * m * m + 12 * m + 7) + 2) :
    sum (toSemi (LibQuad.qR (znR (k m)) n)) (fun x => ev (LibQuad.qR (znR (k m)) n) f x) (LibFp2.allQ m)
      = (LibQuad.qR (znR (k m)) n).neg (coeff (LibQuad.qR (znR (k m)) n) f (4 * m * m + 12 * m + 7 + 1)) := by
  let F := znR (k m)
  let Q := LibQuad.qR F n
  have hsq : (k m + 1) * (k m + 1) = (4 * m * m + 12 * m + 7) + 2 := by show (2 * (m + 1) + 1) * (2 * (m + 1) + 1) = _; lib_nat
  have h10 : Q.one ≠ Q.zero := fun e => LibCubicCrit.one_ne_zero' m (congrArg Prod.fst e)
  have hq : castN Q ((4 * m * m + 12 * m + 7) + 2) = Q.zero := by
    rw [← hsq, LibQuad.castN_q, LibFrob.castN_mul, castN_p_zero m]
    apply LibQuad.pext
    · show F.mul F.zero F.zero = F.zero; lib_ring
    · rfl
  exact coeff_top Q (LibFp2.q_noZD m hp n hn) h10 (LibFp2.allQ m) (LibFp2.dist_allQ m) (mem_allQ m) (4 * m * m + 12 * m + 7)
    (by rw [LibFp2.len_allQ m, hsq])
    (fun x hx => LibFp2F.fermat_q_unit m hp n hn x hx _ (by rw [hsq]))
    hq f hf

end LibFFInst

#print axioms LibFFInst.mem_allZN
#print axioms LibFFInst.coeff_top_Fp
#print axioms LibFFInst.mem_allQ
#print axioms LibFFInst.coeff_top_Fp2

#print axioms LibFFInst.mem_app_l
#print axioms LibFFInst.mem_app_r
#print axioms LibFFInst.mem_map_of
#print axioms LibFFInst.mem_rng_of
#print axioms LibFFInst.mem_join_map
#print axioms LibFFInst.mem_prodL
#print axioms LibFFInst.dist_allZN
#print axioms LibFFInst.castN_p_zero
