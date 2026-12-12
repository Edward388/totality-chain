/-
  lib/SymCrit.lean — T46 shared library (G1755–G1759): the ℓ-th power residue symbol in a finite field
  (LibKumTower.FFData, U = K^× with |U| = ℓE, ℓ = n + 2).

    ff_prim_root     ∃ g of order |U|, and every x ≠ 0 is a power of g
    sym_pow_ell      x ≠ 0 ⇒ (x^ℓ)^E = 1
    sym_triv_crit    x ≠ 0: x^E = 1 ⇔ x is an ℓ-th power  (Euler's criterion in K)
    sym_exp_unique   x^E = w^i = w^j, i, j < ℓ ⇒ i = j
    sym_exp_sum      w^s = 1 ⇒ ℓ ∣ s
    sym_rat_ff       p ≢ 1 (mod ℓ), castZ a ≠ 0 ⇒ castZ(a)^E = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FieldSym
import lib.EulerEll
import lib.PrimRoot
import lib.PrimGen
import lib.RatSym

namespace LibSymCrit
open DetChain LibRing LibMod LibOrd LibKumTower LibKumUnits LibHeckeHom

variable {T : Type} (G : FFData T)

/-- **Primitive root of a finite field.** -/
theorem ff_prim_root : ∃ g, g ≠ G.K.zero ∧ IsOrd (LibSum.toSemi G.K) g (erase G.dec G.K.zero G.els).length ∧
    ∀ x, x ≠ G.K.zero → ∃ j, j < (erase G.dec G.K.zero G.els).length ∧ pw G.K g j = x := by
  letI := G.dec
  have hall : ∀ x, x ≠ G.K.zero → x ∈ erase G.dec G.K.zero G.els := fun x hx => mem_erase G.dec G.K.zero hx (G.comp x)
  obtain ⟨g, _, ho⟩ := LibPrimRoot.prim_root G.K G.nozd G.one_ne _ (dist_erase G.dec G.K.zero G.dist) hall G.fer
  have hg := LibPrimRoot.ne_zero_of_ord G.K ho G.one_ne
  exact ⟨g, hg, ho, fun x hx => LibPrimGen.gen_all G.K G.nozd hg ho _ rfl hall x hx⟩

theorem fer' (x : T) (hx : x ≠ G.K.zero) : pw G.K x (erase G.dec G.K.zero G.els).length = G.K.one := by
  letI := G.dec; exact G.fer x (mem_erase G.dec G.K.zero hx (G.comp x))

variable (n E : Nat) (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E)

include hU in
/-- **(x^ℓ)^E = 1.** -/
theorem sym_pow_ell (x : T) (hx : x ≠ G.K.zero) : pw G.K (pw G.K x (n + 2)) E = G.K.one := by
  rw [← LibEuler.pw_mul_r, ← hU]; exact fer' G x hx

include hU in
/-- **Euler's criterion in a finite field: x^E = 1 ⇔ x = y^ℓ.** -/
theorem sym_triv_crit (x : T) (hx : x ≠ G.K.zero) :
    pw G.K x E = G.K.one ↔ ∃ y, x = pw G.K y (n + 2) := by
  letI := G.dec
  refine ⟨fun h => ?_, fun ⟨y, hy⟩ => ?_⟩
  · obtain ⟨g, _, ho, hgen⟩ := ff_prim_root G
    rw [hU] at ho hgen
    obtain ⟨j, _, hj⟩ := hgen x hx
    have hgK : pw G.K g ((n + 2) * E) = G.K.one := (LibPrimRoot.pw_eq G.K g _).symm.trans ho.2.1
    have hs := spec (n + 2) j
    have hr := md_lt (Nat.succ_pos (n + 1)) j
    generalize md (n + 2) j = r at hs hr
    generalize dv (n + 2) j = a at hs
    have hE0 : 0 < E := by
      cases E with
      | zero => exact absurd ho.1 (Nat.lt_irrefl 0)
      | succ e => exact Nat.succ_pos e
    have hxE : pw G.K g (r * E) = G.K.one := by
      have ex : ((n + 2) * a + r) * E = (n + 2) * E * a + r * E := by lib_nat
      rw [← hj, hs, ← LibEuler.pw_mul_r, ex, LibEuler.pw_add_r, LibEuler.pw_mul_r, hgK, LibFermat.pw_one] at h
      rw [← h]; show _ = G.K.mul G.K.one _; generalize pw G.K g (r * E) = u; lib_ring
    cases r with
    | zero => exact ⟨pw G.K g a, by rw [← hj, hs, show (n + 2) * a + 0 = (n + 2) * a from rfl, Nat.mul_comm, LibEuler.pw_mul_r]⟩
    | succ r' =>
      have hlt : (r' + 1) * E < (n + 2) * E := LibEulerEll.lt_mul_r (r' + 1) (n + 2) hr E hE0
      have hpos : 0 < (r' + 1) * E := by
        rw [Nat.succ_mul]; exact Nat.lt_of_lt_of_le hE0 (Nat.le_add_left E (r' * E))
      exact absurd ((LibPrimRoot.pw_eq G.K g _).trans hxE) (ho.2.2 _ hpos hlt)
  · have hy0 : y ≠ G.K.zero := fun h => hx (by
      rw [hy, h]; show G.K.mul (pw G.K G.K.zero (n + 1)) G.K.zero = G.K.zero; generalize pw G.K G.K.zero (n + 1) = u; lib_ring)
    rw [hy]; exact sym_pow_ell G n E hU y hy0

/-- **The symbol exponent is unique.** -/
theorem sym_exp_unique (w x : T) (hw : pw G.K w (n + 2) = G.K.one) (ho : ∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one)
    (i j : Nat) (hi : i < n + 2) (hj : j < n + 2) (h1 : pw G.K x E = pw G.K w i) (h2 : pw G.K x E = pw G.K w j) : i = j :=
  LibFieldSym.w_inj G.K G.nozd n w hw ho G.one_ne i j hi hj (h1.symm.trans h2)

/-- **w^s = 1 ⇒ ℓ ∣ s.** -/
theorem sym_exp_sum (w : T) (hw : pw G.K w (n + 2) = G.K.one) (ho : ∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one)
    (s : Nat) (h : pw G.K w s = G.K.one) : ∃ c, s = (n + 2) * c := by
  have hs := spec (n + 2) s
  have hr := md_lt (Nat.succ_pos (n + 1)) s
  generalize md (n + 2) s = r at hs hr
  generalize dv (n + 2) s = a at hs
  refine ⟨a, ?_⟩
  cases r with
  | zero => exact hs
  | succ r' =>
    exfalso
    rw [hs, LibEuler.pw_add_r, LibEuler.pw_mul_r, hw, LibFermat.pw_one] at h
    exact ho (r' + 1) (Nat.succ_pos r') hr (by rw [← h]; lib_ring)

include hU in
/-- **Rational integers at p ≢ 1 (mod ℓ): castZ(a)^E = 1.** -/
theorem sym_rat_ff (hl : LibPrimePow.Prime (n + 2)) (hq1 : ∀ c, G.p1 ≠ c * (n + 2)) (a : Int) (ha : castZ G.K a ≠ G.K.zero) :
    pw G.K (castZ G.K a) E = G.K.one := by
  have hz := castZ_hom G.K
  have h1 : 1 ≤ G.p1 := by
    cases h : G.p1 with
    | zero =>
      have e := G.hch; rw [h] at e
      exact absurd (show G.K.one = G.K.zero from by rw [← e]; show G.K.one = G.K.add G.K.one G.K.zero; lib_ring) G.one_ne
    | succ q => exact Nat.succ_le_succ (Nat.zero_le q)
  have hE : (G.p1 + 1) ^ G.e = 1 + (n + 2) * E := by rw [← G.hQ, hU, Nat.add_comm]
  have ha' : ∀ c : Int, a ≠ LibInt.intR.mul c (Int.ofNat (G.p1 + 1)) := fun c e => ha (by
    rw [e, hz.2.2.2, show castZ G.K (Int.ofNat (G.p1 + 1)) = castN G.K (G.p1 + 1) from rfl, G.hch]
    generalize castZ G.K c = u; lib_ring)
  obtain ⟨c, hc⟩ := LibRatSym.rat_sym_int n hl G.p1 h1 G.hp G.e E hE hq1 a ha'
  rw [← LibFrobCyc.hom_pw LibInt.intR G.K _ hz, hc, hz.2.2.1, hz.2.2.2, hz.2.1,
    show castZ G.K (Int.ofNat (G.p1 + 1)) = castN G.K (G.p1 + 1) from rfl, G.hch]
  lib_ring

end LibSymCrit

#print axioms LibSymCrit.ff_prim_root
#print axioms LibSymCrit.fer'
#print axioms LibSymCrit.sym_pow_ell
#print axioms LibSymCrit.sym_triv_crit
#print axioms LibSymCrit.sym_exp_unique
#print axioms LibSymCrit.sym_exp_sum
#print axioms LibSymCrit.sym_rat_ff
