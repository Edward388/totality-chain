/-
  lib/SymCount.lean — T46 shared library (G1820–G1824, G1736): counting the fibres of the ℓ-th power residue symbol
  in a finite field (LibKumTower.FFData, |K^×| = ℓE, ℓ = n + 2, w of order ℓ).

    ker_list        ∃ duplicate-free L, |L| = E, x ∈ L ⇔ (x ≠ 0 ∧ x^E = 1)
    ker_pow         the same list is exactly the nonzero ℓ-th powers
    fiber_list      ∀ j, ∃ duplicate-free L, |L| = E, x ∈ L ⇔ (x ≠ 0 ∧ x^E = w^j)
    roots_list      [w^0, …, w^(ℓ−1)]: duplicate-free, length ℓ, y ∈ it ⇔ y^ℓ = 1
    pow_fiber_list  z ≠ 0: [z w^j]: duplicate-free, length ℓ, y ∈ it ⇔ y^ℓ = z^ℓ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymSurj
import lib.SymFiber
import lib.DLog
import lib.FFInst

namespace LibSymCount
open DetChain LibRing LibMod LibKumTower LibKumUnits LibSum LibPoly LibDist LibOrd

variable {T : Type} (G : FFData T) (n E : Nat) (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E)

theorem mem_map_inv {A B : Type} (f : A → B) {y : B} : ∀ {l : List A}, y ∈ l.map f → ∃ a, a ∈ l ∧ f a = y :=
  fun h => match LibDist.mem_map' h with
    | ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩

include hU in
/-- **The kernel of the symbol has exactly E elements.** -/
theorem ker_list : ∃ L : List T, Dist L ∧ L.length = E ∧ ∀ x, x ∈ L ↔ (x ≠ G.K.zero ∧ pw G.K x E = G.K.one) := by
  letI := G.dec
  obtain ⟨g, hg, ho, _⟩ := LibSymCrit.ff_prim_root G
  have hgK : pw G.K g ((n + 2) * E) = G.K.one := by
    rw [← hU]; exact (LibPrimRoot.pw_eq G.K g _).symm.trans ho.2.1
  rw [hU] at ho
  let f : Nat → T := fun a => pw G.K g ((n + 2) * a)
  have hE0 : 0 < E := by
    cases E with
    | zero => exact absurd ho.1 (Nat.lt_irrefl 0)
    | succ e => exact Nat.succ_pos e
  have hlt : ∀ a, a < E → (n + 2) * a < (n + 2) * E := fun a ha => by
    rw [Nat.mul_comm (n + 2) a, Nat.mul_comm (n + 2) E]; exact LibEulerEll.lt_mul_r a E ha (n + 2) (Nat.succ_pos _)
  refine ⟨(rng E).map f, dist_map f (rng E) (LibGaussTwo.dist_rng E) (fun a b ha hb e => ?_),
    by rw [LibFieldSym.len_map, LibGaussTwo2.len_rng'], fun x => ⟨fun hx => ?_, fun ⟨hx, h⟩ => ?_⟩⟩
  · have := LibDLog.pw_inj G.K G.nozd hg ho (hlt a (LibBinom.mem_rng ha)) (hlt b (LibBinom.mem_rng hb)) e
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (n + 1)) this
  · obtain ⟨a, _, rfl⟩ := mem_map_inv f hx
    refine ⟨LibSymSurj.pw_ne_zero G g hg _, ?_⟩
    show pw G.K (pw G.K g ((n + 2) * a)) E = G.K.one
    rw [← LibEuler.pw_mul_r, show (n + 2) * a * E = (n + 2) * E * a by lib_nat, LibEuler.pw_mul_r, hgK]
    exact LibFermat.pw_one G.K a
  · have ho' : IsOrd (LibSum.toSemi G.K) g (erase G.dec G.K.zero G.els).length := by rw [hU]; exact ho
    obtain ⟨a, ha⟩ := (LibSymSurj.sym_triv_gen G n E hU g hg ho' x hx).1 h
    have hs := spec E a
    have hr := md_lt hE0 a
    generalize md E a = r at hs hr
    generalize dv E a = c at hs
    have e : x = f r := by
      rw [ha, hs, show (n + 2) * (E * c + r) = (n + 2) * E * c + (n + 2) * r by lib_nat, LibEuler.pw_add_r,
        LibEuler.pw_mul_r, hgK, LibFermat.pw_one]
      show G.K.mul G.K.one (pw G.K g ((n + 2) * r)) = pw G.K g ((n + 2) * r); lib_ring
    rw [e]; exact LibWeierCount.mem_map_of f (LibFFInst.mem_rng_of E r hr)

include hU in
/-- **Kernel = ℓ-th powers.** -/
theorem ker_pow (x : T) (hx : x ≠ G.K.zero) : pw G.K x E = G.K.one ↔ ∃ y, x = pw G.K y (n + 2) :=
  LibSymCrit.sym_triv_crit G n E hU x hx

include hU in
/-- **Every fibre of the symbol has exactly E elements.** -/
theorem fiber_list (w : T) (hw : pw G.K w (n + 2) = G.K.one) (j : Nat) :
    ∃ L : List T, Dist L ∧ L.length = E ∧ ∀ x, x ∈ L ↔ (x ≠ G.K.zero ∧ pw G.K x E = pw G.K w j) := by
  letI := G.dec
  obtain ⟨L, hd, hl, hm⟩ := ker_list G n E hU
  obtain ⟨c, hc, hcE⟩ := LibSymSurj.sym_surj G n E hU w hw j
  obtain ⟨c', hcc⟩ := LibSymFiber.ff_inv G c hc
  have hc'0 : c' ≠ G.K.zero := fun h => G.one_ne (by rw [← hcc, h]; lib_ring)
  have hc1 : G.K.mul (pw G.K c E) (pw G.K c' E) = G.K.one := by rw [← LibEuler.mul_pw_r, hcc]; exact LibFermat.pw_one G.K E
  refine ⟨L.map (G.K.mul c), dist_map _ L hd (fun a b _ _ e => ?_), by rw [LibFieldSym.len_map, hl], fun x => ⟨fun hx => ?_, fun ⟨hx, h⟩ => ?_⟩⟩
  · rw [show a = G.K.mul c' (G.K.mul c a) by rw [show G.K.mul c' (G.K.mul c a) = G.K.mul (G.K.mul c c') a by lib_ring, hcc]; lib_ring,
      e, show G.K.mul c' (G.K.mul c b) = G.K.mul (G.K.mul c c') b by lib_ring, hcc]; lib_ring
  · obtain ⟨a, ha, rfl⟩ := mem_map_inv _ hx
    obtain ⟨ha0, haE⟩ := (hm a).1 ha
    refine ⟨fun h0 => ?_, by rw [LibEuler.mul_pw_r, haE, hcE]; lib_ring⟩
    cases G.nozd _ _ h0 with
    | inl h1 => exact hc h1
    | inr h2 => exact ha0 h2
  · have hy : G.K.mul c' x ∈ L := (hm _).2 ⟨fun h0 => by
        cases G.nozd _ _ h0 with
        | inl h1 => exact hc'0 h1
        | inr h2 => exact hx h2,
      by rw [LibEuler.mul_pw_r, h, ← hcE, show G.K.mul (pw G.K c' E) (pw G.K c E) = G.K.mul (pw G.K c E) (pw G.K c' E) by lib_ring, hc1]⟩
    have e : x = G.K.mul c (G.K.mul c' x) := by
      rw [show G.K.mul c (G.K.mul c' x) = G.K.mul (G.K.mul c c') x by lib_ring, hcc]; lib_ring
    rw [e]; exact LibWeierCount.mem_map_of _ hy

/-- **The ℓ-th roots of unity.** -/
theorem roots_list (w : T) (hw : pw G.K w (n + 2) = G.K.one) (ho : ∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one) :
    Dist ((rng (n + 2)).map (pw G.K w)) ∧ ((rng (n + 2)).map (pw G.K w)).length = n + 2 ∧
      ∀ y, y ∈ (rng (n + 2)).map (pw G.K w) ↔ pw G.K y (n + 2) = G.K.one := by
  letI := G.dec
  refine ⟨LibFieldSym.dist_pow_w G.K G.nozd n w hw ho G.one_ne, by rw [LibFieldSym.len_map, LibGaussTwo2.len_rng'],
    fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨j, _, rfl⟩ := mem_map_inv _ hy
    rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, hw]; exact LibFermat.pw_one G.K j
  · obtain ⟨j, hj, e⟩ := LibFieldSym.field_roots G.K G.nozd n w hw ho G.one_ne y hy
    rw [e]; exact LibWeierCount.mem_map_of _ (LibFFInst.mem_rng_of _ j hj)

/-- **x ↦ x^ℓ is ℓ-to-one.** -/
theorem pow_fiber_list (w : T) (hw : pw G.K w (n + 2) = G.K.one) (ho : ∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one)
    (z : T) (hz : z ≠ G.K.zero) :
    Dist ((rng (n + 2)).map (fun j => G.K.mul z (pw G.K w j))) ∧ ((rng (n + 2)).map (fun j => G.K.mul z (pw G.K w j))).length = n + 2 ∧
      ∀ y, y ∈ (rng (n + 2)).map (fun j => G.K.mul z (pw G.K w j)) ↔ pw G.K y (n + 2) = pw G.K z (n + 2) := by
  letI := G.dec
  obtain ⟨z', hzz⟩ := LibSymFiber.ff_inv G z hz
  refine ⟨dist_map _ (rng (n + 2)) (LibGaussTwo.dist_rng _) (fun a b ha hb e => ?_),
    by rw [LibFieldSym.len_map, LibGaussTwo2.len_rng'], fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have e' : pw G.K w a = pw G.K w b := by
      rw [show pw G.K w a = G.K.mul z' (G.K.mul z (pw G.K w a)) by
          rw [show G.K.mul z' (G.K.mul z (pw G.K w a)) = G.K.mul (G.K.mul z z') (pw G.K w a) by lib_ring, hzz]; lib_ring,
        e, show G.K.mul z' (G.K.mul z (pw G.K w b)) = G.K.mul (G.K.mul z z') (pw G.K w b) by lib_ring, hzz]; lib_ring
    exact LibFieldSym.w_inj G.K G.nozd n w hw ho G.one_ne a b (LibBinom.mem_rng ha) (LibBinom.mem_rng hb) e'
  · obtain ⟨j, hj, rfl⟩ := mem_map_inv _ hy
    exact (LibSymFiber.pow_fiber G n w hw ho _ z hz).2 ⟨j, LibBinom.mem_rng hj, rfl⟩
  · obtain ⟨j, hj, e⟩ := (LibSymFiber.pow_fiber G n w hw ho y z hz).1 hy
    rw [e]; exact LibWeierCount.mem_map_of (fun j => G.K.mul z (pw G.K w j)) (LibFFInst.mem_rng_of _ j hj)

end LibSymCount

#print axioms LibSymCount.mem_map_inv
#print axioms LibSymCount.ker_list
#print axioms LibSymCount.ker_pow
#print axioms LibSymCount.fiber_list
#print axioms LibSymCount.roots_list
#print axioms LibSymCount.pow_fiber_list
