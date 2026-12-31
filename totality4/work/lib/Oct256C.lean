/-
  lib/Oct256C.lean — T46 shared library: octic minus quartic point counts over 𝔽_p (p = 2m+3).

    q4            z⁴ = (z·z)·(z·z)
    oct_minus     for every c:  #{y : (y²)⁴ = c} − #{y : y⁴ = c} = Σ_z [z⁴ = c]·(z/p)        (y ↦ z = y², #{y² = z} = 1 + (z/p))
  (Step (1) of the 256a-split route in lib_shared/REQUESTS.md.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Oct256B

namespace LibOct256C
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt

variable (m : Nat) (hp : Prime1 (k m))

def q4 (z : ZN (k m)) : ZN (k m) := (znR (k m)).mul ((znR (k m)).mul z z) ((znR (k m)).mul z z)

include hp

/-- **#{y⁸ = c} − #{y⁴ = c} = Σ_z [z⁴ = c]·(z/p).** -/
theorem oct_minus (c : ZN (k m)) :
    sum ZK (fun y => indK ZK (decide (q4 m ((znR (k m)).mul y y) = c))) (allZN m)
      = ZK.add (sum ZK (fun y => indK ZK (decide (q4 m y = c))) (allZN m))
        (sum ZK (fun z => ZK.mul (indK ZK (decide (q4 m z = c))) (leg m z)) (allZN m)) := by
  let F := znR (k m)
  have pick : ∀ y, indK ZK (decide (q4 m (F.mul y y) = c))
      = sum ZK (fun z => ZK.mul (indK ZK (decide (z = F.mul y y))) (indK ZK (decide (q4 m z = c)))) (allZN m) := by
    intro y
    rw [pickK ZK (allZN m) (F.mul y y) (onehot_allZN m ZK _) (fun z => indK ZK (decide (q4 m z = c)))]
  rw [sum_ext ZK _ _ pick, sum_swap ZK]
  have inner : ∀ z, sum ZK (fun y => ZK.mul (indK ZK (decide (z = F.mul y y))) (indK ZK (decide (q4 m z = c)))) (allZN m)
      = ZK.add (indK ZK (decide (q4 m z = c))) (ZK.mul (indK ZK (decide (q4 m z = c))) (leg m z)) := by
    intro z
    have hs : ∀ y, ZK.mul (indK ZK (decide (z = F.mul y y))) (indK ZK (decide (q4 m z = c)))
        = ZK.mul (indK ZK (decide (F.mul y y = z))) (indK ZK (decide (q4 m z = c))) := by
      intro y; rw [LibGS.decide_congr (p := z = F.mul y y) (q := F.mul y y = z) Eq.symm Eq.symm]
    rw [sum_ext ZK _ _ hs, ← sum_mul ZK, sqrt_count m hp z]
    show (1 + leg m z) * _ = _ + _ * _; lib_int
  rw [sum_ext ZK _ _ inner, sum_add ZK]

omit hp in
theorem zero_ne_one' : (znR (k m)).zero ≠ (znR (k m)).one := by
  intro e
  apply neg_one_ne m
  rw [← e]; lib_ring

theorem q4_zero (z : ZN (k m)) (h : q4 m z = (znR (k m)).zero) : z = (znR (k m)).zero :=
  LibOct256A.sq_zero m hp z (LibOct256A.sq_zero m hp _ h)

/-- For each t, with s = 1 − t:  Σ_z [z⁴ = t s³]·(z/p) = Σ_w [w⁴ s = t]·(w s/p). -/
theorem fiber_t (t : ZN (k m)) :
    sum ZK (fun z => ZK.mul (indK ZK (decide (q4 m z = (znR (k m)).mul t
        ((znR (k m)).mul ((znR (k m)).mul (sub (znR (k m)) (znR (k m)).one t) (sub (znR (k m)) (znR (k m)).one t)) (sub (znR (k m)) (znR (k m)).one t)))))
      (leg m z)) (allZN m)
    = sum ZK (fun w => ZK.mul (indK ZK (decide ((znR (k m)).mul (q4 m w) (sub (znR (k m)) (znR (k m)).one t) = t)))
      (leg m ((znR (k m)).mul w (sub (znR (k m)) (znR (k m)).one t)))) (allZN m) := by
  let F := znR (k m)
  let sv := sub F F.one t
  show sum ZK (fun z => ZK.mul (indK ZK (decide (q4 m z = F.mul t (F.mul (F.mul sv sv) sv)))) (leg m z)) (allZN m)
    = sum ZK (fun w => ZK.mul (indK ZK (decide (F.mul (q4 m w) sv = t))) (leg m (F.mul w sv))) (allZN m)
  by_cases hs : sv = F.zero
  · have l0 : ∀ z, ZK.mul (indK ZK (decide (q4 m z = F.mul t (F.mul (F.mul sv sv) sv)))) (leg m z) = ZK.zero := by
      intro z
      cases hd : decide (q4 m z = F.mul t (F.mul (F.mul sv sv) sv)) with
      | false => show (0 : Int) * _ = 0; lib_int
      | true =>
        have e := of_decide_eq_true hd
        rw [hs] at e
        have hz := q4_zero m hp z (e.trans (by lib_ring))
        rw [hz, leg_zero]; show (1 : Int) * 0 = 0; lib_int
    have r0 : ∀ w, ZK.mul (indK ZK (decide (F.mul (q4 m w) sv = t))) (leg m (F.mul w sv)) = ZK.zero := by
      intro w
      have e : F.mul w sv = F.zero := by rw [hs]; lib_ring
      rw [e, leg_zero]; show _ * (0 : Int) = 0; lib_int
    rw [sum_ext ZK _ _ l0, sum_ext ZK _ _ r0]
  · obtain ⟨si, hsi⟩ := zp_inv (k m) hp sv hs
    have hb := reindex_bij ZK (allZN m) (onehot_allZN m ZK) (fun w => F.mul w sv) (fun z => F.mul z si)
      (fun z => by show F.mul (F.mul z si) sv = z; lib_lc F [hsi] [z])
      (fun w => by show F.mul (F.mul w sv) si = w; lib_lc F [hsi] [w])
      (fun z => ZK.mul (indK ZK (decide (q4 m z = F.mul t (F.mul (F.mul sv sv) sv)))) (leg m z))
    rw [← hb]
    apply sum_ext ZK
    intro w
    show ZK.mul (indK ZK (decide (q4 m (F.mul w sv) = F.mul t (F.mul (F.mul sv sv) sv)))) _ = _
    rw [LibGS.decide_congr (p := q4 m (F.mul w sv) = F.mul t (F.mul (F.mul sv sv) sv)) (q := F.mul (q4 m w) sv = t)
      (fun e => by
        unfold q4 at e ⊢
        lib_lc F [e, hsi] [F.mul (F.mul si si) si,
          F.neg (F.mul (F.add (F.mul (F.mul sv si) (F.mul sv si)) (F.add (F.mul sv si) F.one))
            (sub F (F.mul (F.mul (F.mul w w) (F.mul w w)) sv) t))])
      (fun e => by
        unfold q4 at e ⊢
        lib_lc F [e] [F.mul (F.mul sv sv) sv])]

/-- For each w:  Σ_t [w⁴(1 − t) = t]·(w(1 − t)/p) = ((w⁵ + w)/p). -/
theorem fiber_w (w : ZN (k m)) :
    sum ZK (fun t => ZK.mul (indK ZK (decide ((znR (k m)).mul (q4 m w) (sub (znR (k m)) (znR (k m)).one t) = t)))
      (leg m ((znR (k m)).mul w (sub (znR (k m)) (znR (k m)).one t)))) (allZN m)
    = leg m ((znR (k m)).add ((znR (k m)).mul w ((znR (k m)).mul ((znR (k m)).mul w w) ((znR (k m)).mul w w))) w) := by
  let F := znR (k m)
  let d := F.add F.one (q4 m w)
  have ew : F.add (F.mul w (F.mul (F.mul w w) (F.mul w w))) w = F.mul w d := by show _ = F.mul w (F.add F.one (q4 m w)); unfold q4; lib_ring
  rw [ew]
  by_cases hd : d = F.zero
  · have z0 : ∀ t, ZK.mul (indK ZK (decide (F.mul (q4 m w) (sub F F.one t) = t))) (leg m (F.mul w (sub F F.one t))) = ZK.zero := by
      intro t
      rw [decide_eq_false (fun e => zero_ne_one' m (by
        have hd' : F.add F.one (q4 m w) = F.zero := hd
        lib_lc F [e, hd'] [F.one, sub F t F.one]))]
      show (0 : Int) * _ = 0; lib_int
    rw [sum_ext ZK _ _ z0, sum_zero ZK, hd, show F.mul w F.zero = F.zero by lib_ring, leg_zero]; rfl
  · obtain ⟨di, hdi⟩ := zp_inv (k m) hp d hd
    have hc : ∀ t, ZK.mul (indK ZK (decide (F.mul (q4 m w) (sub F F.one t) = t))) (leg m (F.mul w (sub F F.one t)))
        = ZK.mul (indK ZK (decide (t = F.mul (q4 m w) di))) (leg m (F.mul w (sub F F.one t))) := by
      intro t
      have hdi' : F.mul (F.add F.one (q4 m w)) di = F.one := hdi
      rw [LibGS.decide_congr (p := F.mul (q4 m w) (sub F F.one t) = t) (q := t = F.mul (q4 m w) di)
        (fun e => by lib_lc F [e, hdi'] [F.neg di, F.neg t])
        (fun e => by rw [e]; lib_lc F [hdi'] [F.neg (q4 m w)])]
    rw [sum_ext ZK _ _ hc, pickK ZK (allZN m) _ (onehot_allZN m ZK _) (fun t => leg m (F.mul w (sub F F.one t)))]
    have e1 : sub F F.one (F.mul (q4 m w) di) = di := by
      have hdi' : F.mul (F.add F.one (q4 m w)) di = F.one := hdi
      lib_lc F [hdi'] [F.neg F.one]
    show leg m (F.mul w (sub F F.one (F.mul (q4 m w) di))) = _
    rw [e1, leg_mul m hp, leg_mul m hp]
    have h1 : leg m d * leg m di = 1 := by
      rw [← leg_mul m hp, hdi, show F.one = F.mul F.one F.one by lib_ring]
      exact leg_sq m hp F.one (fun e => zero_ne_one' m e.symm)
    rw [LibOct256A.leg_eq_of_prod m di d ((show leg m di * leg m d = leg m d * leg m di by lib_int).trans h1)]

/-- **Octic minus quartic counts on t(1 − t)³:**
    Σ_t #{y : y⁸ = t(1−t)³} = Σ_t #{y : y⁴ = t(1−t)³} + Σ_w ((w⁵ + w)/p). -/
theorem curve_diff :
    sum ZK (fun t => sum ZK (fun y => indK ZK (decide (q4 m ((znR (k m)).mul y y) = (znR (k m)).mul t
        ((znR (k m)).mul ((znR (k m)).mul (sub (znR (k m)) (znR (k m)).one t) (sub (znR (k m)) (znR (k m)).one t)) (sub (znR (k m)) (znR (k m)).one t))))) (allZN m)) (allZN m)
    = sum ZK (fun t => sum ZK (fun y => indK ZK (decide (q4 m y = (znR (k m)).mul t
        ((znR (k m)).mul ((znR (k m)).mul (sub (znR (k m)) (znR (k m)).one t) (sub (znR (k m)) (znR (k m)).one t)) (sub (znR (k m)) (znR (k m)).one t))))) (allZN m)) (allZN m)
      + sum ZK (fun w => leg m ((znR (k m)).add ((znR (k m)).mul w ((znR (k m)).mul ((znR (k m)).mul w w) ((znR (k m)).mul w w))) w)) (allZN m) := by
  rw [sum_ext ZK _ _ (fun t => oct_minus m hp _), sum_add ZK, sum_ext ZK _ _ (fun t => fiber_t m hp t)]
  exact congrArg (ZK.add _) ((sum_swap ZK _ _ _).trans (sum_ext ZK _ _ (fun w => fiber_w m hp w) _))

/-- **256a split count:** Σ_t #{y⁸ = t(1−t)³} − Σ_t #{y⁴ = t(1−t)³} = Σ_x ((x³ − 4x² + 2x)/p) + Σ_x ((x³ + 4x² + 2x)/p). -/
theorem curve256 :
    sum ZK (fun t => sum ZK (fun y => indK ZK (decide (q4 m ((znR (k m)).mul y y) = (znR (k m)).mul t
        ((znR (k m)).mul ((znR (k m)).mul (sub (znR (k m)) (znR (k m)).one t) (sub (znR (k m)) (znR (k m)).one t)) (sub (znR (k m)) (znR (k m)).one t))))) (allZN m)) (allZN m)
    = sum ZK (fun t => sum ZK (fun y => indK ZK (decide (q4 m y = (znR (k m)).mul t
        ((znR (k m)).mul ((znR (k m)).mul (sub (znR (k m)) (znR (k m)).one t) (sub (znR (k m)) (znR (k m)).one t)) (sub (znR (k m)) (znR (k m)).one t))))) (allZN m)) (allZN m)
      + (sum ZK (fun x => leg m ((znR (k m)).mul x ((znR (k m)).add (sub (znR (k m)) ((znR (k m)).mul x x)
          ((znR (k m)).mul ((znR (k m)).add ((znR (k m)).add (znR (k m)).one (znR (k m)).one) ((znR (k m)).add (znR (k m)).one (znR (k m)).one)) x))
          ((znR (k m)).add (znR (k m)).one (znR (k m)).one)))) (allZN m)
      + sum ZK (fun x => leg m ((znR (k m)).mul x ((znR (k m)).add ((znR (k m)).add ((znR (k m)).mul x x)
          ((znR (k m)).mul ((znR (k m)).add ((znR (k m)).add (znR (k m)).one (znR (k m)).one) ((znR (k m)).add (znR (k m)).one (znR (k m)).one)) x))
          ((znR (k m)).add (znR (k m)).one (znR (k m)).one)))) (allZN m)) := by
  rw [curve_diff m hp, LibOct256B.w5_sum m hp]

end LibOct256C

#print axioms LibOct256C.oct_minus
#print axioms LibOct256C.fiber_t
#print axioms LibOct256C.fiber_w
#print axioms LibOct256C.curve_diff
#print axioms LibOct256C.curve256

#print axioms LibOct256C.zero_ne_one'
#print axioms LibOct256C.q4_zero
