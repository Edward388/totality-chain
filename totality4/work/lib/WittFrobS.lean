/-
  lib/WittFrobS.lean — T46 shared library: the Frobenius a ↦ a^p of a commutative ring up to equivalence with p ≈ 0
  (lib/CReal's SRing), and the induced ring map φ of its Witt vectors.
    frob_add_s        (a + b)^p ≈ a^p + b^p, from (X + Y)^p − X^p − Y^p ∈ p Z[X, Y] (lib/FrobRing) by evaluation
    frob_mul_s        (a b)^p ≈ a^p b^p
    frobS S hc        a ↦ a^p as a map respecting the operations up to equivalence
    phiS_add, phiS_mul, phiS_neg, phiS_teich      φ = coordinatewise p-th power is a ring map of W(S), φ[a] ≈ [a^p]
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittGhostS
import lib.WittMapS

namespace LibWittFrobS
open DetChain LibRing LibZp LibRingHm LibFrobRing LibFrobTower LibWittAny LibCReal LibSRingEv LibWittSR LibWittMapS
  LibWittGhostS LibFrobLift

variable {T : Type} (S : SRing T) {k : Nat} (hp : Prime1 (k + 1))

/-- The two-variable evaluation a, b. -/
def v2 (a b : T) : Nat → T
  | 0 => a
  | _ + 1 => b

theorem pwS_one : ∀ n, S.eqv (pwS S S.one n) S.one
  | 0 => S.refl _
  | n + 1 => S.trans (S.mul_congr (pwS_one n) (S.refl _)) (S.one_mul _)

include hp in
/-- **(a + b)^p ≈ a^p + b^p when p ≈ 0.** -/
theorem frob_add_s (hc : S.eqv (natS S (k + 2)) S.zero) (a b : T) :
    S.eqv (pwS S (S.add a b) (k + 2)) (S.add (pwS S a (k + 2)) (pwS S b (k + 2))) := by
  let B := tw hp 2
  let φ := evTS S hp (v2 a b) 2
  let x := vr hp 2 0
  let y := vr hp 2 1
  have hx : S.eqv (φ.f x) a := evTS_vr S hp (v2 a b) 2 0 (Nat.zero_lt_succ _)
  have hy : S.eqv (φ.f y) b := evTS_vr S hp (v2 a b) 2 1 (Nat.lt_succ_self _)
  obtain ⟨t, ht⟩ := frob_add_div B.K k hp x y
  have e : pw B.K (B.K.add x y) (k + 2) =
      B.K.add (B.K.add (pw B.K x (k + 2)) (pw B.K y (k + 2))) (B.K.mul (castN B.K (k + 2)) t) := by
    have e0 : pw B.K (B.K.add x y) (k + 2) =
        B.K.add (B.K.add (pw B.K x (k + 2)) (pw B.K y (k + 2)))
          (sub B.K (pw B.K (B.K.add x y) (k + 2)) (B.K.add (pw B.K x (k + 2)) (pw B.K y (k + 2)))) := by
      generalize pw B.K (B.K.add x y) (k + 2) = u; unfold sub; lib_ring
    rw [e0, ht]
    show _ = B.K.add _ (B.K.mul (castN B.K (k + 2)) t)
    generalize castN B.K (k + 2) = c
    show B.K.add _ (B.K.mul (B.K.mul B.K.one c) t) = _
    generalize B.K.add (pw B.K x (k + 2)) (pw B.K y (k + 2)) = w; lib_ring
  have h1 : S.eqv (pwS S (S.add a b) (k + 2)) (φ.f (pw B.K (B.K.add x y) (k + 2))) :=
    S.symm (S.trans (shm_pw S φ _ _) (pwS_congr S (S.trans (φ.add _ _) (S.add_congr hx hy)) _))
  refine S.trans h1 ?_
  rw [e]
  refine S.trans (φ.add _ _) (S.trans (S.add_congr (φ.add _ _) (S.trans (φ.mul _ _) (S.trans
    (S.mul_congr (S.trans (shm_castN S φ (k + 2)) hc) (S.refl _)) (zero_mul_s S _)))) ?_)
  refine S.trans (add_zero_s S _) (S.add_congr (S.trans (shm_pw S φ _ _) (pwS_congr S hx _))
    (S.trans (shm_pw S φ _ _) (pwS_congr S hy _)))

include hp in
/-- **(a b)^p ≈ a^p b^p.** -/
theorem frob_mul_s (a b : T) : ∀ n, S.eqv (pwS S (S.mul a b) n) (S.mul (pwS S a n) (pwS S b n)) := by
  intro n
  let B := tw hp 2
  let φ := evTS S hp (v2 a b) 2
  let x := vr hp 2 0
  let y := vr hp 2 1
  have hx : S.eqv (φ.f x) a := evTS_vr S hp (v2 a b) 2 0 (Nat.zero_lt_succ _)
  have hy : S.eqv (φ.f y) b := evTS_vr S hp (v2 a b) 2 1 (Nat.lt_succ_self _)
  have h1 : S.eqv (pwS S (S.mul a b) n) (φ.f (pw B.K (B.K.mul x y) n)) :=
    S.symm (S.trans (shm_pw S φ _ _) (pwS_congr S (S.trans (φ.mul _ _) (S.mul_congr hx hy)) _))
  refine S.trans h1 ?_
  rw [LibEuler.mul_pw_r B.K x y n]
  exact S.trans (φ.mul _ _) (S.mul_congr (S.trans (shm_pw S φ _ _) (pwS_congr S hx _))
    (S.trans (shm_pw S φ _ _) (pwS_congr S hy _)))

/-- **a ↦ a^p respects the operations when p ≈ 0.** -/
def frobS (hc : S.eqv (natS S (k + 2)) S.zero) : SSHm S S where
  f a := pwS S a (k + 2)
  congr h := pwS_congr S h _
  add a b := frob_add_s S hp hc a b
  mul a b := frob_mul_s S hp a b (k + 2)
  one := pwS_one S (k + 2)
  zero := mul_zero_s S _

variable (hc : S.eqv (natS S (k + 2)) S.zero)

include hc in
theorem phiS_add (a b : Nat → T) (n : Nat) :
    S.eqv (pwS S (wadd_s hp S a b n) (k + 2)) (wadd_s hp S (fun i => pwS S (a i) (k + 2)) (fun i => pwS S (b i) (k + 2)) n) :=
  map_add_s hp S S (frobS S hp hc) a b n

include hc in
theorem phiS_mul (a b : Nat → T) (n : Nat) :
    S.eqv (pwS S (wmul_s hp S a b n) (k + 2)) (wmul_s hp S (fun i => pwS S (a i) (k + 2)) (fun i => pwS S (b i) (k + 2)) n) :=
  map_mul_s hp S S (frobS S hp hc) a b n

include hc in
theorem phiS_neg (a : Nat → T) (n : Nat) :
    S.eqv (pwS S (wneg_s hp S a n) (k + 2)) (wneg_s hp S (fun i => pwS S (a i) (k + 2)) n) :=
  map_neg_s hp S S (frobS S hp hc) a n

theorem phiS_teich (a : T) : ∀ n, S.eqv (pwS S (teich_s S a n) (k + 2)) (teich_s S (pwS S a (k + 2)) n)
  | 0 => S.refl _
  | _ + 1 => mul_zero_s S _

end LibWittFrobS

#print axioms LibWittFrobS.v2
#print axioms LibWittFrobS.pwS_one
#print axioms LibWittFrobS.frob_add_s
#print axioms LibWittFrobS.frob_mul_s
#print axioms LibWittFrobS.frobS
#print axioms LibWittFrobS.phiS_add
#print axioms LibWittFrobS.phiS_mul
#print axioms LibWittFrobS.phiS_neg
#print axioms LibWittFrobS.phiS_teich
