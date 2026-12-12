/-
  lib/NormMul.lean — T46 shared library: the matrix Horner scheme is a ring map, so norms are multiplicative
  (agent1 Trager norms N(gh) = N(g) N(h)).
  evM n M g = g(M) (DetEigOps: evM [] = 0, evM (c :: g) = c I + M · evM g). Entries i < n:
    mmul_add_l, mmul_scal_l, mmul_zero_l   left distributivity, scalars, zero
    evM_add       (g + h)(M) = g(M) + h(M)
    evM_mulC      (c g)(M) = c g(M)
    evM_mul       (g h)(M) = g(M) h(M)
    norm_mul      det (g h)(M) = det g(M) · det h(M)
    norm_mul_dvd  M v = γ v, v_0 = 1 ⇒ g(γ) h(γ) ∣ det g(M) · det h(M)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormDvd
import lib.DetMul

namespace LibNormMul
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPoly LibDetTrick LibAdj LibDetEigOps

variable {R : Type} (K : CRing R) (n : Nat)

theorem mmul_add_l (A B C : Nat → Nat → R) (i k : Nat) :
    mmul (toSemi K) n (fun a b => K.add (A a b) (B a b)) C i k
      = K.add (mmul (toSemi K) n A C i k) (mmul (toSemi K) n B C i k) :=
  (sum_ext (toSemi K) _ (fun j => K.add (K.mul (A i j) (C j k)) (K.mul (B i j) (C j k))) (fun j => by
    show K.mul (K.add (A i j) (B i j)) (C j k) = _; lib_ring) _).trans (sum_add (toSemi K) _ _ _)

theorem mmul_scal_l (c : R) (A C : Nat → Nat → R) (i k : Nat) :
    mmul (toSemi K) n (fun a b => K.mul c (A a b)) C i k = K.mul c (mmul (toSemi K) n A C i k) :=
  (sum_ext (toSemi K) _ (fun j => K.mul c (K.mul (A i j) (C j k))) (fun j => by
    show K.mul (K.mul c (A i j)) (C j k) = _; lib_ring) _).trans (mul_sum (toSemi K) c _ _).symm

theorem mmul_scal_r (c : R) (A C : Nat → Nat → R) (i k : Nat) :
    mmul (toSemi K) n A (fun a b => K.mul c (C a b)) i k = K.mul c (mmul (toSemi K) n A C i k) :=
  (sum_ext (toSemi K) _ (fun j => K.mul c (K.mul (A i j) (C j k))) (fun j => by
    show K.mul (A i j) (K.mul c (C j k)) = _; lib_ring) _).trans (mul_sum (toSemi K) c _ _).symm

theorem mmul_zero_l (C : Nat → Nat → R) (i k : Nat) :
    mmul (toSemi K) n (fun _ _ => K.zero) C i k = K.zero :=
  (sum_ext (toSemi K) _ (fun _ => K.zero) (fun j => by show K.mul K.zero (C j k) = K.zero; lib_ring) _).trans
    (sum_zero (toSemi K) _)

theorem mmul_add_r' (A B C : Nat → Nat → R) (i k : Nat) :
    mmul (toSemi K) n A (fun a b => K.add (B a b) (C a b)) i k
      = K.add (mmul (toSemi K) n A B i k) (mmul (toSemi K) n A C i k) :=
  (sum_ext (toSemi K) _ (fun j => K.add (K.mul (A i j) (B j k)) (K.mul (A i j) (C j k))) (fun j => by
    show K.mul (A i j) (K.add (B j k) (C j k)) = _; lib_ring) _).trans (sum_add (toSemi K) _ _ _)

/-- **(g + h)(M) = g(M) + h(M).** -/
theorem evM_add (M : Nat → Nat → R) : ∀ (g h : List R) (i k : Nat),
    evM K n M (addP K g h) i k = K.add (evM K n M g i k) (evM K n M h i k)
  | [], h, i, k => by show evM K n M h i k = K.add K.zero _; lib_ring
  | a :: g, [], i, k => by show evM K n M (a :: g) i k = K.add (evM K n M (a :: g) i k) K.zero; lib_ring
  | a :: g, b :: h, i, k => by
    show K.add (K.mul (K.add a b) (idM K i k)) (mmul (toSemi K) n M (evM K n M (addP K g h)) i k)
      = K.add (K.add (K.mul a (idM K i k)) (mmul (toSemi K) n M (evM K n M g) i k))
          (K.add (K.mul b (idM K i k)) (mmul (toSemi K) n M (evM K n M h) i k))
    rw [mmul_congr_r K n M (evM K n M (addP K g h)) (fun x y => K.add (evM K n M g x y) (evM K n M h x y)) i k
      (fun j _ => evM_add M g h j k), mmul_add_r' K n]
    lib_ring

/-- **(c g)(M) = c g(M).** -/
theorem evM_mulC (M : Nat → Nat → R) (c : R) : ∀ (g : List R) (i k : Nat),
    evM K n M (mulC K c g) i k = K.mul c (evM K n M g i k)
  | [], _, _ => by show K.zero = K.mul c K.zero; lib_ring
  | a :: g, i, k => by
    show K.add (K.mul (K.mul c a) (idM K i k)) (mmul (toSemi K) n M (evM K n M (mulC K c g)) i k)
      = K.mul c (K.add (K.mul a (idM K i k)) (mmul (toSemi K) n M (evM K n M g) i k))
    rw [mmul_congr_r K n M (evM K n M (mulC K c g)) (fun x y => K.mul c (evM K n M g x y)) i k
      (fun j _ => evM_mulC M c g j k), mmul_scal_r K n]
    lib_ring

/-- **(g h)(M) = g(M) h(M)** (rows i < n). -/
theorem evM_mul (M : Nat → Nat → R) : ∀ (g h : List R) (i k : Nat), i < n →
    evM K n M (mulP K g h) i k = mmul (toSemi K) n (evM K n M g) (evM K n M h) i k
  | [], h, i, k, _ => (mmul_zero_l K n (evM K n M h) i k).symm
  | a :: g, h, i, k, hi => by
    show evM K n M (addP K (mulC K a h) (K.zero :: mulP K g h)) i k = _
    rw [evM_add, evM_mulC]
    show K.add (K.mul a (evM K n M h i k)) (K.add (K.mul K.zero (idM K i k)) (mmul (toSemi K) n M (evM K n M (mulP K g h)) i k))
      = mmul (toSemi K) n (fun x y => K.add (K.mul a (idM K x y)) (mmul (toSemi K) n M (evM K n M g) x y)) (evM K n M h) i k
    rw [mmul_congr_r K n M (evM K n M (mulP K g h)) (mmul (toSemi K) n (evM K n M g) (evM K n M h)) i k
      (fun j hj => evM_mul M g h j k hj)]
    have e1 := mmul_add_l K n (fun x y => K.mul a (idM K x y)) (mmul (toSemi K) n M (evM K n M g)) (evM K n M h) i k
    have e2 := mmul_scal_l K n a (idM K) (evM K n M h) i k
    have e3 : mmul (toSemi K) n (idM K) (evM K n M h) i k = evM K n M h i k := sum_idM K n (fun j => evM K n M h j k) i hi
    have e4 := LibMat.mmul_assoc (toSemi K) n M (evM K n M g) (evM K n M h) i k
    refine Eq.trans ?_ e1.symm
    rw [e2, e3, e4]
    lib_ring

/-- **Norms are multiplicative: det (g h)(M) = det g(M) · det h(M).** -/
theorem norm_mul (M : Nat → Nat → R) (g h : List R) :
    det K n (evM K n M (mulP K g h)) = K.mul (det K n (evM K n M g)) (det K n (evM K n M h)) := by
  rw [← LibDetMul.det_mul]
  exact det_ext K n _ _ (fun i j hi _ => evM_mul K n M g h i j hi)

/-- **g(γ) h(γ) divides det g(M) · det h(M).** -/
theorem norm_mul_dvd (m : Nat) (M : Nat → Nat → R) (γ : R) (v : Nat → R)
    (hM : ∀ j, j < m + 1 → mv K (m + 1) M v j = K.mul γ (v j)) (h0 : v 0 = K.one) (g h : List R) :
    Exists fun w => K.mul (det K (m + 1) (evM K (m + 1) M g)) (det K (m + 1) (evM K (m + 1) M h))
      = K.mul (K.mul (ev K g γ) (ev K h γ)) w :=
  match LibNormDvd.norm_poly_dvd K m M γ v hM h0 g, LibNormDvd.norm_poly_dvd K m M γ v hM h0 h with
  | ⟨w1, e1⟩, ⟨w2, e2⟩ => ⟨K.mul w1 w2, by rw [e1, e2]; lib_ring⟩

end LibNormMul

#print axioms LibNormMul.mmul_add_l
#print axioms LibNormMul.mmul_scal_l
#print axioms LibNormMul.mmul_scal_r
#print axioms LibNormMul.mmul_zero_l
#print axioms LibNormMul.mmul_add_r'
#print axioms LibNormMul.evM_add
#print axioms LibNormMul.evM_mulC
#print axioms LibNormMul.evM_mul
#print axioms LibNormMul.norm_mul
#print axioms LibNormMul.norm_mul_dvd
