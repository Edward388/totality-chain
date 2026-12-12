/-
  lib/LocIVT1.lean — T46 shared library: estimates for the located intermediate value theorem (agent3 T45C-b5 (R3)).
  A function is given by approximations fa n x (precision n, error eps n); bisection (lib/IVTFun) runs on
  x ↦ fa n x − t. Endpoints a, b are kept unless replaced by a midpoint, so only approximate end conditions
  fa n a ≤ t + eps n, t − eps n ≤ fa n b are needed.
    stG_ends      a_j = a or g(a_j) ≤ 0;  b_j = b or g(b_j) ≥ 0
    stG_width     b_j − a_j = (b − a)/2^j
    loc_upper     fa n a_j ≤ t + eps n
    loc_lower_b   t − eps n ≤ fa n b_j
    loc_lower_a   t − (3 eps n + L (b − a)/2^j) ≤ fa n a_j          (approximate L-Lipschitz bound on [a, b])
  Slope, Lipschitz and cross-precision bounds are only assumed on [a, b].
    loc_two       two points of [a, b] with |fa n x − t|, |fa m y − t| bounded are k-close:
                  k (y − x), k (x − y) ≤ En + Em + Dn + Dm + 3 eps n + 3 eps m  (slope ≥ k, cross-precision bound)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IVTFun

namespace LibLocIVT1
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibIVTRoot LibIVTBound LibGeomCauchy LibIVTFun

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)
  (sgn : R → Bool) (sgn_t : ∀ x, sgn x = true → P.nn x) (sgn_f : ∀ x, sgn x = false → P.nn (K.neg x))

include sgn_t sgn_f in
theorem stG_ends (g : R → R) (a b : R) : ∀ j,
    ((stG K P F sgn g a b j).1 = a ∨ P.nn (K.neg (g (stG K P F sgn g a b j).1))) ∧
      ((stG K P F sgn g a b j).2 = b ∨ P.nn (g (stG K P F sgn g a b j).2))
  | 0 => ⟨Or.inl rfl, Or.inl rfl⟩
  | j + 1 => by
    obtain ⟨ia, ib⟩ := stG_ends g a b j
    show ((stepG K P F sgn g (stG K P F sgn g a b j)).1 = a ∨ P.nn (K.neg (g (stepG K P F sgn g (stG K P F sgn g a b j)).1))) ∧
      ((stepG K P F sgn g (stG K P F sgn g a b j)).2 = b ∨ P.nn (g (stepG K P F sgn g (stG K P F sgn g a b j)).2))
    generalize stG K P F sgn g a b j = p at ia ib
    cases stepG_cases K P F sgn g p with
    | inl h => rw [h.1]; exact ⟨ia, Or.inr (sgn_t _ h.2)⟩
    | inr h => rw [h.1]; exact ⟨Or.inr (sgn_f _ h.2), ib⟩

include h10 in
theorem stG_width (g : R → R) (a b : R) : ∀ j,
    sub K (stG K P F sgn g a b j).2 (stG K P F sgn g a b j).1 = K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) j)
  | 0 => by show sub K b a = K.mul (sub K b a) K.one; lib_ring
  | j + 1 => by
    have id := stG_width g a b j
    show sub K (stepG K P F sgn g (stG K P F sgn g a b j)).2 (stepG K P F sgn g (stG K P F sgn g a b j)).1
      = K.mul (sub K b a) (K.mul (LibGeomCauchy.pw K (hv K P F) j) (hv K P F))
    generalize stG K P F sgn g a b j = p at id
    cases stepG_cases K P F sgn g p with
    | inl h =>
      rw [h.1]; show sub K (mid K P F p.1 p.2) p.1 = _
      rw [mid_left, id]; lib_ring
    | inr h =>
      rw [h.1]; show sub K p.2 (mid K P F p.1 p.2) = _
      rw [mid_right K P F h10, id]; lib_ring

section Loc
variable (fa : Nat → R → R) (eps : Nat → R) (t : R)

/-- The function whose sign is tested at precision n. -/
def gt (n : Nat) : R → R := fun x => sub K (fa n x) t

include sgn_t sgn_f in
theorem loc_upper (n : Nat) (a b : R) (hA : le K P (fa n a) (K.add t (eps n))) (he : P.nn (eps n)) (j : Nat) :
    le K P (fa n (stG K P F sgn (gt K fa t n) a b j).1) (K.add t (eps n)) := by
  cases (stG_ends K P F sgn sgn_t sgn_f (gt K fa t n) a b j).1 with
  | inl h => rw [h]; exact hA
  | inr h =>
    show P.nn (sub K (K.add t (eps n)) (fa n (stG K P F sgn (gt K fa t n) a b j).1))
    have h' : P.nn (K.neg (sub K (fa n (stG K P F sgn (gt K fa t n) a b j).1) t)) := h
    rw [show sub K (K.add t (eps n)) (fa n (stG K P F sgn (gt K fa t n) a b j).1)
      = K.add (K.neg (sub K (fa n (stG K P F sgn (gt K fa t n) a b j).1) t)) (eps n) by unfold sub; lib_ring]
    exact P.nn_add _ _ h' he

include sgn_t sgn_f in
theorem loc_lower_b (n : Nat) (a b : R) (hB : le K P (sub K t (eps n)) (fa n b)) (he : P.nn (eps n)) (j : Nat) :
    le K P (sub K t (eps n)) (fa n (stG K P F sgn (gt K fa t n) a b j).2) := by
  cases (stG_ends K P F sgn sgn_t sgn_f (gt K fa t n) a b j).2 with
  | inl h => rw [h]; exact hB
  | inr h =>
    show P.nn (sub K (fa n (stG K P F sgn (gt K fa t n) a b j).2) (sub K t (eps n)))
    have h' : P.nn (sub K (fa n (stG K P F sgn (gt K fa t n) a b j).2) t) := h
    rw [show sub K (fa n (stG K P F sgn (gt K fa t n) a b j).2) (sub K t (eps n))
      = K.add (sub K (fa n (stG K P F sgn (gt K fa t n) a b j).2) t) (eps n) by unfold sub; lib_ring]
    exact P.nn_add _ _ h' he

include h10 sgn_t sgn_f in
theorem loc_lower_a (L : R) (n : Nat) (a b : R) (hab : le K P a b)
    (hlip : ∀ x y, le K P a x → le K P x y → le K P y b →
      le K P (sub K (fa n y) (fa n x)) (K.add (K.mul L (sub K y x)) (K.add (eps n) (eps n))))
    (hB : le K P (sub K t (eps n)) (fa n b)) (he : P.nn (eps n)) (j : Nat) :
    le K P (sub K t (K.add (K.add (eps n) (K.add (eps n) (eps n))) (K.mul L (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) j)))))
      (fa n (stG K P F sgn (gt K fa t n) a b j).1) := by
  have hw := stG_width K P F h10 sgn (gt K fa t n) a b j
  have hin3 := stG_in K P F h10 sgn (gt K fa t n) a b hab j
  have hl := hlip _ _ hin3.1 hin3.2.1 (hin3.2.2)
  have hb := loc_lower_b K P F sgn sgn_t sgn_f fa eps t n a b hB he j
  rw [← hw]
  generalize (stG K P F sgn (gt K fa t n) a b j).1 = x at hl hb ⊢
  generalize (stG K P F sgn (gt K fa t n) a b j).2 = y at hl hb ⊢
  show P.nn (sub K (fa n x) (sub K t (K.add (K.add (eps n) (K.add (eps n) (eps n))) (K.mul L (sub K y x)))))
  have hl' : P.nn (sub K (K.add (K.mul L (sub K y x)) (K.add (eps n) (eps n))) (sub K (fa n y) (fa n x))) := hl
  have hb' : P.nn (sub K (fa n y) (sub K t (eps n))) := hb
  rw [show sub K (fa n x) (sub K t (K.add (K.add (eps n) (K.add (eps n) (eps n))) (K.mul L (sub K y x))))
    = K.add (sub K (K.add (K.mul L (sub K y x)) (K.add (eps n) (eps n))) (sub K (fa n y) (fa n x)))
        (sub K (fa n y) (sub K t (eps n))) by unfold sub; lib_ring]
  exact P.nn_add _ _ hl' hb'

/-- The bound of loc_two. -/
def bnd (En Em Dn Dm en em : R) : R :=
  K.add (K.add (K.add En Em) (K.add Dn Dm)) (K.add (K.add en (K.add en en)) (K.add em (K.add em em)))

theorem bnd_nn {En Em Dn Dm en em : R} (h1 : P.nn En) (h2 : P.nn Em) (h3 : P.nn Dn) (h4 : P.nn Dm)
    (h5 : P.nn en) (h6 : P.nn em) : P.nn (bnd K En Em Dn Dm en em) :=
  P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ h1 h2) (P.nn_add _ _ h3 h4))
    (P.nn_add _ _ (P.nn_add _ _ h5 (P.nn_add _ _ h5 h5)) (P.nn_add _ _ h6 (P.nn_add _ _ h6 h6)))

theorem one_side (k a b : R) (n m : Nat) (x y En Em Dn Dm : R)
    (hk : ∀ n x y, le K P a x → le K P x y → le K P y b → le K P (K.mul k (sub K y x)) (K.add (sub K (fa n y) (fa n x)) (K.add (eps n) (eps n))))
    (hc : ∀ n m x, le K P a x → le K P x b → le K P (fa n x) (K.add (fa m x) (K.add (eps m) (eps n))))
    (hEn : P.nn En) (hDm : P.nn Dm) (hen : P.nn (eps n))
    (Lx : le K P (sub K t Dn) (fa n x)) (Uy : le K P (fa m y) (K.add t Em)) (hxy : le K P x y)
    (hax : le K P a x) (hyb : le K P y b) :
    le K P (K.mul k (sub K y x)) (bnd K En Em Dn Dm (eps n) (eps m)) := by
  have A : P.nn (sub K (K.add (sub K (fa m y) (fa m x)) (K.add (eps m) (eps m))) (K.mul k (sub K y x))) := hk m x y hax hxy hyb
  have B : P.nn (sub K (K.add t Em) (fa m y)) := Uy
  have C : P.nn (sub K (K.add (fa m x) (K.add (eps m) (eps n))) (fa n x)) := hc n m x hax (le_trans K P hxy hyb)
  have D : P.nn (sub K (fa n x) (sub K t Dn)) := Lx
  show P.nn (sub K (bnd K En Em Dn Dm (eps n) (eps m)) (K.mul k (sub K y x)))
  rw [show sub K (bnd K En Em Dn Dm (eps n) (eps m)) (K.mul k (sub K y x))
    = K.add (K.add (K.add (sub K (K.add (sub K (fa m y) (fa m x)) (K.add (eps m) (eps m))) (K.mul k (sub K y x)))
        (sub K (K.add t Em) (fa m y))) (K.add (sub K (K.add (fa m x) (K.add (eps m) (eps n))) (fa n x)) (sub K (fa n x) (sub K t Dn))))
        (K.add (K.add En Dm) (K.add (eps n) (eps n))) by unfold sub bnd; lib_ring]
  exact P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ A B) (P.nn_add _ _ C D)) (P.nn_add _ _ (P.nn_add _ _ hEn hDm) (P.nn_add _ _ hen hen))

include sgn_t sgn_f in
/-- **Two approximate roots are k-close.** -/
theorem loc_two (k a b : R) (hk0 : P.nn k) (n m : Nat) (x y En Em Dn Dm : R)
    (hk : ∀ n x y, le K P a x → le K P x y → le K P y b → le K P (K.mul k (sub K y x)) (K.add (sub K (fa n y) (fa n x)) (K.add (eps n) (eps n))))
    (hc : ∀ n m x, le K P a x → le K P x b → le K P (fa n x) (K.add (fa m x) (K.add (eps m) (eps n))))
    (hEn : P.nn En) (hEm : P.nn Em) (hDn : P.nn Dn) (hDm : P.nn Dm) (hen : P.nn (eps n)) (hem : P.nn (eps m))
    (Ux : le K P (fa n x) (K.add t En)) (Lx : le K P (sub K t Dn) (fa n x))
    (Uy : le K P (fa m y) (K.add t Em)) (Ly : le K P (sub K t Dm) (fa m y))
    (hax : le K P a x) (hxb : le K P x b) (hay : le K P a y) (hyb : le K P y b) :
    le K P (K.mul k (sub K y x)) (bnd K En Em Dn Dm (eps n) (eps m)) ∧
      le K P (K.mul k (sub K x y)) (bnd K En Em Dn Dm (eps n) (eps m)) := by
  have hM := bnd_nn K P hEn hEm hDn hDm hen hem
  have sw : bnd K En Em Dn Dm (eps n) (eps m) = bnd K Em En Dm Dn (eps m) (eps n) := by unfold bnd; lib_ring
  cases hs : sgn (sub K y x) with
  | true =>
    have hxy : le K P x y := sgn_t _ hs
    refine ⟨one_side K P fa eps t k a b n m x y En Em Dn Dm hk hc hEn hDm hen Lx Uy hxy hax hyb, ?_⟩
    show P.nn (sub K (bnd K En Em Dn Dm (eps n) (eps m)) (K.mul k (sub K x y)))
    rw [show sub K (bnd K En Em Dn Dm (eps n) (eps m)) (K.mul k (sub K x y))
      = K.add (bnd K En Em Dn Dm (eps n) (eps m)) (K.mul k (sub K y x)) by unfold sub; lib_ring]
    exact P.nn_add _ _ hM (P.nn_mul _ _ hk0 hxy)
  | false =>
    have hyx : le K P y x := by
      show P.nn (sub K x y)
      rw [show sub K x y = K.neg (sub K y x) by unfold sub; lib_ring]; exact sgn_f _ hs
    refine ⟨?_, ?_⟩
    · show P.nn (sub K (bnd K En Em Dn Dm (eps n) (eps m)) (K.mul k (sub K y x)))
      rw [show sub K (bnd K En Em Dn Dm (eps n) (eps m)) (K.mul k (sub K y x))
        = K.add (bnd K En Em Dn Dm (eps n) (eps m)) (K.mul k (sub K x y)) by unfold sub; lib_ring]
      exact P.nn_add _ _ hM (P.nn_mul _ _ hk0 hyx)
    · rw [sw]; exact one_side K P fa eps t k a b m n y x Em En Dm Dn hk hc hEm hDn hem Ly Ux hyx hay hxb

end Loc
end LibLocIVT1

#print axioms LibLocIVT1.stG_ends
#print axioms LibLocIVT1.stG_width
#print axioms LibLocIVT1.loc_upper
#print axioms LibLocIVT1.loc_lower_b
#print axioms LibLocIVT1.loc_lower_a
#print axioms LibLocIVT1.bnd_nn
#print axioms LibLocIVT1.one_side
#print axioms LibLocIVT1.loc_two
