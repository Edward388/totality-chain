/-
  lib/CochainMap.lean — T46 shared library: cohomology at one spot of a cochain complex of finite free modules
  (R^p →d0 R^n →d1 R^m, matrices acting on vectors Nat → R read on [0, dim)), and maps between such spots.
    Cocyc, Cobd, CohEq            cocycles ker d1, coboundaries im d0, cohomologous x ≡ y mod im d0
    cobd_cocyc                    d1 d0 = 0 ⇒ every coboundary is a cocycle
    act_of_mat                    a matrix square (Σ_k A_ik B_kl = Σ_k C_ik D_kl) commutes on vectors
    cocyc_map, cobd_map, coh_map  a chain map (f0, f1, f2) sends cocycles to cocycles, coboundaries to coboundaries,
                                  and cohomologous cocycles to cohomologous ones (the induced map on H is well defined)
    coh_map_add, coh_map_smul     the induced map is linear on classes
    homotopic                     f1 − g1 = d0' H + G d1 ⇒ f1 x ≡ g1 x mod im d0' for every cocycle x
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModFin

namespace LibCochainMap
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin

variable {R : Type} (K : CRing R)

/-- Cocycles: ker (d1 : R^n → R^m). -/
def Cocyc (m n : Nat) (d1 : Nat → Nat → R) (x : Nat → R) : Prop := Ker K m n d1 x
/-- Coboundaries: im (d0 : R^p → R^n). -/
def Cobd (n p : Nat) (d0 : Nat → Nat → R) (y : Nat → R) : Prop := Img K n p d0 y
/-- x and y are cohomologous: x − y is a coboundary. -/
def CohEq (n p : Nat) (d0 : Nat → Nat → R) (x y : Nat → R) : Prop := Cong K (Cobd K n p d0) x y

theorem cobd_sub (n p : Nat) (d0 : Nat → Nat → R) : Sub K n (Cobd K n p d0) := img_sub K n p d0
theorem cocyc_sub (m n : Nat) (d1 : Nat → Nat → R) : Sub K n (Cocyc K m n d1) := ker_sub K m n d1

/-- **d1 d0 = 0 ⇒ coboundaries are cocycles.** -/
theorem cobd_cocyc (m n p : Nat) (d0 d1 : Nat → Nat → R)
    (h : ∀ i l, i < m → l < p → sum (toSemi K) (fun k => K.mul (d1 i k) (d0 k l)) (rng n) = K.zero)
    (y : Nat → R) (hy : Cobd K n p d0 y) : Cocyc K m n d1 y :=
  comp_zero_img_ker K m n p d1 d0 h y hy

theorem coh_refl (n p : Nat) (d0 : Nat → Nat → R) (x : Nat → R) : CohEq K n p d0 x x :=
  cong_refl K (cobd_sub K n p d0) x
theorem coh_symm (n p : Nat) (d0 : Nat → Nat → R) {x y : Nat → R} (h : CohEq K n p d0 x y) : CohEq K n p d0 y x :=
  cong_symm K (cobd_sub K n p d0) h
theorem coh_trans (n p : Nat) (d0 : Nat → Nat → R) {x y z : Nat → R}
    (h1 : CohEq K n p d0 x y) (h2 : CohEq K n p d0 y z) : CohEq K n p d0 x z :=
  cong_trans K (cobd_sub K n p d0) h1 h2

/-- **A matrix identity A·B = C·D (inner sizes c, d) gives A(Bx) = C(Dx) on vectors.** -/
theorem act_of_mat (a b c d : Nat) (A B C D : Nat → Nat → R)
    (h : ∀ i l, i < a → l < b → sum (toSemi K) (fun k => K.mul (A i k) (B k l)) (rng c)
      = sum (toSemi K) (fun k => K.mul (C i k) (D k l)) (rng d))
    (x : Nat → R) (i : Nat) (hi : i < a) :
    mvec (toSemi K) c A (mvec (toSemi K) b B x) i = mvec (toSemi K) d C (mvec (toSemi K) b D x) i := by
  rw [mvec_comp, mvec_comp]
  exact sum_ext_mem (toSemi K) _ _ (rng b) (fun l hl => by
    show K.mul (sum (toSemi K) (fun k => K.mul (A i k) (B k l)) (rng c)) (x l)
      = K.mul (sum (toSemi K) (fun k => K.mul (C i k) (D k l)) (rng d)) (x l)
    rw [h i l hi (LibBinom.mem_rng hl)])

/-- A cocycle is sent to 0 by anything applied after d1. -/
theorem after_cocyc (m n : Nat) (d1 F : Nat → Nat → R) (x : Nat → R) (hx : Cocyc K m n d1 x) (i : Nat) :
    mvec (toSemi K) m F (mvec (toSemi K) n d1 x) i = K.zero :=
  (mvec_congr K m F _ (vzero K) hx i).trans (mvec_zero K m F i)

section ChainMap
variable (m n p m' n' p' : Nat) (d0 d1 d0' d1' f0 f1 f2 : Nat → Nat → R)

/-- **Chain maps send cocycles to cocycles** (square d1' f1 = f2 d1). -/
theorem cocyc_map
    (hsq : ∀ x i, i < m' → mvec (toSemi K) n' d1' (mvec (toSemi K) n f1 x) i
      = mvec (toSemi K) m f2 (mvec (toSemi K) n d1 x) i)
    (x : Nat → R) (hx : Cocyc K m n d1 x) : Cocyc K m' n' d1' (mvec (toSemi K) n f1 x) :=
  fun i hi => (hsq x i hi).trans (after_cocyc K m n d1 f2 x hx i)

/-- **Chain maps send coboundaries to coboundaries** (square d0' f0 = f1 d0). -/
theorem cobd_map
    (hsq0 : ∀ v i, i < n' → mvec (toSemi K) p' d0' (mvec (toSemi K) p f0 v) i
      = mvec (toSemi K) n f1 (mvec (toSemi K) p d0 v) i)
    (y : Nat → R) (hy : Cobd K n p d0 y) : Cobd K n' p' d0' (mvec (toSemi K) n f1 y) := by
  obtain ⟨v, hv⟩ := hy
  exact ⟨mvec (toSemi K) p f0 v, fun i hi => (hsq0 v i hi).trans (mvec_congr K n f1 _ _ hv i)⟩

/-- **The induced map on cohomology is well defined.** -/
theorem coh_map
    (hsq0 : ∀ v i, i < n' → mvec (toSemi K) p' d0' (mvec (toSemi K) p f0 v) i
      = mvec (toSemi K) n f1 (mvec (toSemi K) p d0 v) i)
    (x y : Nat → R) (h : CohEq K n p d0 x y) :
    CohEq K n' p' d0' (mvec (toSemi K) n f1 x) (mvec (toSemi K) n f1 y) := by
  have t := cobd_map K n p n' p' d0 d0' f0 f1 hsq0 _ h
  refine (cobd_sub K n' p' d0').congr _ _ (fun i _ => ?_) t
  show mvec (toSemi K) n f1 (vadd K x (vneg K y)) i
    = K.add (mvec (toSemi K) n f1 x i) (K.neg (mvec (toSemi K) n f1 y i))
  rw [mvec_add, mvec_neg]

/-- The induced map is additive on representatives. -/
theorem coh_map_add (x y : Nat → R) :
    CohEq K n' p' d0' (mvec (toSemi K) n f1 (vadd K x y))
      (vadd K (mvec (toSemi K) n f1 x) (mvec (toSemi K) n f1 y)) :=
  (cobd_sub K n' p' d0').congr _ _ (fun i _ => by
    show K.zero = K.add (mvec (toSemi K) n f1 (vadd K x y) i)
      (K.neg (K.add (mvec (toSemi K) n f1 x i) (mvec (toSemi K) n f1 y i)))
    rw [mvec_add]; lib_ring) (cobd_sub K n' p' d0').zero

/-- The induced map commutes with scalars on representatives. -/
theorem coh_map_smul (c : R) (x : Nat → R) :
    CohEq K n' p' d0' (mvec (toSemi K) n f1 (vsmul K c x)) (vsmul K c (mvec (toSemi K) n f1 x)) :=
  (cobd_sub K n' p' d0').congr _ _ (fun i _ => by
    show K.zero = K.add (mvec (toSemi K) n f1 (vsmul K c x) i) (K.neg (K.mul c (mvec (toSemi K) n f1 x i)))
    rw [mvec_smul]; lib_ring) (cobd_sub K n' p' d0').zero

end ChainMap

/-- **Chain homotopy: f1 = g1 + d0' H + G d1 ⇒ f1 x ≡ g1 x mod im d0' for every cocycle x.** -/
theorem homotopic (m n n' p' : Nat) (d1 d0' f1 g1 H G : Nat → Nat → R)
    (hh : ∀ x i, i < n' → mvec (toSemi K) n f1 x i
      = K.add (mvec (toSemi K) n g1 x i)
          (K.add (mvec (toSemi K) p' d0' (mvec (toSemi K) n H x) i) (mvec (toSemi K) m G (mvec (toSemi K) n d1 x) i)))
    (x : Nat → R) (hx : Cocyc K m n d1 x) :
    CohEq K n' p' d0' (mvec (toSemi K) n f1 x) (mvec (toSemi K) n g1 x) :=
  ⟨mvec (toSemi K) n H x, fun i hi => by
    show mvec (toSemi K) p' d0' (mvec (toSemi K) n H x) i
      = K.add (mvec (toSemi K) n f1 x i) (K.neg (mvec (toSemi K) n g1 x i))
    rw [hh x i hi, after_cocyc K m n d1 G x hx i]; lib_ring⟩

end LibCochainMap

#print axioms LibCochainMap.cobd_cocyc
#print axioms LibCochainMap.coh_trans
#print axioms LibCochainMap.act_of_mat
#print axioms LibCochainMap.cocyc_map
#print axioms LibCochainMap.cobd_map
#print axioms LibCochainMap.coh_map
#print axioms LibCochainMap.coh_map_add
#print axioms LibCochainMap.coh_map_smul
#print axioms LibCochainMap.homotopic

#print axioms LibCochainMap.cobd_sub
#print axioms LibCochainMap.cocyc_sub
#print axioms LibCochainMap.coh_refl
#print axioms LibCochainMap.coh_symm
#print axioms LibCochainMap.after_cocyc
