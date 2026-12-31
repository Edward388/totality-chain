/-
  ym/TwCurl — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 18): the covariant curl on a box with all sides
  2^D and a phase in each of the three directions, as a sum over the modes.
  A field f x y z of complex numbers has the phases if f (x + 2^D) y z = e1 0 0 · f x y z and the same in y and z (e1, e2, e3 the roots of ym/TwFour).
    pars3       Σ over the modes of |B f|² = N³ Σ over the sites of |f|², N = 2^D, B the coefficient in the three directions
    s1, s2, s3  the shift in one direction is the multiplication by its root
    curl        **N³ Σ over the sites of the squares of the covariant curl = Σ over the modes of (m |â|² − |Σ d̄ â|²)**, d = root − 1, m = Σ |d|²
  The equality is written without subtraction, as in TwMode.lag.  This is the flat background with commuting phases, in the gauge in which the phase
  is in the boundary condition.  The comparison with the numbering of the links in ym/TwColor is not made here.
  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwFour

namespace TwCurl

open YMChain
open SU2Char (cN)
open TwMode (Cx cm ca cn cc cq cxe cu cl dv ma lag)
open TwFour (sn sn_cg sn_pl A A_cg pars shift lin Es)

variable {R : Type} (K : DetChain.CRing R)

theorem sn_0 : ∀ n, sn K (fun _ => K.zero) n = K.zero
  | 0 => rfl
  | n + 1 => by
    show K.add (sn K (fun _ => K.zero) n) K.zero = K.zero
    rw [sn_0 n]
    lib_ring

theorem sn_ml (c : R) (f : Nat → R) : ∀ n, sn K (fun i => K.mul c (f i)) n = K.mul c (sn K f n)
  | 0 => by
    show K.zero = K.mul c K.zero
    lib_ring
  | n + 1 => by
    show K.add (sn K (fun i => K.mul c (f i)) n) (K.mul c (f n)) = K.mul c (K.add (sn K f n) (f n))
    rw [sn_ml c f n]
    lib_ring

theorem sn_sw (F : Nat → Nat → R) (b : Nat) : ∀ a, sn K (fun i => sn K (fun j => F i j) b) a = sn K (fun j => sn K (fun i => F i j) a) b
  | 0 => (sn_0 K b).symm
  | a + 1 => by
    show K.add (sn K (fun i => sn K (fun j => F i j) b) a) (sn K (fun j => F a j) b) = sn K (fun j => K.add (sn K (fun i => F i j) a) (F a j)) b
    rw [sn_sw F b a, sn_pl]

/-- a factor -/
theorem hom_a (w c x y : Cx R) : ca K (cm K c x) (cm K (cc K w) (cm K c y)) = cm K c (ca K x (cm K (cc K w) y)) := by
  cases w
  cases c
  cases x
  cases y
  apply cxe
  · dsimp only [ca, cm, cc]
    lib_ring
  · dsimp only [ca, cm, cc]
    lib_ring

theorem hom (e : Nat → Nat → Cx R) (c : Cx R) : ∀ j i (f : Nat → Cx R), A K e j i (fun n => cm K c (f n)) = cm K c (A K e j i f)
  | 0, _, _ => rfl
  | j + 1, i, f => by
    show ca K (A K e j (TwFour.lw j i) (fun n => cm K c (f (n + n)))) (cm K (cc K (e (j + 1) i)) (A K e j (TwFour.lw j i) (fun n => cm K c (f (n + n + 1))))) = _
    rw [hom e c j (TwFour.lw j i) (fun n => f (n + n)), hom e c j (TwFour.lw j i) (fun n => f (n + n + 1))]
    exact hom_a K _ c _ _

section
variable (e1 e2 e3 : Nat → Nat → Cx R) (D : Nat)

/-- the coefficient of the mode (i, j, k) -/
def B (i j k : Nat) (f : Nat → Nat → Nat → Cx R) : Cx R := A K e1 D i (fun x => A K e2 D j (fun y => A K e3 D k (fun z => f x y z)))

/-- a sum over three indices -/
def s3 (F : Nat → Nat → Nat → R) : R := sn K (fun i => sn K (fun j => sn K (fun k => F i j k) (2 ^ D)) (2 ^ D)) (2 ^ D)

theorem s3_cg (F G : Nat → Nat → Nat → R) (h : ∀ i, i < 2 ^ D → ∀ j, j < 2 ^ D → ∀ k, k < 2 ^ D → F i j k = G i j k) : s3 K D F = s3 K D G :=
  sn_cg K _ _ _ (fun i hi => sn_cg K _ _ _ (fun j hj => sn_cg K _ _ _ (fun k hk => h i hi j hj k hk)))

theorem s3_pl (F G : Nat → Nat → Nat → R) : s3 K D (fun i j k => K.add (F i j k) (G i j k)) = K.add (s3 K D F) (s3 K D G) := by
  unfold s3
  rw [← sn_pl]
  refine sn_cg K _ _ _ (fun i _ => ?_)
  rw [← sn_pl]
  exact sn_cg K _ _ _ (fun j _ => sn_pl K _ _ _)

/-- one direction, the others summed -/
theorem p1 (h : Es K e1) (g : Nat → Nat → Cx R) (n : Nat) : sn K (fun i => sn K (fun j => cq K (A K e1 D i (fun x => g j x))) n) (2 ^ D) =
    K.mul (cN K (2 ^ D)) (sn K (fun x => sn K (fun j => cq K (g j x)) n) (2 ^ D)) := by
  rw [sn_sw, sn_cg K _ _ n (fun j _ => pars K e1 h D (fun x => g j x)), sn_ml, sn_sw]

/-- **the sum of the squares of the coefficients** -/
theorem pars3 (h1 : Es K e1) (h2 : Es K e2) (h3 : Es K e3) (f : Nat → Nat → Nat → Cx R) :
    s3 K D (fun i j k => cq K (B K e1 e2 e3 D i j k f)) =
    K.mul (cN K (2 ^ D)) (K.mul (cN K (2 ^ D)) (K.mul (cN K (2 ^ D)) (s3 K D (fun x y z => cq K (f x y z))))) := by
  have a : s3 K D (fun i j k => cq K (B K e1 e2 e3 D i j k f)) =
      K.mul (cN K (2 ^ D)) (sn K (fun x => sn K (fun j => sn K (fun k => cq K (A K e2 D j (fun y => A K e3 D k (fun z => f x y z)))) (2 ^ D)) (2 ^ D)) (2 ^ D)) := by
    have t : ∀ i, sn K (fun j => sn K (fun k => cq K (B K e1 e2 e3 D i j k f)) (2 ^ D)) (2 ^ D) =
        sn K (fun k => sn K (fun j => cq K (B K e1 e2 e3 D i j k f)) (2 ^ D)) (2 ^ D) := fun i => sn_sw K _ _ _
    show sn K (fun i => sn K (fun j => sn K (fun k => cq K (B K e1 e2 e3 D i j k f)) (2 ^ D)) (2 ^ D)) (2 ^ D) = _
    rw [sn_cg K _ _ _ (fun i _ => t i), sn_sw]
    unfold B
    rw [sn_cg K _ _ _ (fun k _ => p1 K e1 D h1 (fun j x => A K e2 D j (fun y => A K e3 D k (fun z => f x y z))) (2 ^ D)), sn_ml]
    rw [sn_sw]
    exact congrArg (K.mul _) (sn_cg K _ _ _ (fun x _ => sn_sw K _ _ _))
  have b : ∀ x, sn K (fun j => sn K (fun k => cq K (A K e2 D j (fun y => A K e3 D k (fun z => f x y z)))) (2 ^ D)) (2 ^ D) =
      K.mul (cN K (2 ^ D)) (K.mul (cN K (2 ^ D)) (sn K (fun y => sn K (fun z => cq K (f x y z)) (2 ^ D)) (2 ^ D))) := fun x => by
    rw [p1 K e2 D h2 (fun k y => A K e3 D k (fun z => f x y z)) (2 ^ D), sn_cg K _ _ _ (fun y _ => pars K e3 h3 D (fun z => f x y z)), sn_ml]
  rw [a, sn_cg K _ _ _ (fun x _ => b x), sn_ml, sn_ml]
  rfl

theorem lin3 (c : Cx R) (i j k : Nat) (f g : Nat → Nat → Nat → Cx R) :
    B K e1 e2 e3 D i j k (fun x y z => ca K (f x y z) (cm K c (g x y z))) = ca K (B K e1 e2 e3 D i j k f) (cm K c (B K e1 e2 e3 D i j k g)) := by
  unfold B
  rw [A_cg K e1 D i _ (fun x => ca K (A K e2 D j (fun y => A K e3 D k (fun z => f x y z))) (cm K c (A K e2 D j (fun y => A K e3 D k (fun z => g x y z))))) (fun x => by
    rw [A_cg K e2 D j _ (fun y => ca K (A K e3 D k (fun z => f x y z)) (cm K c (A K e3 D k (fun z => g x y z)))) (fun y => lin K e3 c D k _ _)]
    exact lin K e2 c D j _ _)]
  exact lin K e1 c D i _ _

/-- the field has the three phases -/
structure Pd (f : Nat → Nat → Nat → Cx R) : Prop where
  x : ∀ x y z, f (x + 2 ^ D) y z = cm K (e1 0 0) (f x y z)
  y : ∀ x y z, f x (y + 2 ^ D) z = cm K (e2 0 0) (f x y z)
  z : ∀ x y z, f x y (z + 2 ^ D) = cm K (e3 0 0) (f x y z)

variable (f : Nat → Nat → Nat → Cx R) (p : Pd K e1 e2 e3 D f)

include p in
theorem s1 (h : Es K e1) (i j k : Nat) (hi : i < 2 ^ D) : B K e1 e2 e3 D i j k (fun x y z => f (x + 1) y z) = cm K (e1 D i) (B K e1 e2 e3 D i j k f) :=
  shift K e1 h D i hi (fun x => A K e2 D j (fun y => A K e3 D k (fun z => f x y z))) (fun x => by
    show A K e2 D j (fun y => A K e3 D k (fun z => f (x + 2 ^ D) y z)) = _
    rw [A_cg K e2 D j _ (fun y => cm K (e1 0 0) (A K e3 D k (fun z => f x y z))) (fun y => by
      rw [A_cg K e3 D k _ (fun z => cm K (e1 0 0) (f x y z)) (fun z => p.x x y z)]
      exact hom K e3 _ D k _)]
    exact hom K e2 _ D j _)

include p in
theorem s2 (h : Es K e2) (i j k : Nat) (hj : j < 2 ^ D) : B K e1 e2 e3 D i j k (fun x y z => f x (y + 1) z) = cm K (e2 D j) (B K e1 e2 e3 D i j k f) := by
  unfold B
  rw [A_cg K e1 D i _ (fun x => cm K (e2 D j) (A K e2 D j (fun y => A K e3 D k (fun z => f x y z)))) (fun x =>
    shift K e2 h D j hj (fun y => A K e3 D k (fun z => f x y z)) (fun y => by
      show A K e3 D k (fun z => f x (y + 2 ^ D) z) = _
      rw [A_cg K e3 D k _ (fun z => cm K (e2 0 0) (f x y z)) (fun z => p.y x y z)]
      exact hom K e3 _ D k _))]
  exact hom K e1 _ D i _

include p in
theorem s3' (h : Es K e3) (i j k : Nat) (hk : k < 2 ^ D) : B K e1 e2 e3 D i j k (fun x y z => f x y (z + 1)) = cm K (e3 D k) (B K e1 e2 e3 D i j k f) := by
  unfold B
  rw [A_cg K e1 D i _ (fun x => cm K (e3 D k) (A K e2 D j (fun y => A K e3 D k (fun z => f x y z)))) (fun x => by
    rw [A_cg K e2 D j _ (fun y => cm K (e3 D k) (A K e3 D k (fun z => f x y z))) (fun y => shift K e3 h D k hk (fun z => f x y z) (fun z => p.z x y z))]
    exact hom K e2 _ D j _)]
  exact hom K e1 _ D i _
end

/-! ## the curl -/

/-- the number −1 -/
def mo : Cx R := ⟨K.neg K.one, K.zero⟩
/-- (f' − f) − (g' − g) -/
def cd (f' f g' g : Cx R) : Cx R := ca K (ca K f' (cm K (mo K) f)) (cm K (mo K) (ca K g' (cm K (mo K) g)))

theorem cd_cu (u v F G : Cx R) : cd K (cm K u F) F (cm K v G) G = cu K (ca K u (mo K)) (ca K v (mo K)) G F := by
  cases u
  cases v
  cases F
  cases G
  apply cxe
  · dsimp only [cd, cu, ca, cm, cn, mo]
    lib_ring
  · dsimp only [cd, cu, ca, cm, cn, mo]
    lib_ring

section
variable (e1 e2 e3 : Nat → Nat → Cx R) (D : Nat)

theorem B_cd (i j k : Nat) (f' f g' g : Nat → Nat → Nat → Cx R) : B K e1 e2 e3 D i j k (fun x y z => cd K (f' x y z) (f x y z) (g' x y z) (g x y z)) =
    cd K (B K e1 e2 e3 D i j k f') (B K e1 e2 e3 D i j k f) (B K e1 e2 e3 D i j k g') (B K e1 e2 e3 D i j k g) := by
  unfold cd
  rw [lin3 K e1 e2 e3 D (mo K) i j k (fun x y z => ca K (f' x y z) (cm K (mo K) (f x y z))) (fun x y z => ca K (g' x y z) (cm K (mo K) (g x y z))),
    lin3 K e1 e2 e3 D (mo K) i j k f' f, lin3 K e1 e2 e3 D (mo K) i j k g' g]

variable (a1 a2 a3 : Nat → Nat → Nat → Cx R)

/-- the square of the curl at a site -/
def cs (x y z : Nat) : R :=
  K.add (cq K (cd K (a2 (x + 1) y z) (a2 x y z) (a1 x (y + 1) z) (a1 x y z)))
    (K.add (cq K (cd K (a3 (x + 1) y z) (a3 x y z) (a1 x y (z + 1)) (a1 x y z))) (cq K (cd K (a3 x (y + 1) z) (a3 x y z) (a2 x y (z + 1)) (a2 x y z))))

/-- root − 1 -/
def dd (e : Nat → Nat → Cx R) (i : Nat) : Cx R := ca K (e D i) (mo K)

variable (p1 : Pd K e1 e2 e3 D a1) (p2 : Pd K e1 e2 e3 D a2) (p3 : Pd K e1 e2 e3 D a3) (h1 : Es K e1) (h2 : Es K e2) (h3 : Es K e3)

include p1 p2 p3 h1 h2 h3 in
/-- **the curl as a sum over the modes** -/
theorem curl_cl : K.mul (cN K (2 ^ D)) (K.mul (cN K (2 ^ D)) (K.mul (cN K (2 ^ D)) (s3 K D (cs K a1 a2 a3)))) =
    s3 K D (fun i j k => cl K (dd K D e1 i) (dd K D e2 j) (dd K D e3 k) (B K e1 e2 e3 D i j k a1) (B K e1 e2 e3 D i j k a2) (B K e1 e2 e3 D i j k a3)) := by
  have q := pars3 K e1 e2 e3 D h1 h2 h3
  have q12 := q (fun x y z => cd K (a2 (x + 1) y z) (a2 x y z) (a1 x (y + 1) z) (a1 x y z))
  have q13 := q (fun x y z => cd K (a3 (x + 1) y z) (a3 x y z) (a1 x y (z + 1)) (a1 x y z))
  have q23 := q (fun x y z => cd K (a3 x (y + 1) z) (a3 x y z) (a2 x y (z + 1)) (a2 x y z))
  have r : s3 K D (fun i j k => cl K (dd K D e1 i) (dd K D e2 j) (dd K D e3 k) (B K e1 e2 e3 D i j k a1) (B K e1 e2 e3 D i j k a2) (B K e1 e2 e3 D i j k a3)) =
      s3 K D (fun i j k => K.add (cq K (B K e1 e2 e3 D i j k (fun x y z => cd K (a2 (x + 1) y z) (a2 x y z) (a1 x (y + 1) z) (a1 x y z))))
        (K.add (cq K (B K e1 e2 e3 D i j k (fun x y z => cd K (a3 (x + 1) y z) (a3 x y z) (a1 x y (z + 1)) (a1 x y z))))
          (cq K (B K e1 e2 e3 D i j k (fun x y z => cd K (a3 x (y + 1) z) (a3 x y z) (a2 x y (z + 1)) (a2 x y z)))))) :=
    s3_cg K D _ _ (fun i hi j hj k hk => by
      rw [B_cd K e1 e2 e3 D i j k (fun x y z => a2 (x + 1) y z) a2 (fun x y z => a1 x (y + 1) z) a1,
        B_cd K e1 e2 e3 D i j k (fun x y z => a3 (x + 1) y z) a3 (fun x y z => a1 x y (z + 1)) a1,
        B_cd K e1 e2 e3 D i j k (fun x y z => a3 x (y + 1) z) a3 (fun x y z => a2 x y (z + 1)) a2,
        s1 K e1 e2 e3 D a2 p2 h1 i j k hi, s2 K e1 e2 e3 D a1 p1 h2 i j k hj, s1 K e1 e2 e3 D a3 p3 h1 i j k hi, s3' K e1 e2 e3 D a1 p1 h3 i j k hk,
        s2 K e1 e2 e3 D a3 p3 h2 i j k hj, s3' K e1 e2 e3 D a2 p2 h3 i j k hk, cd_cu, cd_cu, cd_cu]
      rfl)
  have l : s3 K D (cs K a1 a2 a3) = K.add (s3 K D (fun x y z => cq K (cd K (a2 (x + 1) y z) (a2 x y z) (a1 x (y + 1) z) (a1 x y z))))
      (K.add (s3 K D (fun x y z => cq K (cd K (a3 (x + 1) y z) (a3 x y z) (a1 x y (z + 1)) (a1 x y z))))
        (s3 K D (fun x y z => cq K (cd K (a3 x (y + 1) z) (a3 x y z) (a2 x y (z + 1)) (a2 x y z))))) := by
    unfold cs
    rw [s3_pl, s3_pl]
  rw [r, l, s3_pl, s3_pl, q12, q13, q23]
  generalize cN K (2 ^ D) = n
  generalize s3 K D (fun x y z => cq K (cd K (a2 (x + 1) y z) (a2 x y z) (a1 x (y + 1) z) (a1 x y z))) = u
  generalize s3 K D (fun x y z => cq K (cd K (a3 (x + 1) y z) (a3 x y z) (a1 x y (z + 1)) (a1 x y z))) = v
  generalize s3 K D (fun x y z => cq K (cd K (a3 x (y + 1) z) (a3 x y z) (a2 x y (z + 1)) (a2 x y z))) = w
  lib_ring

include p1 p2 p3 h1 h2 h3 in
/-- **the curl, the masses and the divergence** -/
theorem curl : K.add (K.mul (cN K (2 ^ D)) (K.mul (cN K (2 ^ D)) (K.mul (cN K (2 ^ D)) (s3 K D (cs K a1 a2 a3)))))
      (s3 K D (fun i j k => cq K (dv K (dd K D e1 i) (dd K D e2 j) (dd K D e3 k) (B K e1 e2 e3 D i j k a1) (B K e1 e2 e3 D i j k a2) (B K e1 e2 e3 D i j k a3)))) =
    s3 K D (fun i j k => K.mul (ma K (dd K D e1 i) (dd K D e2 j) (dd K D e3 k)) (ma K (B K e1 e2 e3 D i j k a1) (B K e1 e2 e3 D i j k a2) (B K e1 e2 e3 D i j k a3))) := by
  rw [curl_cl K e1 e2 e3 D a1 a2 a3 p1 p2 p3 h1 h2 h3, ← s3_pl]
  exact s3_cg K D _ _ (fun i _ j _ k _ => lag K _ _ _ _ _ _)
end

end TwCurl
#print axioms TwCurl.sn_0
#print axioms TwCurl.sn_ml
#print axioms TwCurl.sn_sw
#print axioms TwCurl.hom_a
#print axioms TwCurl.hom
#print axioms TwCurl.s3_cg
#print axioms TwCurl.s3_pl
#print axioms TwCurl.p1
#print axioms TwCurl.pars3
#print axioms TwCurl.lin3
#print axioms TwCurl.s1
#print axioms TwCurl.s2
#print axioms TwCurl.s3'
#print axioms TwCurl.cd_cu
#print axioms TwCurl.B_cd
#print axioms TwCurl.curl_cl
#print axioms TwCurl.curl
