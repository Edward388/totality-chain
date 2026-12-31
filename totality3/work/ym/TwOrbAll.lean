/-
  ym/TwOrbAll — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 36): the sum over a symmetric cube of modes is an
  average of sums over orbits.
  sy f N = Σ_{|i| ≤ N} f(i), cube F N the triple sum over |a|, |b|, |c| ≤ N, Orb2 the sum over the 24 images of ym/TwOrb.
    sy_neg, swap   the sums do not change under i ↦ −i and under the exchange of two of them
    cyc            nor under the cyclic exchange of the three directions
    all24          **cube (Orb2 F) = 24 cube F**, modes with coordinates which vanish or agree included
    low            **G ≤ Orb2 F on the points of the cube gives cube G ≤ 24 cube F**
  With G from ym/TwWgt.orb5 this is the way from the balance over one orbit to the sum over the modes of a cube.  The modes near the origin, where orb5
  does not apply, and the size of the sum of G are not treated here.  Over every (ordered) commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwWgt

namespace TwOrbAll

open YMChain QBinom UVRec GaussLoss GaussSum
open SU2Char (cN)
open TwLog (Hr)
open TwNet (Hr_cg Hr_ad)
open TwAng (sg Orb)
open TwOrb (Orb2)

variable {R : Type} (K : DetChain.CRing R)

/-- the sum over |i| ≤ N -/
def sy (f : R → R) (N : Nat) : R := K.add (f K.zero) (Hr K (fun i => K.add (f (cN K (i + 1))) (f (K.neg (cN K (i + 1))))) N)

theorem sy_cg (f g : R → R) (h : ∀ a, f a = g a) (N : Nat) : sy K f N = sy K g N := by
  unfold sy
  rw [h, Hr_cg K _ (fun i => K.add (g (cN K (i + 1))) (g (K.neg (cN K (i + 1))))) (fun i => by rw [h, h]) N]

theorem sy_ad (f g : R → R) (N : Nat) : sy K (fun a => K.add (f a) (g a)) N = K.add (sy K f N) (sy K g N) := by
  unfold sy
  show K.add (K.add (f K.zero) (g K.zero)) (Hr K (fun i => K.add (K.add (f (cN K (i + 1))) (g (cN K (i + 1)))) (K.add (f (K.neg (cN K (i + 1)))) (g (K.neg (cN K (i + 1)))))) N) = _
  rw [Hr_cg K _ (fun i => K.add (K.add (f (cN K (i + 1))) (f (K.neg (cN K (i + 1))))) (K.add (g (cN K (i + 1))) (g (K.neg (cN K (i + 1)))))) (fun i => by
    generalize f (cN K (i + 1)) = a
    generalize f (K.neg (cN K (i + 1))) = b
    generalize g (cN K (i + 1)) = c
    generalize g (K.neg (cN K (i + 1))) = d
    lib_ring) N, Hr_ad K (fun i => K.add (f (cN K (i + 1))) (f (K.neg (cN K (i + 1))))) (fun i => K.add (g (cN K (i + 1))) (g (K.neg (cN K (i + 1))))) N]
  generalize Hr K (fun i => K.add (f (cN K (i + 1))) (f (K.neg (cN K (i + 1))))) N = a
  generalize Hr K (fun i => K.add (g (cN K (i + 1))) (g (K.neg (cN K (i + 1))))) N = b
  lib_ring

theorem sy_neg (f : R → R) (N : Nat) : sy K (fun a => f (K.neg a)) N = sy K f N := by
  unfold sy
  have z : K.neg K.zero = K.zero := by lib_ring
  show K.add (f (K.neg K.zero)) (Hr K (fun i => K.add (f (K.neg (cN K (i + 1)))) (f (K.neg (K.neg (cN K (i + 1)))))) N) = _
  rw [z, Hr_cg K _ (fun i => K.add (f (cN K (i + 1))) (f (K.neg (cN K (i + 1))))) (fun i => by
    have n : K.neg (K.neg (cN K (i + 1))) = cN K (i + 1) := by
      generalize cN K (i + 1) = a
      lib_ring
    rw [n]
    generalize f (cN K (i + 1)) = a
    generalize f (K.neg (cN K (i + 1))) = b
    lib_ring) N]

theorem Hr_z : ∀ N, Hr K (fun _ => K.zero) N = K.zero
  | 0 => rfl
  | N + 1 => by
    show K.add (Hr K (fun _ => K.zero) N) K.zero = K.zero
    rw [Hr_z N]
    lib_ring

theorem sy_z (N : Nat) : sy K (fun _ => K.zero) N = K.zero := by
  show K.add K.zero (Hr K (fun _ => K.add K.zero K.zero) N) = K.zero
  have z : K.add K.zero K.zero = K.zero := by lib_ring
  rw [z, Hr_z, z]

theorem sy_Hr (g : R → Nat → R) (N : Nat) : ∀ n, sy K (fun a => Hr K (g a) n) N = Hr K (fun i => sy K (fun a => g a i) N) n
  | 0 => sy_z K N
  | n + 1 => by
    show sy K (fun a => K.add (Hr K (g a) n) (g a n)) N = K.add (Hr K (fun i => sy K (fun a => g a i) N) n) (sy K (fun a => g a n) N)
    rw [sy_ad K (fun a => Hr K (g a) n) (fun a => g a n) N, sy_Hr g N n]

/-- **the two sums can be exchanged** -/
theorem swap (G : R → R → R) (N M : Nat) : sy K (fun a => sy K (fun b => G a b) M) N = sy K (fun b => sy K (fun a => G a b) N) M := by
  show sy K (fun a => K.add (G a K.zero) (Hr K (fun i => K.add (G a (cN K (i + 1))) (G a (K.neg (cN K (i + 1))))) M)) N = _
  rw [sy_ad K (fun a => G a K.zero) (fun a => Hr K (fun i => K.add (G a (cN K (i + 1))) (G a (K.neg (cN K (i + 1))))) M) N,
    sy_Hr K (fun a i => K.add (G a (cN K (i + 1))) (G a (K.neg (cN K (i + 1))))) N M,
    Hr_cg K _ (fun i => K.add (sy K (fun a => G a (cN K (i + 1))) N) (sy K (fun a => G a (K.neg (cN K (i + 1)))) N))
      (fun i => sy_ad K (fun a => G a (cN K (i + 1))) (fun a => G a (K.neg (cN K (i + 1)))) N) M]
  rfl

/-- the sum over the cube -/
def cube (F : R → R → R → R) (N : Nat) : R := sy K (fun a => sy K (fun b => sy K (fun c => F a b c) N) N) N

variable (F G : R → R → R → R) (N : Nat)

theorem cube_cg (h : ∀ a b c, F a b c = G a b c) : cube K F N = cube K G N :=
  sy_cg K _ _ (fun a => sy_cg K _ _ (fun b => sy_cg K _ _ (fun c => h a b c) N) N) N

theorem cube_ad : cube K (fun a b c => K.add (F a b c) (G a b c)) N = K.add (cube K F N) (cube K G N) := by
  unfold cube
  rw [sy_cg K _ (fun a => K.add (sy K (fun b => sy K (fun c => F a b c) N) N) (sy K (fun b => sy K (fun c => G a b c) N) N)) (fun a => by
    rw [sy_cg K _ (fun b => K.add (sy K (fun c => F a b c) N) (sy K (fun c => G a b c) N)) (fun b => sy_ad K (fun c => F a b c) (fun c => G a b c) N) N]
    exact sy_ad K (fun b => sy K (fun c => F a b c) N) (fun b => sy K (fun c => G a b c) N) N) N]
  exact sy_ad K (fun a => sy K (fun b => sy K (fun c => F a b c) N) N) (fun a => sy K (fun b => sy K (fun c => G a b c) N) N) N

theorem neg1 : cube K (fun a b c => F (K.neg a) b c) N = cube K F N := sy_neg K (fun a => sy K (fun b => sy K (fun c => F a b c) N) N) N
theorem neg2 : cube K (fun a b c => F a (K.neg b) c) N = cube K F N := sy_cg K _ _ (fun a => sy_neg K (fun b => sy K (fun c => F a b c) N) N) N
theorem neg3 : cube K (fun a b c => F a b (K.neg c)) N = cube K F N := sy_cg K _ _ (fun a => sy_cg K _ _ (fun b => sy_neg K (fun c => F a b c) N) N) N

/-- **the cyclic exchange of the directions** -/
theorem cyc : cube K (fun a b c => F b c a) N = cube K F N :=
  (swap K (fun a b => sy K (fun c => F b c a) N) N N).trans (sy_cg K _ _ (fun b => swap K (fun a c => F b c a) N N) N)

theorem cube_sg : cube K (sg K F) N = K.mul (fo K) (cube K F N) := by
  have e := cube_ad K (fun a b c => K.add (F a b c) (F a (K.neg b) c)) (fun a b c => K.add (F a b (K.neg c)) (F a (K.neg b) (K.neg c))) N
  rw [cube_ad K F (fun a b c => F a (K.neg b) c) N, cube_ad K (fun a b c => F a b (K.neg c)) (fun a b c => F a (K.neg b) (K.neg c)) N, neg2, neg3,
    neg3 K (fun a b c => F a (K.neg b) c) N, neg2] at e
  refine e.trans ?_
  generalize cube K F N = s
  unfold fo tw
  lib_ring

theorem cube_orb : cube K (Orb K F) N = K.mul (K.mul (fo K) (K.add K.one (tw K))) (cube K F N) := by
  have e := cube_ad K (sg K F) (fun a b c => K.add (sg K F b c a) (sg K F c a b)) N
  rw [cube_ad K (fun a b c => sg K F b c a) (fun a b c => sg K F c a b) N, cyc K (sg K F) N, (cyc K (fun a b c => sg K F b c a) N).trans (cyc K (sg K F) N), cube_sg] at e
  refine e.trans ?_
  generalize cube K F N = s
  generalize fo K = f
  unfold tw
  lib_ring

/-- **an average of orbits** -/
theorem all24 : cube K (Orb2 K F) N = K.mul (K.mul (fo K) (K.mul (tw K) (K.add K.one (tw K)))) (cube K F N) := by
  have e := cube_orb K (fun a b c => K.add (F a b c) (F (K.neg a) (K.neg b) (K.neg c))) N
  rw [cube_ad K F (fun a b c => F (K.neg a) (K.neg b) (K.neg c)) N, neg1 K (fun a b c => F a (K.neg b) (K.neg c)) N, neg2 K (fun a b c => F a b (K.neg c)) N, neg3] at e
  refine e.trans ?_
  generalize cube K F N = s
  generalize fo K = f
  unfold tw
  lib_ring

variable (O : ORing K)

theorem Hr_le (f g : Nat → R) (n : Nat) : ∀ m, m ≤ n → (∀ i, i < n → O.le (f i) (g i)) → O.le (Hr K f m) (Hr K g m)
  | 0, _, _ => O.le_refl _
  | m + 1, k, h => O.add_le_add _ _ _ _ (Hr_le f g n m (Nat.le_trans (Nat.le_succ m) k) h) (h m k)

/-- the points with |i| ≤ N -/
def Pt (N : Nat) (a : R) : Prop := a = K.zero ∨ ∃ i, i < N ∧ (a = cN K (i + 1) ∨ a = K.neg (cN K (i + 1)))

theorem sy_le (f g : R → R) (h : ∀ a, Pt K N a → O.le (f a) (g a)) : O.le (sy K f N) (sy K g N) :=
  O.add_le_add _ _ _ _ (h _ (Or.inl rfl)) (Hr_le K O _ _ N N (Nat.le_refl N) (fun i hi =>
    O.add_le_add _ _ _ _ (h _ (Or.inr ⟨i, hi, Or.inl rfl⟩)) (h _ (Or.inr ⟨i, hi, Or.inr rfl⟩))))

/-- **from the orbits to the cube** -/
theorem low (h : ∀ a b c, Pt K N a → Pt K N b → Pt K N c → O.le (G a b c) (Orb2 K F a b c)) :
    O.le (cube K G N) (K.mul (K.mul (fo K) (K.mul (tw K) (K.add K.one (tw K)))) (cube K F N)) := by
  rw [← all24]
  exact sy_le K N O _ _ (fun a ha => sy_le K N O _ _ (fun b hb => sy_le K N O _ _ (fun c hc => h a b c ha hb hc)))

end TwOrbAll
#print axioms TwOrbAll.sy_cg
#print axioms TwOrbAll.sy_ad
#print axioms TwOrbAll.sy_neg
#print axioms TwOrbAll.Hr_z
#print axioms TwOrbAll.sy_z
#print axioms TwOrbAll.sy_Hr
#print axioms TwOrbAll.swap
#print axioms TwOrbAll.cube_cg
#print axioms TwOrbAll.cube_ad
#print axioms TwOrbAll.neg1
#print axioms TwOrbAll.neg2
#print axioms TwOrbAll.neg3
#print axioms TwOrbAll.cyc
#print axioms TwOrbAll.cube_sg
#print axioms TwOrbAll.cube_orb
#print axioms TwOrbAll.all24
#print axioms TwOrbAll.Hr_le
#print axioms TwOrbAll.sy_le
#print axioms TwOrbAll.low
