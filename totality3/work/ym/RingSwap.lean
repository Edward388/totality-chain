/-
  ym/RingSwap — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 5): the determinant of a closed chain with a
  phase as a product over its modes, and the exchange of two directions of a box.
  c j i stands for 2 cos((θ + 2π i)/2^j), i < 2^j.  Only two rules are used: c j i = c (j+1) i² − 2 and c (j+1) (2^j + i) = − c (j+1) i.
    ch_sq    c_n(x² − 2) = c_{2n}(x) for the traces of ym/GaussLoss
    modes    **∏_{i < 2^j} (x − c j i) = c_{2^j}(x) − c 0 0**: with x = 2 + m the left side is the product of the numbers m + 2 − 2 cos, the right side
             is dt m (2^j) + 2 − 2 cos θ
    swap     **∏_i (c_{2^b}(u − c a i) − d 0 0) = ∏_i (c_{2^a}(u − d b i) − c 0 0)**: a box with two sides 2^a and 2^b and a phase in each may be read
             as a family of chains in either direction
  So the bound of ym/TwistDet for the long direction can be used for the other directions once the masses with phases are bounded below; that
  is not done here.  That such numbers c j i exist in a given ring is a hypothesis (over the rational numbers they do not in general).
  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.RingDet

namespace RingSwap

open YMChain QBinom UVRec GaussLoss

variable {R : Type} (K : DetChain.CRing R)

/-- the product over i < n -/
def pn (f : Nat → R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (pn f n) (f n)

theorem pn_cg (f g : Nat → R) : ∀ n, (∀ i, i < n → f i = g i) → pn K f n = pn K g n
  | 0, _ => rfl
  | n + 1, h => by
    show K.mul (pn K f n) (f n) = K.mul (pn K g n) (g n)
    rw [pn_cg f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem pn_ad (f : Nat → R) (a : Nat) : ∀ b, pn K f (a + b) = K.mul (pn K f a) (pn K (fun i => f (a + i)) b)
  | 0 => by
    show pn K f a = K.mul (pn K f a) K.one
    lib_ring
  | b + 1 => by
    show K.mul (pn K f (a + b)) (f (a + b)) = K.mul (pn K f a) (K.mul (pn K (fun i => f (a + i)) b) (f (a + b)))
    rw [pn_ad f a b]
    lib_ring

theorem pn_mu (f g : Nat → R) : ∀ n, pn K (fun i => K.mul (f i) (g i)) n = K.mul (pn K f n) (pn K g n)
  | 0 => by
    show K.one = K.mul K.one K.one
    lib_ring
  | n + 1 => by
    show K.mul (pn K (fun i => K.mul (f i) (g i)) n) (K.mul (f n) (g n)) = K.mul (K.mul (pn K f n) (f n)) (K.mul (pn K g n) (g n))
    rw [pn_mu f g n]
    lib_ring

theorem pn_1 : ∀ n, pn K (fun _ => K.one) n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul (pn K (fun _ => K.one) n) K.one = K.one
    rw [pn_1 n]
    lib_ring

/-- the order of two products -/
theorem pn_sw (F : Nat → Nat → R) (b : Nat) : ∀ a, pn K (fun i => pn K (fun k => F i k) b) a = pn K (fun k => pn K (fun i => F i k) a) b
  | 0 => (pn_1 K b).symm
  | a + 1 => by
    show K.mul (pn K (fun i => pn K (fun k => F i k) b) a) (pn K (fun k => F a k) b) = pn K (fun k => K.mul (pn K (fun i => F i k) a) (F a k)) b
    rw [pn_sw F b a, pn_mu K (fun k => pn K (fun i => F i k) a) (fun k => F a k) b]

/-- **the trace at x² − 2** -/
theorem ch_sq (x : R) : ∀ n, ch K (K.add (K.mul x x) (K.neg (tw K))) n = ch K x (n + n) ∧ ch K (K.add (K.mul x x) (K.neg (tw K))) (n + 1) = ch K x (n + 1 + (n + 1))
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := ch_sq x n
    refine ⟨b, ?_⟩
    show K.add (K.mul (K.add (K.mul x x) (K.neg (tw K))) (ch K (K.add (K.mul x x) (K.neg (tw K))) (n + 1))) (K.neg (ch K (K.add (K.mul x x) (K.neg (tw K))) n)) = _
    rw [a, b]
    have e1 : n + 1 + (n + 1) = n + n + 2 := by lib_nat
    have e2 : n + 1 + 1 + (n + 1 + 1) = n + n + 2 + 2 := by lib_nat
    rw [e1, e2]
    show K.add (K.mul (K.add (K.mul x x) (K.neg (tw K))) (K.add (K.mul x (ch K x (n + n + 1))) (K.neg (ch K x (n + n))))) (K.neg (ch K x (n + n))) =
      K.add (K.mul x (K.add (K.mul x (K.add (K.mul x (ch K x (n + n + 1))) (K.neg (ch K x (n + n))))) (K.neg (ch K x (n + n + 1))))) (K.neg (K.add (K.mul x (ch K x (n + n + 1))) (K.neg (ch K x (n + n)))))
    generalize ch K x (n + n + 1) = y
    generalize ch K x (n + n) = z
    unfold tw
    lib_ring

section
variable (c : Nat → Nat → R) (h1 : ∀ j i, i < 2 ^ j → c j i = K.add (K.mul (c (j + 1) i) (c (j + 1) i)) (K.neg (tw K)))
  (h2 : ∀ j i, i < 2 ^ j → c (j + 1) (2 ^ j + i) = K.neg (c (j + 1) i))

include h1 h2 in
/-- **the modes of a closed chain with a phase** -/
theorem modes : ∀ (j : Nat) (x : R), pn K (fun i => K.add x (K.neg (c j i))) (2 ^ j) = K.add (ch K x (2 ^ j)) (K.neg (c 0 0))
  | 0, x => by
    show K.mul K.one (K.add x (K.neg (c 0 0))) = K.add x (K.neg (c 0 0))
    rw [K.one_mul]
  | j + 1, x => by
    have e : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
      show 2 ^ j * 2 = _
      lib_nat
    rw [e, pn_ad, ← pn_mu, ← (ch_sq K x (2 ^ j)).1, ← modes j (K.add (K.mul x x) (K.neg (tw K)))]
    refine pn_cg K _ _ _ (fun i hi => ?_)
    show K.mul (K.add x (K.neg (c (j + 1) i))) (K.add x (K.neg (c (j + 1) (2 ^ j + i)))) = K.add (K.add (K.mul x x) (K.neg (tw K))) (K.neg (c j i))
    rw [h2 j i hi, h1 j i hi]
    generalize c (j + 1) i = y
    generalize tw K = t
    lib_ring

variable (d : Nat → Nat → R) (g1 : ∀ j i, i < 2 ^ j → d j i = K.add (K.mul (d (j + 1) i) (d (j + 1) i)) (K.neg (tw K)))
  (g2 : ∀ j i, i < 2 ^ j → d (j + 1) (2 ^ j + i) = K.neg (d (j + 1) i))

include h1 h2 g1 g2 in
/-- **the exchange of two directions** -/
theorem swap (u : R) (a b : Nat) : pn K (fun i => K.add (ch K (K.add u (K.neg (c a i))) (2 ^ b)) (K.neg (d 0 0))) (2 ^ a) =
    pn K (fun i => K.add (ch K (K.add u (K.neg (d b i))) (2 ^ a)) (K.neg (c 0 0))) (2 ^ b) := by
  have l : ∀ i, i < 2 ^ a → K.add (ch K (K.add u (K.neg (c a i))) (2 ^ b)) (K.neg (d 0 0)) = pn K (fun k => K.add (K.add u (K.neg (c a i))) (K.neg (d b k))) (2 ^ b) :=
    fun i _ => (modes K d g1 g2 b _).symm
  have r : ∀ k, k < 2 ^ b → pn K (fun i => K.add (K.add u (K.neg (c a i))) (K.neg (d b k))) (2 ^ a) = K.add (ch K (K.add u (K.neg (d b k))) (2 ^ a)) (K.neg (c 0 0)) := fun k _ => by
    rw [← modes K c h1 h2 a (K.add u (K.neg (d b k)))]
    refine pn_cg K _ _ _ (fun i _ => ?_)
    generalize c a i = y
    generalize d b k = z
    lib_ring
  exact (pn_cg K _ _ _ l).trans ((pn_sw K (fun i k => K.add (K.add u (K.neg (c a i))) (K.neg (d b k))) (2 ^ b) (2 ^ a)).trans (pn_cg K _ _ _ r))
end

end RingSwap
#print axioms RingSwap.pn_cg
#print axioms RingSwap.pn_ad
#print axioms RingSwap.pn_mu
#print axioms RingSwap.pn_1
#print axioms RingSwap.pn_sw
#print axioms RingSwap.ch_sq
#print axioms RingSwap.modes
#print axioms RingSwap.swap
