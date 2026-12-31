/-
  ym/BlkTor — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15d4): a box whose sides are m blocks of side n, and the inequality for the whole box.
    Sf          the sum over the blocks: additive, monotone, and S(a²) ≤ (S a)² for a ≥ 0
    Tw          the sum P over the box and its energy T are the sums over the blocks of those of ym/BlkProd
    up          **one direction more**: Σ_(x < m n) is the sum over m blocks of n points, also for the energy
    box         **N P(f²) ≤ (P f)² + n² N T(f) for f ≥ 0**, N the number of points of one block
    t4          the case of four directions, box side m n and N = n⁴
  The functions are on all of ℕ⁴; for a function with the period of the box the energy T is that of the box with periodic boundary, every edge once.  With f = Sⁿ δ this is the inequality needed by ym/NashSeq
  at the scale n; the operator of the averages is not here.  DefClos.FamB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BlkProd

namespace BlkTor

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec PoinLine BlkProd
open SU2Char (cN)
open ScaleSys (cn_0 sN)

/-- **sums over the blocks** -/
structure Sf {A : Type} (S : (A → Q) → Q) : Prop where
  cg : ∀ f g : A → Q, (∀ a, f a = g a) → S f = S g
  ad : ∀ f g : A → Q, S (fun a => ratR.add (f a) (g a)) = ratR.add (S f) (S g)
  sc : ∀ (c : Q) (f : A → Q), S (fun a => ratR.mul c (f a)) = ratR.mul c (S f)
  mo : ∀ f g : A → Q, (∀ a, ratO.le (f a) (g a)) → ratO.le (S f) (S g)
  sq : ∀ f : A → Q, (∀ a, ratO.le ratR.zero (f a)) → ratO.le (S (fun a => PoinLine.sq (f a))) (PoinLine.sq (S f))

theorem sf_z {A : Type} (S : (A → Q) → Q) (h : Sf S) : S (fun _ => ratR.zero) = ratR.zero := by
  have a := h.sc ratR.zero (fun _ => ratR.zero)
  have b : S (fun _ : A => ratR.mul ratR.zero ratR.zero) = S (fun _ => ratR.zero) := h.cg _ _ (fun _ => by lib_ring)
  rw [b] at a
  refine a.trans ?_
  generalize S (fun _ => ratR.zero) = x
  lib_ring

theorem sf_0 {A : Type} (S : (A → Q) → Q) (h : Sf S) (f : A → Q) (k : ∀ a, ratO.le ratR.zero (f a)) : ratO.le ratR.zero (S f) := by
  have a := h.mo (fun _ => ratR.zero) f k
  rw [sf_z S h] at a
  exact a

/-- the sum over the blocks and a sum over n points -/
theorem sf_s {A : Type} (S : (A → Q) → Q) (h : Sf S) (g : Nat → A → Q) : ∀ n, S (fun a => sN (fun i => g i a) n) = sN (fun i => S (g i)) n
  | 0 => sf_z S h
  | n + 1 => by
    have a := h.ad (fun a => sN (fun i => g i a) n) (g n)
    rw [sf_s S h g n] at a
    exact a

/-- the sum of the squares of numbers ≥ 0 -/
theorem s_sq (a : Nat → Q) (h : ∀ i, ratO.le ratR.zero (a i)) : ∀ n, ratO.le (sN (fun i => PoinLine.sq (a i)) n) (PoinLine.sq (sN a n))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.mul ratR.zero ratR.zero
      lib_ring)
  | n + 1 => by
    have k := s_sq a h n
    have p := ratO.mul_nonneg _ _ (s_0 a h n) (h n)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ k) (nn_add ratR ratO _ _ p p)) ?_
    show ratR.add (PoinLine.sq (ratR.add (sN a n) (a n))) (ratR.neg (ratR.add (sN (fun i => PoinLine.sq (a i)) n) (PoinLine.sq (a n)))) = _
    generalize sN (fun i => PoinLine.sq (a i)) n = x
    generalize sN a n = y
    generalize a n = z
    unfold PoinLine.sq
    lib_ring

theorem sf_1 : Sf (fun f : Unit → Q => f ()) where
  cg := fun _ _ h => h ()
  ad := fun _ _ => rfl
  sc := fun _ _ => rfl
  mo := fun _ _ h => h ()
  sq := fun _ _ => ratO.le_refl _

/-- m times as many blocks -/
def Su {A : Type} (S : (A → Q) → Q) (m : Nat) (f : Nat × A → Q) : Q := sN (fun c => S (fun a => f (c, a))) m

theorem sf_u {A : Type} (S : (A → Q) → Q) (h : Sf S) (m : Nat) : Sf (Su S m) where
  cg := fun _ _ e => s_cg _ _ m (fun c _ => h.cg _ _ (fun a => e (c, a)))
  ad := fun f g => (s_cg _ _ m (fun c _ => h.ad (fun a => f (c, a)) (fun a => g (c, a)))).trans (s_ad _ _ m)
  sc := fun k f => (s_cg _ _ m (fun c _ => h.sc k (fun a => f (c, a)))).trans (s_m k _ m)
  mo := fun _ _ e => s_mo _ _ m (fun c _ => h.mo _ _ (fun a => e (c, a)))
  sq := fun f k => ratO.le_trans _ _ _ (s_mo _ (fun c => PoinLine.sq (S (fun a => f (c, a)))) m (fun c _ => h.sq _ (fun a => k (c, a))))
    (s_sq (fun c => S (fun a => f (c, a))) (fun c => sf_0 S h _ (fun a => k (c, a))) m)

/-! ## the box -/

/-- a sum over m blocks of n points -/
theorem s_blk (f : Nat → Q) (n : Nat) : ∀ m, sN f (m * n) = sN (fun c => sN (fun i => f (c * n + i)) n) m
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | m + 1 => by
    rw [Nat.succ_mul, s_cut, s_blk f n m]
    rfl

/-- **the box is the union of the blocks** -/
structure Tw {A B : Type} (S : (A → Q) → Q) (e : A → B → B) (I E P T : (B → Q) → Q) : Prop where
  s : Sf S
  c : ∀ f g : B → Q, (∀ b, f b = g b) → I f = I g
  p : ∀ f : B → Q, P f = S (fun a => I (fun b => f (e a b)))
  t : ∀ f : B → Q, T f = S (fun a => E (fun b => f (e a b)))

theorem tw_1 : Tw (fun f : Unit → Q => f ()) (fun _ b => b) (fun f : Unit → Q => f ()) (fun _ => ratR.zero) (fun f : Unit → Q => f ()) (fun _ => ratR.zero) :=
  ⟨sf_1, fun _ _ h => h (), fun _ => rfl, fun _ => rfl⟩

section
variable (n m : Nat) {A B : Type} (S : (A → Q) → Q) (e : A → B → B) (I E P T : (B → Q) → Q) (h : Tw S e I E P T)

/-- the point of the box -/
def eu (n : Nat) (e : A → B → B) (a : Nat × A) (b : Nat × B) : Nat × B := (a.1 * n + b.1, e a.2 b.2)

include h in
/-- a sum over one direction and the box in the others -/
theorem cut (G : Nat → B → Q) : sN (fun x => P (G x)) (m * n) = Su S m (fun a => sN (fun i => I (fun b => G (a.1 * n + i) (e a.2 b))) n) := by
  rw [s_blk]
  refine s_cg _ _ m (fun c _ => ?_)
  have a := sf_s S h.s (fun i a => I (fun b => G (c * n + i) (e a b))) n
  exact (s_cg _ _ n (fun i _ => h.p (G (c * n + i)))).trans a.symm

include h in
theorem cut2 (G : Nat → B → Q) : sN (fun x => T (G x)) (m * n) = Su S m (fun a => sN (fun i => E (fun b => G (a.1 * n + i) (e a.2 b))) n) := by
  rw [s_blk]
  refine s_cg _ _ m (fun c _ => ?_)
  have a := sf_s S h.s (fun i a => E (fun b => G (c * n + i) (e a b))) n
  exact (s_cg _ _ n (fun i _ => h.t (G (c * n + i)))).trans a.symm

include h in
/-- **one direction more** -/
theorem up : Tw (Su S m) (eu n e) (Iu n I) (Eu n I E) (Iu (m * n) P) (Eu (m * n) P T) where
  s := sf_u S h.s m
  c := fun _ _ k => s_cg _ _ n (fun i _ => h.c _ _ (fun b => k (i, b)))
  p := fun F => cut n m S e I E P T h (fun x b => F (x, b))
  t := fun F => by
    have a := cut n m S e I E P T h (fun x b => PoinLine.sq (sb (F (x + 1, b)) (F (x, b))))
    have b := cut2 n m S e I E P T h (fun x b => F (x, b))
    show ratR.add (sN (fun x => P (fun b => PoinLine.sq (sb (F (x + 1, b)) (F (x, b))))) (m * n)) (sN (fun x => T (fun b => F (x, b))) (m * n)) = _
    rw [a, b]
    exact ((sf_u S h.s m).ad _ _).symm
end

/-- **the inequality for the box** -/
theorem box (n : Nat) {A B : Type} (S : (A → Q) → Q) (e : A → B → B) (I E P T : (B → Q) → Q) (N : Q) (h : Tw S e I E P T) (k : Bk n I N E)
    (f : B → Q) (f0 : ∀ b, ratO.le ratR.zero (f b)) :
    ratO.le (ratR.mul N (P (fun b => PoinLine.sq (f b)))) (ratR.add (PoinLine.sq (P f)) (ratR.mul (ratR.mul (PoinLine.sq (cN ratR n)) N) (T f))) := by
  have a := h.s.mo (fun a => ratR.mul N (I (fun b => PoinLine.sq (f (e a b))))) (fun a => ratR.add (PoinLine.sq (I (fun b => f (e a b)))) (ratR.mul (ratR.mul (PoinLine.sq (cN ratR n)) N) (E (fun b => f (e a b)))))
    (fun a => k.po (fun b => f (e a b)))
  rw [h.s.ad, h.s.sc, h.s.sc] at a
  have b := h.s.sq (fun a => I (fun b => f (e a b))) (fun a => k.nn _ (fun b => f0 _))
  rw [← h.t f, ← h.p (fun b => PoinLine.sq (f b))] at a
  rw [← h.p f] at b
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b)) ?_
  generalize S (fun a => PoinLine.sq (I (fun b => f (e a b)))) = x
  lib_ring

/-! ## four directions -/

section
variable (n m : Nat)

/-- the blocks and the points -/
abbrev A4 : Type := Nat × Nat × Nat × Nat × Unit
def S4 : (A4 → Q) → Q := Su (Su (Su (Su (fun f : Unit → Q => f ()) m) m) m) m
def e4 : A4 → B4 → B4 := eu n (eu n (eu n (eu n (fun _ b => b))))

/-- **the box of side m n in four dimensions**: the sum and the energy are those of ym/BlkProd with the side m n -/
theorem tw4 : Tw (S4 m) (e4 n) (I4 n) (E4 n) (I4 (m * n)) (E4 (m * n)) :=
  up n m _ _ _ _ _ _ (up n m _ _ _ _ _ _ (up n m _ _ _ _ _ _ (up n m _ _ _ _ _ _ tw_1)))

/-- **the inequality at the scale n** -/
theorem t4 (f : B4 → Q) (f0 : ∀ b, ratO.le ratR.zero (f b)) :
    ratO.le (ratR.mul (N4 n) (I4 (m * n) (fun b => PoinLine.sq (f b)))) (ratR.add (PoinLine.sq (I4 (m * n) f)) (ratR.mul (ratR.mul (PoinLine.sq (cN ratR n)) (N4 n)) (E4 (m * n) f))) :=
  box n _ _ _ _ _ _ _ (tw4 n m) (b4 n) f f0
end

end BlkTor
#print axioms BlkTor.sf_z
#print axioms BlkTor.sf_0
#print axioms BlkTor.sf_s
#print axioms BlkTor.s_sq
#print axioms BlkTor.sf_1
#print axioms BlkTor.sf_u
#print axioms BlkTor.s_blk
#print axioms BlkTor.tw_1
#print axioms BlkTor.cut
#print axioms BlkTor.cut2
#print axioms BlkTor.up
#print axioms BlkTor.box
#print axioms BlkTor.tw4
#print axioms BlkTor.t4
