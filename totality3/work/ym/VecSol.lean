/-
  ym/VecSol — T45, CL1-b3 (Band0, region of BandP, step 47m-11h): the hypothesis Sol of ym/ClassPath for vectors with finitely many coordinates.
  Vc d is the type of the vectors with d coordinates, E i its basis.
    lin      a linear function is the sum of its values at the basis
    one      if T(x,x) = 0 only for x = 0, every form N ≥ T represents every linear function
    sol      **so ClassPath.Sol holds**: finitely many linear systems of ym/PosSolve, one for each vector of the basis, and no choice
    path     **for T definite and M ≥ 0 on Vc d there is a classical path from any δ to 0 in any number of steps**
  An ordered commutative ring in which every number ≠ 0 has an inverse, as the rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PathDecay

namespace VecSol

open YMChain UVRec PsdSos PosSolve
open ClassPath (Lb Sol)
open FormSwap (Bi El)

variable {R : Type} (K : DetChain.CRing R)

/-- vectors with d coordinates -/
def Vc (R : Type) : Nat → Type
  | 0 => Unit
  | d + 1 => R × Vc R d

def ad : ∀ d, Vc R d → Vc R d → Vc R d
  | 0, _, _ => ()
  | d + 1, x, y => (K.add x.1 y.1, ad d x.2 y.2)
def ng : ∀ d, Vc R d → Vc R d
  | 0, _ => ()
  | d + 1, x => (K.neg x.1, ng d x.2)
def sc : ∀ d, R → Vc R d → Vc R d
  | 0, _, _ => ()
  | d + 1, c, x => (K.mul c x.1, sc d c x.2)
def ze : ∀ d, Vc R d
  | 0 => ()
  | d + 1 => (K.zero, ze d)
/-- the basis -/
def E : ∀ d, Nat → Vc R d
  | 0, _ => ()
  | d + 1, 0 => (K.one, ze K d)
  | d + 1, i + 1 => (K.zero, E d i)
/-- the coordinates -/
def co : ∀ d, Vc R d → Nat → R
  | 0, _, _ => K.zero
  | _ + 1, x, 0 => x.1
  | d + 1, x, i + 1 => co d x.2 i

theorem sc_ze (c : R) : ∀ d, sc K d c (ze K d) = ze K d
  | 0 => rfl
  | d + 1 => by
    show (K.mul c K.zero, sc K d c (ze K d)) = (K.zero, ze K d)
    rw [sc_ze c d, show K.mul c K.zero = K.zero by lib_ring]
theorem ad_ze : ∀ d (x : Vc R d), ad K d (ze K d) x = x
  | 0, _ => rfl
  | d + 1, x => by
    show (K.add K.zero x.1, ad K d (ze K d) x.2) = x
    rw [ad_ze d x.2, show K.add K.zero x.1 = x.1 by lib_ring]
    rfl

theorem co_ad : ∀ d (x y : Vc R d) i, co K d (ad K d x y) i = K.add (co K d x i) (co K d y i)
  | 0, _, _, _ => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | _ + 1, _, _, 0 => rfl
  | d + 1, x, y, i + 1 => co_ad d x.2 y.2 i
theorem co_sc : ∀ d c (x : Vc R d) i, co K d (sc K d c x) i = K.mul c (co K d x i)
  | 0, c, _, _ => by
    show K.zero = K.mul c K.zero
    lib_ring
  | _ + 1, _, _, 0 => rfl
  | d + 1, c, x, i + 1 => co_sc d c x.2 i
theorem co_ze : ∀ d i, co K d (ze K d) i = K.zero
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | d + 1, i + 1 => co_ze d i

/-- 1 on the diagonal -/
def dl : Nat → Nat → R
  | 0, 0 => K.one
  | 0, _ + 1 => K.zero
  | _ + 1, 0 => K.zero
  | k + 1, i + 1 => dl k i

theorem co_E : ∀ d k i, i < d → co K d (E K d k) i = dl K k i
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, 0, 0, _ => rfl
  | d + 1, 0, i + 1, _ => co_ze K d i
  | _ + 1, _ + 1, 0, _ => rfl
  | d + 1, k + 1, i + 1, h => co_E d k i (Nat.lt_of_succ_lt_succ h)

theorem sum_dl : ∀ n (a : Nat → R) i, i < n → sumN K (fun k => K.mul (a k) (dl K k i)) n = a i
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | n + 1, a, 0, _ => by
    show K.add (K.mul (a 0) K.one) (sumN K (fun k => K.mul (a (k + 1)) K.zero) n) = a 0
    rw [sum0 K n _ (fun j => by
      show K.mul (a (j + 1)) K.zero = K.zero
      lib_ring)]
    lib_ring
  | n + 1, a, i + 1, h => by
    show K.add (K.mul (a 0) K.zero) (sumN K (fun k => K.mul (a (k + 1)) (dl K k i)) n) = a (i + 1)
    rw [sum_dl n (fun k => a (k + 1)) i (Nat.lt_of_succ_lt_succ h)]
    lib_ring

theorem sum_lt : ∀ (n : Nat) (f g : Nat → R), (∀ j, j < n → f j = g j) → sumN K f n = sumN K g n
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show K.add (f 0) (sumN K (fun j => f (j + 1)) n) = K.add (g 0) (sumN K (fun j => g (j + 1)) n)
    rw [h 0 (Nat.succ_pos n), sum_lt n _ _ (fun j q => h (j + 1) (Nat.succ_lt_succ q))]

/-- linear -/
structure Ln (d : Nat) (f : Vc R d → R) : Prop where
  a : ∀ x y, f (ad K d x y) = K.add (f x) (f y)
  s : ∀ c x, f (sc K d c x) = K.mul c (f x)
  z : f (ze K d) = K.zero

/-- **the values at the basis** -/
theorem lin : ∀ d (f : Vc R d → R), Ln K d f → ∀ x, f x = sumN K (fun i => K.mul (co K d x i) (f (E K d i))) d
  | 0, f, h, _ => h.z
  | d + 1, f, h, x => by
    have i := lin d (fun y => f (K.zero, y)) {
      a := fun y y' => by
        refine Eq.trans ?_ (h.a (K.zero, y) (K.zero, y'))
        show f (K.zero, ad K d y y') = f (K.add K.zero K.zero, ad K d y y')
        rw [show K.add K.zero K.zero = K.zero by lib_ring]
      s := fun c y => by
        refine Eq.trans ?_ (h.s c (K.zero, y))
        show f (K.zero, sc K d c y) = f (K.mul c K.zero, sc K d c y)
        rw [show K.mul c K.zero = K.zero by lib_ring]
      z := h.z } x.2
    show f x = K.add (K.mul x.1 (f (K.one, ze K d))) (sumN K (fun i => K.mul (co K d x.2 i) (f (K.zero, E K d i))) d)
    have e1 := h.s x.1 (K.one, ze K d)
    have e2 := h.a (sc K (d + 1) x.1 (K.one, ze K d)) (K.zero, x.2)
    rw [← i]
    refine Eq.trans ?_ (e2.trans (congrArg (fun q => K.add q (f (K.zero, x.2))) e1))
    show f x = f (K.add (K.mul x.1 K.one) K.zero, ad K d (sc K d x.1 (ze K d)) x.2)
    rw [sc_ze, ad_ze, show K.add (K.mul x.1 K.one) K.zero = x.1 by lib_ring]
    rfl

/-- a form is linear in its second place -/
theorem ln_r (d : Nat) (B : Vc R d → Vc R d → R) (b : Lb K (ad K d) (ng K d) (sc K d) (ze K d) B) (x : Vc R d) : Ln K d (B x) := ⟨fun y z => b.bi.ar x y z, fun c y => b.sr c x y, b.zr x⟩

section
variable (O : ORing K) (h10 : K.one ≠ K.zero) (inv : ∀ a : R, a ≠ K.zero → ∃ c, K.mul a c = K.one) (d : Nat)
  (T : Vc R d → Vc R d → R) (T0 : ∀ x, O.le K.zero (T x x)) (Td : ∀ x, T x x = K.zero → x = ze K d)

include h10 inv T0 Td in
/-- **every linear function is represented** -/
theorem one (N : Vc R d → Vc R d → R) (b : Lb K (ad K d) (ng K d) (sc K d) (ze K d) N) (hN : ∀ x, O.le (T x x) (N x x)) (f : Vc R d → R) (hf : Ln K d f) : ∃ y, ∀ v, N y v = f v := by
  have al : ∀ x y z, N (ad K d x y) z = K.add (N x z) (N y z) := b.bi.al
  have sl : ∀ c x z, N (sc K d c x) z = K.mul c (N x z) := fun c x z => by rw [b.bi.sy, b.sr, b.bi.sy z x]
  have zl : ∀ z, N (ze K d) z = K.zero := fun z => by rw [b.bi.sy, b.zr]
  obtain ⟨a, ha⟩ := comb K (ad K d) (sc K d) (ze K d) N b.bi.sy al sl zl h10 inv (E K d) d (fun a e i hi => by
    have t : T (cb (ad K d) (sc K d) (ze K d) a (E K d) d) (cb (ad K d) (sc K d) (ze K d) a (E K d) d) = K.zero :=
      O.le_antisymm _ _ (O.le_trans _ _ _ (hN _) (R2aAbs.leq K O _ _ e)) (T0 _)
    have c := cb_l K (ad K d) (sc K d) (ze K d) (fun x (_ : Vc R d) => co K d x i) (fun x y _ => co_ad K d x y i) (fun c x _ => co_sc K d c x i) (fun _ => co_ze K d i) a (E K d) (ze K d) d
    have c' : co K d (cb (ad K d) (sc K d) (ze K d) a (E K d) d) i = sumN K (fun k => K.mul (a k) (co K d (E K d k) i)) d := c
    rw [Td _ t, co_ze, sumN_congr K d _ (fun k => K.mul (a k) (dl K k i)) (fun k => by rw [co_E K d k i hi]), sum_dl K d a i hi] at c'
    exact c'.symm) (fun j => f (E K d j))
  refine ⟨cb (ad K d) (sc K d) (ze K d) a (E K d) d, fun v => ?_⟩
  rw [lin K d _ (ln_r K d N b _) v, lin K d f hf v]
  exact sum_lt K d _ _ (fun j hj => congrArg (K.mul (co K d v j)) (ha j hj))

/-- finitely many choices -/
theorem fin {X : Type} (x0 : X) (P : Nat → X → Prop) (h : ∀ i, ∃ x, P i x) : ∀ n, ∃ Y : Nat → X, ∀ i, i < n → P i (Y i)
  | 0 => ⟨fun _ => x0, fun i q => absurd q (Nat.not_lt_zero i)⟩
  | n + 1 => by
    obtain ⟨y, hy⟩ := h 0
    obtain ⟨Y, hY⟩ := fin x0 (fun i => P (i + 1)) (fun i => h (i + 1)) n
    exact ⟨fun i => match i with
      | 0 => y
      | i + 1 => Y i, fun i q => match i, q with
      | 0, _ => hy
      | i + 1, q => hY i (Nat.lt_of_succ_lt_succ q)⟩

include h10 inv T0 Td in
/-- **the hypothesis of ym/ClassPath** -/
theorem sol : Sol K O (ad K d) (ng K d) (sc K d) (ze K d) T := fun N B b bB hN => by
  obtain ⟨Y, hY⟩ := fin (ze K d) (fun i y => ∀ v, N y v = B (E K d i) v) (fun i => one K O h10 inv d T T0 Td N b hN _ (ln_r K d B bB _)) d
  have al : ∀ x y z, N (ad K d x y) z = K.add (N x z) (N y z) := b.bi.al
  have sl : ∀ c x z, N (sc K d c x) z = K.mul c (N x z) := fun c x z => by rw [b.bi.sy, b.sr, b.bi.sy z x]
  have zl : ∀ z, N (ze K d) z = K.zero := fun z => by rw [b.bi.sy, b.zr]
  refine ⟨fun x => cb (ad K d) (sc K d) (ze K d) (co K d x) Y d, fun x v => ?_⟩
  show N (cb (ad K d) (sc K d) (ze K d) (co K d x) Y d) v = B x v
  rw [cb_l K (ad K d) (sc K d) (ze K d) N al sl zl (co K d x) Y v d, bB.bi.sy x v, lin K d _ (ln_r K d B bB v) x]
  exact sum_lt K d _ _ (fun j hj => congrArg (K.mul (co K d x j)) ((hY j hj v).trans (bB.bi.sy _ _)))

include h10 inv T0 Td in
/-- **the classical path** -/
theorem path (M : Vc R d → Vc R d → R) (bT : Lb K (ad K d) (ng K d) (sc K d) (ze K d) T) (bM : Lb K (ad K d) (ng K d) (sc K d) (ze K d) M) (M0 : ∀ x, O.le K.zero (M x x)) (n : Nat) (δ : Vc R d) :
    ∃ h : Nat → Vc R d, h 0 = δ ∧ h (n + 1) = ze K d ∧ El K (ad K d) (ng K d) T M h :=
  ClassPath.el K O (ad K d) (ng K d) (sc K d) (ze K d) T M bT bM T0 M0 (sol K O h10 inv d T T0 Td) n δ
end

end VecSol
#print axioms VecSol.sc_ze
#print axioms VecSol.ad_ze
#print axioms VecSol.co_ad
#print axioms VecSol.co_sc
#print axioms VecSol.co_ze
#print axioms VecSol.co_E
#print axioms VecSol.sum_dl
#print axioms VecSol.sum_lt
#print axioms VecSol.lin
#print axioms VecSol.ln_r
#print axioms VecSol.one
#print axioms VecSol.fin
#print axioms VecSol.sol
#print axioms VecSol.path
