/-
  ym/FreeKer — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15d7): the largest value of the free averages on the box with periodic boundary.
    sa       the average is symmetric: P(g · S f) = P(S g · f);  sas: P(g · S^(a+b) f) = P(S^a g · S^b f)
    dual     **for f, g ≥ 0 periodic with sums 1, Σ g · S^(a+b) f ≤ 2 · 2^(−4 j) for a, b ≥ N_j**
    De       the function δ_y of a point y of the box, continued with the period: δ_y ≥ 0 and P(g δ_y) = g(y); constructed in four directions (de4), so the hypotheses are not empty
    ptw      **so (S^(a+b) f)(y) ≤ 2 · 2^(−4 j) at every point y**, and for f = δ_x this is the largest probability of going from x to y in a + b steps
  Constants free of the box, for sides which are multiples of 2^J, j ≤ J.  The covariant averages and the observables of DefClos.FamB are not treated here.  FamB, Band0, OneCell and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FreeDec
import ym.WordPol

namespace FreeKer

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec PoinLine BlkProd BlkTor CycAve FreeDec
open SU2Char (cN)
open ScaleSys (cn_0 sN)
open NashSeq (Nn)

/-! ## the symmetry -/

section
variable {B : Type} (P E : (B → Q) → Q) (Pr : (B → Q) → Prop) (U D : Nat → B → B) (d : Nat) (h : Cy P E Pr U D d)
  (cg : ∀ f g : B → Q, (∀ b, f b = g b) → Pr f → Pr g)

include h cg in
theorem par2 (f g : B → Q) (hf : Pr f) (hg : Pr g) : P (fun b => ratR.mul (g b) (lapl U D d f b)) = sN (fun k => P (fun b => ratR.mul (wk U g k b) (wk U f k b))) d := by
  have a : P (fun b => ratR.mul (g b) (lapl U D d f b)) = P (fun b => sN (fun k => ratR.mul (g b) (vk U D f k b)) d) := h.s.cg _ _ (fun b => (s_m _ _ d).symm)
  rw [a, sf_s P h.s]
  refine s_cg _ _ d (fun k hk => ?_)
  have w := pr_w P E Pr U D d h cg f hf k
  have b : P (fun b => ratR.mul (g b) (vk U D f k b)) = P (fun b => sb (ratR.mul (g b) (wk U f k (D k b))) (ratR.mul (g b) (wk U f k b))) := h.s.cg _ _ (fun b => by
    unfold vk sb
    lib_ring)
  rw [b, p_sb P E Pr U D d h, mv P E Pr U D d h g _ hg w k hk, ← p_sb P E Pr U D d h]
  exact h.s.cg _ _ (fun b => by
    show sb (ratR.mul (g (U k b)) (wk U f k b)) (ratR.mul (g b) (wk U f k b)) = ratR.mul (sb (g (U k b)) (g b)) (wk U f k b)
    generalize wk U f k b = x
    unfold sb
    lib_ring)

include h cg in
/-- **the average is symmetric** -/
theorem sa (t : Q) (f g : B → Q) (hf : Pr f) (hg : Pr g) : P (fun b => ratR.mul (g b) (Sv U D d t f b)) = P (fun b => ratR.mul (Sv U D d t g b) (f b)) := by
  have a : P (fun b => ratR.mul (g b) (Sv U D d t f b)) = sb (P (fun b => ratR.mul (g b) (f b))) (ratR.mul t (P (fun b => ratR.mul (g b) (lapl U D d f b)))) := by
    rw [← h.s.sc, ← p_sb P E Pr U D d h]
    exact h.s.cg _ _ (fun b => by
      unfold Sv sb
      lib_ring)
  have b : P (fun b => ratR.mul (Sv U D d t g b) (f b)) = sb (P (fun b => ratR.mul (g b) (f b))) (ratR.mul t (P (fun b => ratR.mul (f b) (lapl U D d g b)))) := by
    rw [← h.s.sc, ← p_sb P E Pr U D d h]
    exact h.s.cg _ _ (fun b => by
      unfold Sv sb
      lib_ring)
  rw [a, b, par2 P E Pr U D d h cg f g hf hg, par2 P E Pr U D d h cg g f hg hf]
  refine congrArg (fun z => sb (P (fun b => ratR.mul (g b) (f b))) (ratR.mul t z)) ?_
  exact s_cg _ _ d (fun k _ => h.s.cg _ _ (fun b => ratR.mul_comm _ _))
end

/-! ## the function of a point -/

/-- **δ_y** -/
structure De {B : Type} (P : (B → Q) → Q) (Pr : (B → Q) → Prop) (y : B) (e : B → Q) : Prop where
  p : Pr e
  n : ∀ b, ratO.le ratR.zero (e b)
  v : ∀ g : B → Q, P (fun b => ratR.mul (g b) (e b)) = g y

/-- the place in the period l + 1 -/
def nt (l : Nat) (c : Nat) : Nat := WordPol.ch (Nat.decEq c l) 0 (c + 1)
def ct (l : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 => nt l (ct l x)

theorem ct_x (l : Nat) : ∀ x, x ≤ l → ct l x = x
  | 0, _ => rfl
  | x + 1, h => by
    show nt l (ct l x) = x + 1
    rw [ct_x l x (Nat.le_of_succ_le h)]
    unfold nt WordPol.ch
    cases Nat.decEq x l with
    | isTrue e =>
      rw [e] at h
      exact absurd h (Nat.not_succ_le_self l)
    | isFalse _ => rfl

theorem ct_p (l : Nat) : ∀ x, ct l (x + (l + 1)) = ct l x
  | 0 => by
    rw [Nat.zero_add]
    show nt l (ct l l) = 0
    rw [ct_x l l (Nat.le_refl l)]
    unfold nt WordPol.ch
    cases Nat.decEq l l with
    | isTrue _ => rfl
    | isFalse e => exact absurd rfl e
  | x + 1 => by
    rw [Nat.succ_add]
    exact congrArg (nt l) (ct_p l x)

/-- the function of the point y of the period -/
def d1 (l y x : Nat) : Q := WordPol.ch (Nat.decEq (ct l x) y) ratR.one ratR.zero

theorem d1_0 (l y x : Nat) : ratO.le ratR.zero (d1 l y x) := WordPol.ch_p _ _ _ (fun q => ratO.le ratR.zero q) LimLe.one_pos.1 (ratO.le_refl _)

theorem d1_y (l y : Nat) (h : y ≤ l) : d1 l y y = ratR.one := by
  unfold d1 WordPol.ch
  cases Nat.decEq (ct l y) y with
  | isTrue _ => rfl
  | isFalse e => exact absurd (ct_x l y h) e

theorem d1_n (l y x : Nat) (h : x ≤ l) (n : x ≠ y) : d1 l y x = ratR.zero := by
  unfold d1 WordPol.ch
  cases Nat.decEq (ct l x) y with
  | isTrue e => exact absurd ((ct_x l x h).symm.trans e) n
  | isFalse _ => rfl

theorem d1_a (l y : Nat) (g : Nat → Q) : ∀ n, n ≤ y → n ≤ l + 1 → sN (fun x => ratR.mul (g x) (d1 l y x)) n = ratR.zero
  | 0, _, _ => rfl
  | n + 1, h, k => by
    show ratR.add (sN (fun x => ratR.mul (g x) (d1 l y x)) n) (ratR.mul (g n) (d1 l y n)) = ratR.zero
    rw [d1_a l y g n (Nat.le_of_succ_le h) (Nat.le_of_succ_le k), d1_n l y n (Nat.le_of_succ_le_succ k) (fun e => by
      rw [e] at h
      exact absurd h (Nat.not_succ_le_self y))]
    generalize g n = z
    lib_ring

/-- **the sum against δ_y** -/
theorem d1_s (l y : Nat) (g : Nat → Q) : ∀ n, y < n → n ≤ l + 1 → sN (fun x => ratR.mul (g x) (d1 l y x)) n = g y
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, k => by
    show ratR.add (sN (fun x => ratR.mul (g x) (d1 l y x)) n) (ratR.mul (g n) (d1 l y n)) = g y
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e =>
      rw [e] at *
      rw [d1_a l n g n (Nat.le_refl n) (Nat.le_of_succ_le k), d1_y l n (Nat.le_of_succ_le_succ k)]
      generalize g n = z
      lib_ring
    | inr e =>
      rw [d1_s l y g n e (Nat.le_of_succ_le k), d1_n l y n (Nat.le_of_succ_le_succ k) (fun q => by
        rw [q] at e
        exact absurd e (Nat.lt_irrefl y))]
      generalize g n = z
      generalize g y = z'
      lib_ring

theorem de_pt : De (fun f : Unit → Q => f ()) (fun _ => True) () (fun _ => ratR.one) :=
  ⟨trivial, fun _ => LimLe.one_pos.1, fun g => by
    show ratR.mul (g ()) ratR.one = g ()
    generalize g () = z
    lib_ring⟩

section
variable {B : Type} (l : Nat) (P E : (B → Q) → Q) (Pr : (B → Q) → Prop) (U D : Nat → B → B) (d : Nat) (h : Cy P E Pr U D d)

include h in
/-- one direction more -/
theorem de_u (y : B) (e : B → Q) (k : De P Pr y e) (y1 : Nat) (hy : y1 ≤ l) : De (Iu (l + 1) P) (Pu l Pr) (y1, y) (fun a => ratR.mul (d1 l y1 a.1) (e a.2)) where
  p := ⟨fun x => h.pm _ _ (h.pc (d1 l y1 x)) k.p, fun x c => by
    show ratR.mul (d1 l y1 (x + (l + 1))) (e c) = ratR.mul (d1 l y1 x) (e c)
    unfold d1
    rw [ct_p]⟩
  n := fun a => ratO.mul_nonneg _ _ (d1_0 l y1 a.1) (k.n a.2)
  v := fun g => by
    refine Eq.trans ?_ (d1_s l y1 (fun x => g (x, y)) (l + 1) (Nat.lt_succ_of_le hy) (Nat.le_refl _))
    refine s_cg _ _ (l + 1) (fun x _ => ?_)
    have a := k.v (fun b => g (x, b))
    show P (fun b => ratR.mul (g (x, b)) (ratR.mul (d1 l y1 x) (e b))) = ratR.mul (g (x, y)) (d1 l y1 x)
    rw [← a, ratR.mul_comm _ (d1 l y1 x), ← h.s.sc]
    exact h.s.cg _ _ (fun b => by
      generalize d1 l y1 x = z
      lib_ring)
end

/-- **the function of a point of the box in four dimensions** -/
theorem de4 (l y1 y2 y3 y4 : Nat) (h1 : y1 ≤ l) (h2 : y2 ≤ l) (h3 : y3 ≤ l) (h4 : y4 ≤ l) : ∃ e, De (I4 (l + 1)) (Pr4 l) (y1, y2, y3, y4, ()) e :=
  ⟨_, de_u l _ _ _ _ _ _ (CycAve.up l _ _ _ _ _ _ (CycAve.up l _ _ _ _ _ _ (CycAve.up l _ _ _ _ _ _ CycAve.pt))) _ _
    (de_u l _ _ _ _ _ _ (CycAve.up l _ _ _ _ _ _ (CycAve.up l _ _ _ _ _ _ CycAve.pt)) _ _
      (de_u l _ _ _ _ _ _ (CycAve.up l _ _ _ _ _ _ CycAve.pt) _ _ (de_u l _ _ _ _ _ _ CycAve.pt _ _ de_pt y4 h4) y3 h3) y2 h2) y1 h1⟩

/-! ## the largest value -/

section
variable (l : Nat) (t : Q)

/-- a + b steps are b steps on one side and a on the other -/
theorem sas (f g : B4 → Q) (hf : Pr4 l f) (hg : Pr4 l g) (b : Nat) : ∀ a, I4 (l + 1) (fun x => ratR.mul (g x) (it l t f (b + a) x)) = I4 (l + 1) (fun x => ratR.mul (it l t g a x) (it l t f b x)) := by
  have q : ∀ a c, I4 (l + 1) (fun x => ratR.mul (it l t g c x) (it l t f (b + a) x)) = I4 (l + 1) (fun x => ratR.mul (it l t g (c + a) x) (it l t f b x)) := fun a => by
    induction a with
    | zero => exact fun _ => rfl
    | succ a ih =>
      intro c
      have s := sa _ _ _ _ _ 4 (c4 l) (cg4 l) t (it l t f (b + a)) (it l t g c) (it_p l t f hf _) (it_p l t g hg _)
      refine s.trans ((ih (c + 1)).trans ?_)
      rw [Nat.succ_add]
      rfl
  intro a
  have z := q a 0
  rw [Nat.zero_add] at z
  exact z

variable (J : Nat) (hL : ∃ m, l + 1 = m * n2 J) (x0 : Nat) (h16 : ∃ i, x0 = 16 + i) (ht : ratR.mul (cN ratR x0) t = ratR.one)

include hL h16 ht in
/-- **the averages between two functions** -/
theorem dual (f g : B4 → Q) (hf : Pr4 l f) (hg : Pr4 l g) (f0 : ∀ b, ratO.le ratR.zero (f b)) (g0 : ∀ b, ratO.le ratR.zero (g b))
    (f1 : I4 (l + 1) f = ratR.one) (g1 : I4 (l + 1) g = ratR.one) (j : Nat) (hj : ∃ i, J = j + i) (a b : Nat) :
    ratO.le (I4 (l + 1) (fun x => ratR.mul (g x) (it l t f ((Nn x0 j + b) + (Nn x0 j + a)) x))) (ratR.add (vj j) (vj j)) := by
  rw [sas l t f g hf hg]
  have A := decay l J hL x0 h16 t ht f hf f0 f1 j hj b
  have C := decay l J hL x0 h16 t ht g hg g0 g1 j hj a
  have m := (c4 l).s.mo (fun x => ratR.add (ratR.mul (it l t g (Nn x0 j + a) x) (it l t f (Nn x0 j + b) x)) (ratR.mul (it l t g (Nn x0 j + a) x) (it l t f (Nn x0 j + b) x)))
    (fun x => ratR.add (sq (it l t g (Nn x0 j + a) x)) (sq (it l t f (Nn x0 j + b) x))) (fun x => by
      refine of_cert ratR ratO _ _ _ (sq0 (sb (it l t g (Nn x0 j + a) x) (it l t f (Nn x0 j + b) x))) ?_
      generalize it l t g (Nn x0 j + a) x = p
      generalize it l t f (Nn x0 j + b) x = q
      unfold sq sb
      lib_ring)
  rw [(c4 l).s.ad, (c4 l).s.ad] at m
  apply UVRec.of_sub ratR ratO
  apply CurlOp.hf
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ m) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ A) (to_sub ratR ratO _ _ C))) ?_
  unfold us
  generalize I4 (l + 1) (fun x => ratR.mul (it l t g (Nn x0 j + a) x) (it l t f (Nn x0 j + b) x)) = p
  generalize I4 (l + 1) (fun x => sq (it l t g (Nn x0 j + a) x)) = q
  generalize I4 (l + 1) (fun x => sq (it l t f (Nn x0 j + b) x)) = r
  generalize vj j = v
  lib_ring

include hL h16 ht in
/-- **the value at a point** -/
theorem ptw (f : B4 → Q) (hf : Pr4 l f) (f0 : ∀ b, ratO.le ratR.zero (f b)) (f1 : I4 (l + 1) f = ratR.one) (j : Nat) (hj : ∃ i, J = j + i) (a b : Nat)
    (y1 y2 y3 y4 : Nat) (h1 : y1 ≤ l) (h2 : y2 ≤ l) (h3 : y3 ≤ l) (h4 : y4 ≤ l) :
    ratO.le (it l t f ((Nn x0 j + b) + (Nn x0 j + a)) (y1, y2, y3, y4, ())) (ratR.add (vj j) (vj j)) := by
  obtain ⟨e, k⟩ := de4 l y1 y2 y3 y4 h1 h2 h3 h4
  have e1 : I4 (l + 1) e = ratR.one := (c4 l).s.cg _ _ (fun b => (ratR.one_mul (e b)).symm) |>.trans (k.v (fun _ => ratR.one))
  have q := dual l t J hL x0 h16 ht f e hf k.p f0 k.n f1 e1 j hj a b
  have r : I4 (l + 1) (fun x => ratR.mul (e x) (it l t f ((Nn x0 j + b) + (Nn x0 j + a)) x)) = it l t f ((Nn x0 j + b) + (Nn x0 j + a)) (y1, y2, y3, y4, ()) :=
    ((c4 l).s.cg _ _ (fun _ => ratR.mul_comm _ _)).trans (k.v _)
  rw [r] at q
  exact q
end

end FreeKer
#print axioms FreeKer.par2
#print axioms FreeKer.sa
#print axioms FreeKer.ct_x
#print axioms FreeKer.ct_p
#print axioms FreeKer.d1_0
#print axioms FreeKer.d1_y
#print axioms FreeKer.d1_n
#print axioms FreeKer.d1_a
#print axioms FreeKer.d1_s
#print axioms FreeKer.de_pt
#print axioms FreeKer.de_u
#print axioms FreeKer.de4
#print axioms FreeKer.sas
#print axioms FreeKer.dual
#print axioms FreeKer.ptw
